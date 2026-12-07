#!/bin/sh
# Run the training jobs of stage 2 (one plain run) and stage 3 (the learning
# curve), and record where each one landed. jsem-train-eval-exe names its
# output directory from the hyperparameters and a timestamp only, so runs that
# differ just in --subsample cannot be told apart afterwards without this.
#
#   DATA_DIR=/path/to/s8 scripts/run-jsem-training.sh stage2
#   DATA_DIR=/path/to/s8 scripts/run-jsem-training.sh stage3
#
# Stage 2 is two training runs, stage 3 is nine: start them under nohup or tmux.
set -eu

usage() {
  echo "Usage: DATA_DIR=<dir> $0 stage2|stage3" >&2
  echo "  DATA_DIR holds train/training.bin, valid/training.bin, test/training.bin" >&2
  echo "  Env: EPOCHS BATCH LR BALANCE REPS BI BIAS EMB HIDDEN LAYERS MAXDEPTH" >&2
  echo "       DRY_RUN=1 prints the commands, SKIP_BUILD=1 skips stack build" >&2
  exit 2
}

[ $# -eq 1 ] || usage
STAGE=$1
case "$STAGE" in
  stage2|stage3) ;;
  *) usage ;;
esac

: "${DATA_DIR:?set DATA_DIR to the directory holding the 8:1:1 split}"

# Builder rebuilds the network from its own constants before loading the model,
# so whatever these end up being, Builder has to be changed to match before the
# model is used in a proof search. Stage 2 trains both values of BI, since a
# bidirectional LSTM doubles the per-goal inference that stage 3's successor
# measures as search time.
BI=${BI:-False}
BIAS=${BIAS:-True}
EMB=${EMB:-128}
HIDDEN=${HIDDEN:-128}
LAYERS=${LAYERS:-1}

LR=${LR:-5.0e-4}
BATCH=${BATCH:-32}
EPOCHS=${EPOCHS:-20}
MAXDEPTH=${MAXDEPTH:-9}
BALANCE=${BALANCE:-}
DRY_RUN=${DRY_RUN:-0}
# One look per setting in stage 2, enough to time a run and read the per-rule
# accuracy; stage 3 repeats because the weight initialisation is unseeded.
case "$STAGE" in
  stage2)
    REPS=${REPS:-1}
    # Plain on purpose: this run is what decides the --balance values, so it
    # has to show the imbalance as it stands.
    [ -z "$BALANCE" ] || echo "stage2 ignores BALANCE=$BALANCE" >&2
    BALANCE=
    ;;
  stage3) REPS=${REPS:-3} ;;
esac
SKIP_BUILD=${SKIP_BUILD:-0}

cd "$(dirname "$0")/.."

SPLIT="$DATA_DIR/train/training.bin,$DATA_DIR/valid/training.bin,$DATA_DIR/test/training.bin"
STAMP=$(date +%Y-%m-%d_%H-%M-%S)
RUNDIR="jsemResults/_runs/${STAGE}_${STAMP}"
MANIFEST="$RUNDIR/manifest.tsv"

train() {
  label=$1
  shift
  if [ -n "$BALANCE" ]; then
    set -- "$@" --balance "$BALANCE"
  fi
  set -- "$@" - "$BI" "$EMB" "$HIDDEN" "$LAYERS" "$BIAS" "$LR" "$BATCH" "$EPOCHS" "$MAXDEPTH"

  if [ "$DRY_RUN" = 1 ]; then
    echo "[$label] stack exec jsem-train-eval-exe -- $*"
    return 0
  fi

  echo "=== $label  $(date +%H:%M:%S)"
  if stack exec jsem-train-eval-exe -- "$@" > "$RUNDIR/$label.log" 2>&1; then
    model=$(sed -n 's/^Model saved to: //p' "$RUNDIR/$label.log" | head -1)
    if [ -n "$model" ]; then
      printf '%s\t%s\n' "$label" "$(dirname "$model")" >> "$MANIFEST"
    else
      printf '%s\t?\n' "$label" >> "$MANIFEST"
      echo "trained, but no model path in $RUNDIR/$label.log" >&2
    fi
  else
    printf '%s\tFAILED\n' "$label" >> "$MANIFEST"
    echo "failed: $label - see $RUNDIR/$label.log" >&2
    exit 1
  fi
}

if [ "$DRY_RUN" != 1 ]; then
  mkdir -p "$RUNDIR"
  [ "$SKIP_BUILD" = 1 ] || stack build
fi

echo "stage=$STAGE split=$SPLIT epochs=$EPOCHS batch=$BATCH lr=$LR"
[ "$STAGE" = stage2 ] && BI_SHOWN="True,False" || BI_SHOWN=$BI
echo "bi=$BI_SHOWN bias=$BIAS emb=$EMB hidden=$HIDDEN layers=$LAYERS balance=${BALANCE:-none} reps=$REPS"

case "$STAGE" in
  stage2)
    for BI in True False; do
      rep=1
      while [ "$rep" -le "$REPS" ]; do
        train "bi${BI}_${rep}" --llm-train "$SPLIT" --train-only
        rep=$((rep + 1))
      done
    done
    ;;
  stage3)
    # 1.0 goes through the same stride as 0.25 and 0.5 instead of bypassing
    # shapeTrainData, so the three points differ only in how much is kept.
    for rate in 0.25 0.5 1.0; do
      rep=1
      while [ "$rep" -le "$REPS" ]; do
        train "r${rate}_${rep}" --llm-train "$SPLIT" --train-only --subsample "$rate"
        rep=$((rep + 1))
      done
    done
    ;;
esac

if [ "$DRY_RUN" != 1 ]; then
  echo
  echo "=== done  $(date +%H:%M:%S)"
  cat "$MANIFEST"
fi
