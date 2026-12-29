#!/bin/zsh
# rk.sh SPEC PATTERNFILE [utmost rank flags...]: utmost rank with PATTERNFILE's lines
# (comments and blanks skipped) as the closed set (`--closed @FILE`).
spec=$1; file=$2; shift 2
exec "${0:A:h}/../../../target/release/utmost" rank "$spec" --closed "@$file" "$@"
