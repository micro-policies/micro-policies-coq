#!/bin/sh
# usage: extraction/extract.sh DIR
#
# Extracts DIR/extraction.v (which should import extraction/extraction.v) to
# Haskell code in DIR/extracted/, then makes the result acceptable to GHC:
#
#   1. Rocq names the files after the Rocq libraries (e.g. `fintype.hs'), but
#      GHC expects them to be named after the modules (`Fintype.hs').
#   2. The Haskell code in extraction/extraction.v refers to a few modules of
#      the Haskell standard library, which the extraction does not import.
#
# Run it from the root of the repository, after building the Rocq code.  The
# extracted code is meant to be compiled with `ghc -XHaskell2010'.
set -e
dir=$1
rm -rf "$dir/extracted"
mkdir -p "$dir/extracted"
rocq compile -R . MicroPolicies -w -all "$dir/extraction.v"
rm -f "$dir"/extraction.vo "$dir"/extraction.vos "$dir"/extraction.vok \
      "$dir"/extraction.glob "$dir"/.extraction.aux
cd "$dir/extracted"
for f in *.hs; do
  g=$(printf '%s' "$f" | cut -c1 | tr a-z A-Z)$(printf '%s' "$f" | cut -c2-)
  [ "$f" = "$g" ] || mv "$f" "$g"
done
sed -i 's/^import qualified Prelude$/import qualified Prelude\
import qualified Data.Bits\
import qualified Data.Either\
import qualified Data.List\
import qualified Data.Maybe/' *.hs
