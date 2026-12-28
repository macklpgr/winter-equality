#!/bin/sh
# Runs both programs and compares the result with output.txt. About half a minute.
cd "$(dirname "$0")" || exit 1
{ python3 -B equality.py 4 && python3 -B heights.py; } > .new.txt || { cat .new.txt; rm -f .new.txt; exit 1; }
if cmp -s .new.txt output.txt; then echo "all checks passed, output as expected"; rm -f .new.txt
else echo "output differs"; diff .new.txt output.txt; rm -f .new.txt; exit 1; fi
