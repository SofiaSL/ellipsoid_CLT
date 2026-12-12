#!/bin/bash
PY="${PY:-python3}"
cd "$(dirname "$0")" || exit 1
$PY check_cumulants_se.py > check_cumulants_se.out 2>&1
