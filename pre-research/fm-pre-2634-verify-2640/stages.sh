#!/bin/bash
set -e
entry=/private/tmp/fm-pre-2634-verify-2640/run-env.sh
bash "$entry" backings formal_math lake env lean /private/tmp/fm-pre-2634-verify-2640/Backings.lean
bash "$entry" lab
bash "$entry" tables
bash "$entry" cases
