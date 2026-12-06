from build import ROOT,run_lean
import sys
sys.exit(run_lean([ROOT/'build/explore',ROOT/'build/base'],[ROOT/sys.argv[1]],ROOT,True).returncode)
