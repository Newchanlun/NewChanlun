from build import root,runlean
import sys
runlean([root/'build/research',root/'build/base'],[root/'checks'/sys.argv[1]],check=True)
