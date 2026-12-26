import KahlerExtension
import OTConverse
import Batteries.Linter

/-!
# Checks for the public libraries

Both projects require docstrings. The converse library also checks for unused
arguments. See the reproducibility section of FORMALIZATION.md for the
corresponding diagnostic in the complete Kähler domain library.
-/

#lint only docBlame in KahlerExtension
#lint only docBlame in OTConverse
#lint only unusedArguments in OTConverse
