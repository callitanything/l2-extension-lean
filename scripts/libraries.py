"""Package inventory and permitted axioms for the verification scripts."""

PROJECTS = ["KahlerExtension", "OTConverse"]
VENDORED = ["PaperLib", "TauCeti"]
LIBRARIES = [*PROJECTS, *VENDORED]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
