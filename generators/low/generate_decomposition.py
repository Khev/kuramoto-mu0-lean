"""CERTIFIED proof-only dispatcher; B02/B03/B04 remain source-identical."""
from pathlib import Path
import sys, runpy
name='generate_decomposition_structural.py' if sys.argv[1].startswith(('B00','B01')) else 'generate_decomposition_legacy.py'
runpy.run_path(str(Path(__file__).with_name(name)),run_name='__main__')
