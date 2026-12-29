import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose
from d63st import diagram
items = eval(sys.argv[1]); T = int(sys.argv[2])
diagram(compose(items).lstrip('0'), T, every=int(sys.argv[3]) if len(sys.argv) > 3 else 15)
