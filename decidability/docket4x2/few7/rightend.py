# #12 right-end check with an arbitrary deep word: window = cells [0, R] (index 0 = left boundary),
# head re-enters at cell 0 from the left in D or B whenever it is out. Explore all reachable states.
import sys
TR={(0,0):(0,-1,1),(1,0):(1,-1,2),(1,1):(0,1,3),(2,0):(1,-1,1),(2,1):(0,-1,0),(3,0):(1,-1,2),(3,1):(1,1,1)}
def explore(win, cap=60):
    start=(tuple(win),'out',None)
    seen={start}; stack=[start]; events={}
    while stack:
        cells,pos,q=stack.pop()
        if pos=='out':
            for q0 in (3,1):  # D or B moving right into cell 0
                s=(cells,0,q0)
                if s not in seen: seen.add(s); stack.append(s)
            continue
        cells=list(cells)
        R=max(i for i,c in enumerate(cells) if c)
        x=cells[pos] if pos<len(cells) else 0
        if pos>=len(cells): cells.append(0)
        a=TR.get((q,x))
        if a is None: events['halt']=events.get('halt',0)+1; continue
        if q==3 and pos==R:
            # exempt next step: B on R+1 blank; nearest cells R, R-1, ...
            near=tuple(cells[R-i] if R-i>=0 else '?' for i in range(6))
            events[near]=events.get(near,0)+1
            continue
        cells[pos]=a[0]; np=pos+a[1]
        if len(cells)>cap: events['cap']=1; continue
        s=(tuple(cells),'out' if np<0 else np,a[2])
        if s not in seen: seen.add(s); stack.append(s)
    return events,len(seen)
for k in map(int,sys.argv[1:]):
    win=[0,0]+[1]*(k+2)+[0,1]
    ev,n=explore(win)
    print('k',k,'states',n,ev)
