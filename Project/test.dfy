class Node {
  var data: int
  var next: Node?

  constructor(v: int) {
    data := v;
    next := null;
  }
}

function Reach(n: Node?): set<Node>
  reads n, if n == null then {} else Reach(n.next)
  decreases Length(n)
{
  if n == null then {}
  else {n} + Reach(n.next)
}


predicate ValidList(n: Node?)
  reads Reach(n)
  decreases Length(n)
{
  n == null || ValidList(n.next)
}


function Contains(n: Node?, x: int): bool
  decreases Length(n)
  reads Reach(n)
{
  if n == null then false
  else if n.data == x then true
  else Contains(n.next, x)
}

function Length(n: Node?): nat
  decreases n
  reads n, if n == null then {} else {n, n.next}

{
  if n == null then 0
  else 1 + Length(n.next)
}

method Traverse(n: Node?)
  requires ValidList(n)
{
  var curr := n;
  while curr != null
    invariant ValidList(curr)
    decreases Length(curr)
  {
    print curr.data, " ";
    curr := curr.next;
  }
  print "\n";
}