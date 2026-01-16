// Node class for singly linked list
class Node {
  var data: int;
  var next: Node?;

  constructor(v: int) {
    data := v;
    next := null;
  }
}

// Predicate to ensure the list is well-formed (finite, no cycles)
predicate ValidList(n: Node?)
  reads n, if n == null then {} else {n, n.next}
  decreases n
{
  n == null || ValidList(n.next)
}


// Recursive function to compute the length of a valid list
function method Length(n: Node?): nat
  requires ValidList(n)
  decreases n
{
  if n == null then 0
  else 1 + Length(n.next)
}

// Wrapper class for linked list with a head pointer
class LinkedList {
  var head: Node?;

  constructor() {
    head := null;
  }
}
