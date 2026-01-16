class Node {
  var data: int;
  var next: Node?;

  constructor(v: int) {
    data := v;
    next := null;
  }
}

function ValidateList(head: Node?): bool
  decreases head
{
  if head == null then true
  else ValidateList(head.next)
}


