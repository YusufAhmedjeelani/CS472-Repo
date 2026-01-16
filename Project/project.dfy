//Structure Node
// Data: Integer
//Pointer: Node

class Node {
  var value: int;
  var next: Node?;  // The next node; null indicates the end of the list.

  // Constructor to initialize a node with a given value and next pointer.
  constructor(v: int, n: Node?)
    ensures value == v && next == n
  {
    value := v;
    next := n;
  }
}


// Define a linked list that manages nodes.
class LinkedList {
  var head: Node?;

  constructor() {
    head := null;
  }

  // Insert a new node with the integer value at the beginning of the list.
  method InsertAtHead(v: int)
    modifies this
    ensures head != null && head.value == v
  {
    // Create a new node whose next pointer refers to the current head.
    head := new Node(v, head);
  }

  method DeleteHead()
    requires head != null
    modifies this
    ensures head == old(head).next
    {
    head := head.next; 
    }



}


//Methods
//verify list
//Traverse list
