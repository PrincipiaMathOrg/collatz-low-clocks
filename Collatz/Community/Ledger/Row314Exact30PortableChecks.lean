namespace CollatzConjecture.Row314Exact30PortableChecks

structure Ray where
  base : Nat
  step : Nat
  rate : Nat

structure Entry where
  word : Nat
  modulus : Nat
  offset : Nat
  binaryStride : Nat
  signs : Nat
  donorBase : Nat
  donorStep : Nat
  fee : Nat
  crossed : Bool
  sourceClock : Nat
  donorClock : Nat
  configuration : Nat
  wallet : Nat

structure Coupon where
  price : Nat
  entry : Entry

abbrev intercept : Nat := 234695813803886386
abbrev slope : Nat := 259700248434180096
def Entry.first (e : Entry) := e.offset + e.binaryStride * e.word
def Entry.stride (e : Entry) := e.binaryStride * e.modulus

def affordable (e : Entry) : Bool := decide
  (e.word < e.modulus ∧ e.offset < e.binaryStride ∧ 0 < e.donorBase ∧
   e.donorBase % 9 = 1 ∧ e.donorStep % 9 = 0 ∧
   e.fee*e.donorBase < 2^65*(intercept+slope*e.first) ∧
   e.fee*e.donorStep ≤ 2^65*(slope*e.stride))

def accepts (r : Ray) (e : Entry) : Bool := decide
  (0 < r.step ∧ e.donorBase=r.base+r.step*((e.donorBase-r.base)/r.step) ∧
   e.donorStep=r.step*(e.donorStep/r.step) ∧ r.rate ≤ e.fee)

def run : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, a, s => some (a,s)
  | h+1, a, s =>
    if s%2=0 then
      if a%2=0 then run h (a/2) (s/2)
      else run h ((3*a+1)/2) (3*(s/2))
    else none

abbrev Pair := Nat × Nat
def allowed (e : Entry) (u v : Pair) : Bool := decide
  ((e.configuration=1 ∧ u=v) ∨
   (true=true ∧ e.sourceClock=42 ∧ u.1%3=2 ∧ u.2%3=0 ∧
    ((e.configuration=0 ∧ e.signs=1 ∧ u=(3*v.1+2,3*v.2)) ∨
     (e.configuration=2 ∧ e.signs=2 ∧ v=(3*u.1+2,3*u.2)))))

def contacts (e : Entry) : Bool :=
  let a:=intercept+slope*e.first
  let b:=slope*e.stride
  match run e.sourceClock a b, run e.sourceClock (9*a-1) (9*b),
        run e.donorClock e.donorBase e.donorStep,
        run e.donorClock (9*e.donorBase-1) (9*e.donorStep) with
  | some l, some u, some d, some v =>
    decide (l=(if e.crossed then v else d)) && allowed e u (if e.crossed then d else v)
  | _,_,_,_ => false

def check (prices : Array Ray) (c : Coupon) : Bool :=
  match prices[c.price]? with
  | none => false
  | some r => (affordable c.entry && accepts r c.entry) && contacts c.entry

theorem selected {prices : Array Ray} {cells : List Coupon}
    (page : cells.all (check prices) = true) {c : Coupon} (mem : c ∈ cells) :
    check prices c = true := List.all_eq_true.mp page c mem

#print axioms selected
end CollatzConjecture.Row314Exact30PortableChecks
