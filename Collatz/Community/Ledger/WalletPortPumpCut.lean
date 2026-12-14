import Collatz.Community.Ledger.WalletTernaryTables
import Collatz.Community.Ledger.WalletPumpedWords
namespace CollatzConjecture.WalletPortPumpCut
open WalletTernaryPorts (Cell)

structure State where
  x : ℕ
  y : ℕ
  l : ℕ
  u : ℕ

def start (e:Cell) : State :=
  ⟨3199029553+3^19*e.n,2332092543641+3^25*e.n,0,0⟩
def step (s:State):State:=
  ⟨WalletDifferentPermanent.step s.x,WalletDifferentPermanent.step s.y,s.l+s.x%2,s.u+s.y%2⟩
def geometric (s:State):Prop:=3^(6+s.u)*(s.x+1)=3^s.l*(s.y+1)
instance (s:State):Decidable (geometric s) := inferInstanceAs (Decidable (_=_))
def gate (M:ℕ) (s:State):Prop:=3^(19+s.l) ∣ M*(s.x+1)
instance (M:ℕ) (s:State):Decidable (gate M s) := inferInstanceAs (Decidable (3^(19+s.l) ∣ M*(s.x+1)))
def mark (M:ℕ) (s:State):ℕ:=if geometric s then if gate M s then 2 else 1 else 0
def scan (M:ℕ):ℕ→State→ℕ
  | 0,s=>mark M s
  | j+1,s=>max (mark M s) (scan M j (step s))
def verdict (e:Cell):ℕ:=scan e.m (e.j-20) (start e)

theorem mark_le {i j:ℕ} (ij:i≤j) (M:ℕ) (s:State):mark M (step^[i] s) ≤ scan M j s:=by
  induction j generalizing i s with
  | zero => obtain rfl: i=0:=by omega
            exact le_rfl
  | succ j ih =>
    cases i with
    | zero=>exact le_max_left _ _
    | succ i=>rw [Function.iterate_succ_apply];exact (ih (by omega) _).trans (le_max_right _ _)

def Inserted (e:Cell) (s:State) (d m R w:ℕ):Prop:=
  3^(19+s.l)*(e.m*3^m*w+2^m*e.s*e.r) + ((3^m-2^m)*2^d)*(e.m*(s.x+1)) =
  3^(19+s.l)*(3^m*e.m*e.n+2^m*e.s*R)

theorem necessary {e s d m R w} (pos:0 < m) (ins:Inserted e s d m R w):gate e.m s:=by
  let A:=3^(19+s.l)
  have div : A∣((3^m-2^m)*2^d)*(e.m*(s.x+1)):=by
    have whole:A∣A*(e.m*3^m*w+2^m*e.s*e.r)+((3^m-2^m)*2^d)*(e.m*(s.x+1)) :=
      ⟨_,ins⟩
    exact (Nat.dvd_add_right (dvd_mul_right A _)).mp whole
  have three : 3∣3^m := dvd_pow_self _ (by omega)
  have unit : ¬ 3∣3^m-2^m :=by
    intro h
    have bad:=Nat.dvd_sub three h
    rw [Nat.sub_sub_self (Nat.pow_le_pow_left (by decide) _)] at bad
    exact (by decide : ¬3∣2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow bad)
  have cop : A.Coprime (3^m-2^m) := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr unit).pow_left _
  rw [Nat.mul_assoc] at div
  exact (((by decide:Nat.Coprime 3 2).pow_left (19+s.l)).pow_right d).dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_left div)

theorem progression {e:Cell} {s:State} (d m:ℕ) (valid:gate e.m s) (M:0 < e.m) (S:0 < e.s)
    (cop : Nat.Coprime (3^m*e.m) (2^m*e.s)) :
    ∃R₀ w₀:ℕ, ∀t:ℕ, Inserted e s d m (R₀+(3^m*e.m)*t) (w₀+(2^m*e.s)*t) := by
  obtain ⟨v,hv⟩:=valid
  obtain ⟨w₀,R₀,eq⟩:=WalletPumpedWords.progressions (3^m*e.m) (2^m*e.s)
    (2^m*e.s*e.r+(3^m-2^m)*2^d*v) (3^m*e.m*e.n) (by positivity) (by positivity) cop
  refine ⟨R₀,w₀,fun t=>?_⟩
  unfold Inserted
  rw [hv]
  calc
    _ = 3^(19+s.l)*((2^m*e.s*e.r+(3^m-2^m)*2^d*v) + (3^m*e.m)*(w₀+(2^m*e.s)*t)) := by ring
    _ = _ := by rw [eq]
theorem iff_exists {e:Cell} {s:State} (d m:ℕ) (positive:0 < m) (M:0 < e.m) (S:0 < e.s)
    (cop:Nat.Coprime (3^m*e.m) (2^m*e.s)) :
    gate e.m s ↔ ∃R w:ℕ, Inserted e s d m R w := by
  constructor
  · intro ok
    obtain ⟨R,w,work⟩:=progression d m ok M S cop
    exact ⟨_,_,work 0⟩
  · rintro ⟨R,w,ok⟩
    exact necessary positive ok

theorem blocked {e} (ok:verdict e < 2) {d} (within:d ≤ e.j-20) (geom:geometric (step^[d] (start e)))
    {m R w} (pos:0 < m):¬Inserted e (step^[d] (start e)) d m R w:=by
  intro ins
  have bound:=mark_le within e.m (start e)
  have licensed:=necessary pos ins
  simp only [mark,if_pos geom,if_pos licensed] at bound
  exact (Nat.not_lt_of_ge bound) ok

#print axioms iff_exists
#print axioms necessary
#print axioms blocked
end CollatzConjecture.WalletPortPumpCut
