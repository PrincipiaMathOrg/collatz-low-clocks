import Collatz.Community.Ledger.TriplingSparseFirstContact

namespace CollatzConjecture.TowerContactIntercept
open Function TriplingSparseSignedPrefix TriplingSparseInverseWords
set_option maxHeartbeats 1200000

/-- Read the word from its end, starting at signed intercept -1.
The numerator below is its magnitude with denominator 3^(odds w). -/
def num : List Bool → ℕ
  | [] => 1
  | false::w => 2*num w
  | true::w => 2*num w + 3^odds w

theorem signed (w : List Bool) :
    (num w : ℚ) = (3:ℚ)^odds w * (-inverse w (-1)) := by
  induction w with
  | nil => simp [num,odds,inverse]
  | cons b w ih =>
    cases b <;> simp only [num,odds,inverse,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_pow,ih,pow_succ] <;> ring

theorem bounds (w : List Bool) :
    3^odds w ≤ num w ∧ num w ≤ 3^odds w * 2^evens w := by
  obtain ⟨lo,hi⟩ := signed_bounds w
  have h : (3:ℚ)^odds w ≤ num w ∧ (num w:ℚ) ≤ (3:ℚ)^odds w*2^evens w := by
    rw [signed]
    have p : 0 ≤ (3:ℚ)^odds w := by positivity
    constructor
    · exact le_mul_of_one_le_right p (by linarith)
    · exact mul_le_mul_of_nonneg_left (by linarith) p
  exact_mod_cast h

abbrev path (m y : ℕ) := word m (y:ℤ)

theorem count (m y : ℕ) : odds (path m y)=shortcutOddCount m y := by
  rw [path,word_odds]
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [oddCount,shortcutOddCount,cast_step,ih]
    by_cases e : Even y
    · have p : (y:ℤ)%2=0 := by rw [Nat.even_iff] at e; omega
      simp [e,p]
    · have p : (y:ℤ)%2≠0 := by rw [Nat.even_iff] at e; omega
      simp [e,p]

theorem exact_word (m y : ℕ) :
    3^odds (path m y)*y + num (path m y) = 2^m*(shortcutStep^[m] y+1) := by
  have a := displacement (word m (y:ℤ)) ((step^[m] (y:ℤ) : ℤ):ℚ) (-1)
  rw [word_length,undo,cast_iter] at a
  have h : (3:ℚ)^odds (path m y)*y + num (path m y) =
      (2:ℚ)^m*((shortcutStep^[m] y:ℚ)+1) := by
    rw [signed]
    unfold path
    push_cast at a
    linear_combination a
  exact_mod_cast h

def correction (w : List Bool) (q : ℕ) := num w / 3^q

/-- Cancel q common odd steps. Taking q=min(o,j+1) leaves either e or d zero. -/
theorem balance {m y j t q e d : ℕ}
    (hit : 2^j*(shortcutStep^[m] y+1)=6*t*3^j)
    (oc : shortcutOddCount m y=q+e) (jc : j+1=q+d) :
    let w := path m y
    let P := correction w q
    num w=3^q*P ∧ 3^e≤P ∧ P≤3^e*2^evens w ∧
    2^d*(3^e*y+P)=2^(evens w+e+2)*3^d*t := by
  let w := path m y
  let h := evens w
  have o : odds w=q+e := (count m y).trans oc
  have len : m=q+e+h := by
    have l := length_sum (path m y)
    change w.length=odds w+evens w at l
    rw [show w.length=m from word_length m y,o] at l
    exact l
  have basic : 2^(j+1)*(3^odds w*y+num w)=2^(m+2)*3^(j+1)*t := by
    rw [show 3^odds w*y+num w=2^m*(shortcutStep^[m] y+1) from exact_word m y,
      pow_succ,pow_add (2:ℕ) m 2,pow_succ (3:ℕ) j]
    linear_combination (2*2^m)*hit
  have reduced : 2^d*(3^q*3^e*y+num w)=2^(h+e+2)*(3^q*3^d)*t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^q by positivity)
    rw [jc,o,show m+2=q+(h+e+2) by omega] at basic
    simp only [pow_add] at basic ⊢
    nlinarith only [basic]
  have cp : Nat.Coprime (3^q) (2^d) := ((by decide : Nat.Coprime 3 2).pow_left q).pow_right d
  have div : 3^q ∣ num w := by
    have all : 3^q ∣ 2^d*(3^q*3^e*y+num w) := by
      rw [reduced]
      exact ⟨2^(h+e+2)*3^d*t,by ring⟩
    have s := cp.dvd_of_dvd_mul_left all
    exact (Nat.dvd_add_right (show 3^q ∣ 3^q*3^e*y from ⟨3^e*y,by ring⟩)).mp s
  let P := correction w q
  have eq : num w=3^q*P := (Nat.mul_div_cancel' div).symm
  have pos : 0<(3:ℕ)^q := by positivity
  obtain ⟨a,b⟩ := bounds w
  rw [eq,o,pow_add] at a b
  refine ⟨eq,Nat.le_of_mul_le_mul_left a pos,?_,?_⟩
  · rw [mul_assoc] at b
    exact Nat.le_of_mul_le_mul_left b pos
  · change 2^d*(3^e*y+P)=2^(h+e+2)*3^d*t
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [eq] at reduced
    nlinarith only [reduced]

theorem nonnegative {m y j t e : ℕ}
    (hit : 2^j*(shortcutStep^[m] y+1)=6*t*3^j)
    (oc : shortcutOddCount m y=j+1+e) :
    let w := path m y
    let P := correction w (j+1)
    3^e*y+P=2^(evens w+e+2)*t ∧ 3^e≤P ∧ P≤3^e*2^evens w ∧
    (P:ℚ)=(3:ℚ)^e*(-inverse w (-1)) := by
  obtain ⟨eq,a,b,c⟩ := balance (d:=0) hit oc (by omega)
  refine ⟨by simpa only [pow_zero,one_mul,mul_one] using c,a,b,?_⟩
  have eq' : (num (path m y):ℚ)=(3:ℚ)^(j+1)*correction (path m y) (j+1) := by exact_mod_cast eq
  rw [signed,count,oc,pow_add,mul_assoc] at eq'
  exact mul_left_cancel₀ (by positivity : (3:ℚ)^(j+1)≠0) eq'.symm

theorem negative {m y j t d : ℕ}
    (hit : 2^j*(shortcutStep^[m] y+1)=6*t*3^j)
    (oc : j+1=shortcutOddCount m y+d) :
    let w := path m y
    let p := correction w (shortcutOddCount m y)
    2^d*(y+p)=2^(evens w+2)*3^d*t ∧ 1≤p ∧ p≤2^evens w ∧
    (p:ℚ) = -inverse w (-1) := by
  obtain ⟨eq,a,b,c⟩ := balance (e:=0) hit (show shortcutOddCount m y=shortcutOddCount m y+0 by omega) oc
  simp only [pow_zero,one_mul,Nat.add_zero] at a b c
  refine ⟨c,a,b,?_⟩
  have eq' : (num (path m y):ℚ)=(3:ℚ)^shortcutOddCount m y *
      correction (path m y) (shortcutOddCount m y) := by exact_mod_cast eq
  rw [signed,count] at eq'
  exact mul_left_cancel₀ (by positivity : (3:ℚ)^shortcutOddCount m y≠0) eq'.symm

theorem tower_contact {k L j m y : ℕ}
    (div : 2^L ∣ 17+243*k) (hj : j≤L)
    (meet : shortcutStep^[m] y=shortcutStep^[3+j] (9*(10+144*k)-1)) :
    2^j*(shortcutStep^[m] y+1)=6*(17+243*k)*3^j := by
  have early : shortcutStep^[3] (9*(10+144*k)-1)=6*(17+243*k)-1 := by
    have e := shortcutIterate_add_pow 3 89 (162*k)
    rw [show 9*(10+144*k)-1=89+2^3*(162*k) by omega,e,
        show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]; omega
  obtain ⟨u,eu⟩ := div
  have hu : 0<u := by by_contra! h; rw [show u=0 by omega,mul_zero] at eu; omega
  rw [meet,Nat.add_comm 3 j,iterate_add_apply,early,eu,
    show 6*(2^L*u)=2^L*(6*u) by ring,
    TriplingSparseWitness.tower_prefix j L _ hj (by omega),
    Nat.sub_add_cancel (show 1 ≤ 3^j*(2^(L-j)*(6*u)) from Nat.succ_le_of_lt (by positivity))]
  calc
    _ = 6*(2^(j+(L-j))*u)*3^j := by rw [pow_add]; ring
    _ = _ := by rw [show j+(L-j)=L by omega] <;> ring

#print axioms nonnegative
#print axioms negative
#print axioms tower_contact
end CollatzConjecture.TowerContactIntercept
