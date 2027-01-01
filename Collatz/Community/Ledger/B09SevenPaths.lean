import Collatz.Community.Ledger.B09DescentClock

/-! Four additional trajectories on the t = 46406633080 + 2^39 y progression.
The comparison hypotheses are strictly earlier Bottom rows only. -/
namespace CollatzConjecture.B09SevenPaths
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

def arg (y : ℕ) := 46406633080 + 549755813888*y
def height (y : ℕ) := b9 (5867+65536*arg y)
def x (y : ℕ) := 249382912037164294088 + 2954312706550833698643*y
def starts (y : ℕ) : List ℕ :=
  let w := x y
  [w,81*w+485,3*w+20,w-3,9*w-73,9*w+2,9*w-59]

private def nf (k c d : ℕ) : Form := (shortcutStep^[k] c,3^shortcutOddCount k c*d)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem norm (k c d i : ℕ) :
    P (c + 2^k*d*i) ↔ P (value (nf k c d) i) :=
  shortcutLabel_add_mul_of_eq (k:=k) (u:=d) inv rfl rfl rfl rfl i

private theorem low (i c k l r s u v : ℕ)
    (eq : 0 < c ∧ nf k c (3^l) = (r,s) ∧ nf k (9*c-1) (9*3^l) = (u,v)) :
    Q P (c + 2^k*3^l*i) ↔ (P (r+s*i) ↔ P (u+v*i)) := by
  obtain ⟨pos,a,b⟩ := eq
  unfold Q
  rw [show 9*(c+2^k*3^l*i)-1 = 9*c-1+2^k*(9*3^l)*i by
        rw [Nat.mul_add,show 9*(2^k*3^l*i) = 2^k*(9*3^l)*i by ring];omega,
      norm inv k c (3^l) i, norm inv k (9*c-1) (9*3^l) i,a,b]
  rfl

private theorem edge {a d i : ℕ} (paid : Paid P (b9 (a+d*i)))
    (c k l r s u v : ℕ)
    (eq : 0 < c ∧ nf k c (3^l) = (r,s) ∧ nf k (9*c-1) (9*3^l) = (u,v))
    (ok : c < b9 a ∧ 2^k*3^l ≤ 294912*d ∧
      (c%144 = 91 ∧ 2^k*3^l%144 = 0 ∨
       (c%288 = 82 ∨ c%288 = 244) ∧ 2^k*3^l%288 = 0)) :
    P (r+s*i) ↔ P (u+v*i) := by
  apply (low inv i c k l r s u v eq).mp
  refine paid _ (Nat.add_pos_left eq.1 _) ?_ ?_
  · rcases ok.2.2 with ⟨p,z⟩ | ⟨h,z⟩
    · left
      rw [Nat.add_mod,Nat.mul_mod (2^k*3^l),z,p];simp
    have e : (c+2^k*3^l*i)%288 = c%288 := by rw [Nat.add_mod,Nat.mul_mod (2^k*3^l),z];simp
    unfold Bottom
    omega
  rw [show b9 (a+d*i) = b9 a+294912*d*i by unfold b9;ring]
  exact Nat.add_lt_add_of_lt_of_le ok.1 (Nat.mul_le_mul_right _ ok.2.1)


-- Endpoint comparisons from C9’s B09Wide, included here for standalone use.
private def auxNorm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)
private theorem auxLabel (k a m x y t : ℕ) (h : auxNorm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (auxNorm k a m).1=x by rw [h],←show (auxNorm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


private theorem first (t : ℕ) (paid : Paid P (b9 (5867+65536*t))) :
    P (3^13*(5287+59049*t)-1) ↔ P (3^10*(5287+59049*t)-1) := by
  have h := paid (923970196+10319560704*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(923970196+10319560704*t)-1=8315731763+2^19*177147*t by omega,
    show 923970196+10319560704*t=923970196+2^19*19683*t by ring,
    auxLabel inv 19 923970196 19683 8429185700 94143178827 t (by decide +kernel),
    auxLabel inv 19 8315731763 177147 312192062 3486784401 t (by decide +kernel)] at h
  rw [show 3^13*(5287+59049*t)-1=8429185700+94143178827*t by clear * - t;norm_num;omega,
      show 3^10*(5287+59049*t)-1=312192062+3486784401*t by clear * - t;norm_num;omega]
  exact h

private theorem second (t : ℕ) (paid : Paid P (b9 (5867+65536*t))) :
    P (3^10*(5287+59049*t)-1) ↔ P (3^7*(5287+59049*t)-1) := by
  have h := paid (973400635+10871635968*t) (by omega) (by unfold Bottom;omega) (by unfold b9;omega)
  rw [show 9*(973400635+10871635968*t)-1=8760605714+2^27*729*t by omega,
    show 973400635+10871635968*t=973400635+2^27*81*t by ring,
    auxLabel inv 27 973400635 81 312192062 3486784401 t (by decide +kernel),
    auxLabel inv 27 8760605714 729 11562668 129140163 t (by decide +kernel)] at h
  rw [show 3^10*(5287+59049*t)-1=312192062+3486784401*t by clear * - t;norm_num;omega,
      show 3^7*(5287+59049*t)-1=11562668+129140163*t by clear * - t;norm_num;omega]
  exact h

private theorem endpt (t : ℕ) (paid : Paid P (b9 (5867+65536*t))) :
    P (43311103+483729408*t) ↔ P 1 := by
  rw [show 43311103+483729408*t=2^13*(5287+59049*t)-1 by omega,
      shortcutLabel_two_pow_mul_sub_one inv,first inv t paid,second inv t paid,
      ←shortcutLabel_two_pow_mul_sub_one inv]
  exact interval inv paid (by omega) (by unfold b9;omega)


private theorem startTop (y : ℕ) (paid : Paid P (height y)) :
    Q P (height y) ↔ (P (81*x y+485) ↔ P 1) := by
  have p := endpt inv (arg y) paid
  unfold height
  rw [nine inv]
  change (P (1+(48339+59049*(5867+65536*arg y))) ↔
    P (2+(48339+59049*(5867+65536*arg y)))) ↔ _
  rw [show 2+(48339+59049*(5867+65536*arg y))=2^3*(43311103+483729408*arg y) by ring,
    shortcutLabel_two_pow_mul inv,p]
  have q := norm inv 55 179586025176839421943 59049 y
  have e : nf 55 179586025176839421943 59049=(20200015875010307821613,239299329230617529590083) := by decide +kernel
  rw [e] at q
  change P _ ↔ P (20200015875010307821613+239299329230617529590083*y) at q
  rw [show 1+(48339+59049*(5867+65536*arg y))=179586025176839421943+2^55*59049*y by unfold arg;norm_num;omega,
    q,show 81*x y+485=20200015875010307821613+239299329230617529590083*y by unfold x;omega]

theorem paths (y : ℕ) (paid : Paid P (height y)) {n : ℕ} (hn : n ∈ starts y) :
    (Q P (height y) ↔ (P n ↔ P 1)) ∧ 0 < n := by
  have top := startTop inv y paid
  have eq : height y=b9 (3041305105536747+36028797018963968*y) := by unfold height arg b9;omega
  rw [eq] at paid
  have e0 := edge inv paid 82008769983335116795 19 32 249382912037164294088 2954312706550833698643 2244446208334478646719 26588814358957503287787
    (by decide +kernel) (by decide +kernel)
  have e1 := edge inv paid 328035079933340467186 21 32 2244446208334478646794 26588814358957503287787 249382912037164294085 2954312706550833698643
    (by decide +kernel) (by decide +kernel)
  have e2 := edge inv paid 218690053288893644788 22 31 748148736111492882284 8862938119652501095929 2244446208334478646733 26588814358957503287787
    (by decide +kernel) (by decide +kernel)
  have e3 := edge inv paid 291586737718524859723 24 30 748148736111492882284 8862938119652501095929 2244446208334478646794 26588814358957503287787
    (by decide +kernel) (by decide +kernel)
  have e4 := edge inv paid 777564633916066292596 27 29 748148736111492882284 8862938119652501095929 249382912037164294088 2954312706550833698643
    (by decide +kernel) (by decide +kernel)
  have e5 := edge inv paid 728144659469640497140 38 22 20200015875010307821613 239299329230617529590083 748148736111492882284 8862938119652501095929
    (by decide +kernel) (by decide +kernel)

  have h0 := e5.trans e4
  have h1 := h0.trans e0
  have h2 := e5.trans e3
  have h3 := h2.trans e1
  have h4 := e5.trans e2
  have r : 81*x y+485=20200015875010307821613+239299329230617529590083*y := by unfold x;omega
  rw [r] at top
  refine ⟨?_,?_⟩
  · simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with h|h|h|h|h|h|h
    · have rn : n=249382912037164294088+2954312706550833698643*y := by unfold x at h;omega
      rw [rn]
      exact top.trans (iff_congr h0 Iff.rfl)
    · have rn : n=20200015875010307821613+239299329230617529590083*y := by unfold x at h;omega
      rw [rn]
      exact top
    · have rn : n=748148736111492882284+8862938119652501095929*y := by unfold x at h;omega
      rw [rn]
      exact top.trans (iff_congr e5 Iff.rfl)
    · have rn : n=249382912037164294085+2954312706550833698643*y := by unfold x at h;omega
      rw [rn]
      exact top.trans (iff_congr h3 Iff.rfl)
    · have rn : n=2244446208334478646719+26588814358957503287787*y := by unfold x at h;omega
      rw [rn]
      exact top.trans (iff_congr h1 Iff.rfl)
    · have rn : n=2244446208334478646794+26588814358957503287787*y := by unfold x at h;omega
      rw [rn]
      exact top.trans (iff_congr h2 Iff.rfl)
    · have rn : n=2244446208334478646733+26588814358957503287787*y := by unfold x at h;omega
      rw [rn]
      exact top.trans (iff_congr h4 Iff.rfl)

  simp only [starts,List.mem_cons,List.not_mem_nil,or_false,x] at hn
  omega

theorem avoid {F y : ℕ} (paid : Paid P (height y)) (fail : ¬Q P (height y))
    (anchor : ∀ m, 0 < m → F*m < height y → (P m ↔ P 1))
    {n : ℕ} (mem : n ∈ starts y) (k : ℕ) :
    height y ≤ F*(shortcutStep^[k] n) := by
  obtain ⟨r,p⟩ := paths inv y paid mem
  by_contra! h
  exact fail (r.mpr ((invariantLabel_iterate inv k n).trans
    (anchor _ (shortcutIterate_pos p k) h)))

#print axioms paths
#print axioms avoid
end CollatzConjecture.B09SevenPaths

/-! Reverse any number of odd predecessors, with any intervening
even stretches. The exponent inequalities here are over natural numbers. -/
namespace CollatzConjecture.B09InverseSeven
open AdjacentSmoothTransport B09BottomDescent B09SevenPaths
set_option autoImplicit false
set_option maxHeartbeats 2200000

inductive Back : ℕ → ℕ → ℕ → Prop
  | base (n : ℕ) : Back n 0 0
  | odd {z v k a b : ℕ} (eq : 2^(k+1)*z=3*v+1) (prev : Back v a b) :
      Back z (a+1) (b+(k+1))

theorem upper (n d : ℕ) : 2^d * shortcutStep^[d] n ≤
    3^shortcutOddCount d n * (n+2^d-1) := by
  induction d generalizing n with
  | zero => simp [shortcutOddCount]
  | succ d ih =>
    have step : 2*(shortcutStep n+2^d-1) ≤ 3^(n%2)*(n+2^(d+1)-1) := by
      rw [pow_succ]
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · rw [shortcutStep_of_mod_two_eq_zero e,e,pow_zero];omega
      · rw [shortcutStep_of_mod_two_eq_one e,e,pow_one]
        have h : 0 < (2:ℕ)^d := by positivity
        omega
    rw [Function.iterate_succ_apply,shortcutOddCount_succ_mod,pow_add (3:ℕ)]
    calc
      _ = 2*(2^d * shortcutStep^[d] (shortcutStep n)) := by ring
      _ ≤ 2*(3^shortcutOddCount d (shortcutStep n)*(shortcutStep n+2^d-1)) :=
        Nat.mul_le_mul_left 2 (ih (shortcutStep n))
      _ = 3^shortcutOddCount d (shortcutStep n)*(2*(shortcutStep n+2^d-1)) := by ring
      _ ≤ 3^shortcutOddCount d (shortcutStep n)*(3^(n%2)*(n+2^(d+1)-1)) :=
        Nat.mul_le_mul_left _ step
      _ = _ := by ring

variable {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
include inv

theorem reach {z a b : ℕ} (path : Back z a b) (pos : 0 < z) :
    ∃ m, 0 < m ∧ (P z ↔ P m) ∧ 3^a*m ≤ 2^b*z := by
  induction path with
  | base n => exact ⟨n,pos,Iff.rfl,by simp⟩
  | @odd z v k a b eq _ ih =>
    rw [pow_succ',Nat.mul_assoc] at eq
    have step : shortcutStep v=2^k*z := by
      rw [shortcutStep_of_mod_two_eq_one (by omega)]
      omega
    have link := inv v
    rw [step,shortcutLabel_two_pow_mul inv] at link
    obtain ⟨m,p,u,h⟩ := ih (by omega)
    refine ⟨m,p,link.symm.trans u,?_⟩
    calc
      3^(a+1)*m = 3*(3^a*m) := by ring
      _ ≤ 3*(2^b*v) := Nat.mul_le_mul_left 3 h
      _ = 2^b*(3*v) := by ring
      _ ≤ 2^b*(2*(2^k*z)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(b+(k+1))*z := by ring

theorem necessary {F y n a b d : ℕ} (paid : Paid P (height y)) (fail : ¬Q P (height y))
    (anchor : ∀ m, 0 < m → F*m < height y → (P m ↔ P 1))
    (mem : n ∈ starts y) (path : Back (shortcutStep^[d] n) a b) :
    2^d * 3^a * height y ≤
      F * 2^b * (3^shortcutOddCount d n * (n+2^d-1)) := by
  obtain ⟨q,p⟩ := paths inv y paid mem
  obtain ⟨m,u,t,e⟩ := reach inv path (shortcutIterate_pos p d)
  have h : height y ≤ F*m := by
    by_contra! r
    exact fail (q.mpr ((invariantLabel_iterate inv d n).trans (t.trans (anchor m u r))))
  calc
    _ ≤ 2^d * 3^a * (F*m) := Nat.mul_le_mul_left _ h
    _ = F * 2^d * (3^a*m) := by ring
    _ ≤ F * 2^d * (2^b*shortcutStep^[d] n) := Nat.mul_le_mul_left _ e
    _ = F * 2^b * (2^d*shortcutStep^[d] n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (upper n d)

#print axioms upper
#print axioms reach
#print axioms necessary
end CollatzConjecture.B09InverseSeven
