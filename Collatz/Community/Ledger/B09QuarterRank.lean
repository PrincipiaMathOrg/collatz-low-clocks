import Collatz.Community.Ledger.B09M9Descent
import Collatz.Community.Ledger.B09PaidQuarter

/-! The smaller budget in the B09 quarter equivalence works at every
parameter. The reverse comparison at price 45 is proved on a subfamily.
The leaf data come from B09Ternary149 and are checked again here under
the stronger price. Quarter paths are adapted from B09PaidQuarter. -/
namespace CollatzConjecture.B09QuarterRank
open B09BottomDescent AdjacentSmoothTransport B09ShiftRank B09ForkGraph
open B09NestedFork (nf scale turn Op)
open B09PaidQuarter (J S H)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def Earlier (P : ℕ → Prop) (bound : ℕ) : Prop :=
  ∀ x, 0 < x → x%9=1 → rank x=x → x<bound → Q P x

private def Cheap (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ x, 0 < x → x%9=1 → rank x=x → 16*x < 15*B → Q P x

private def good (a d c k l : ℕ) : Bool :=
  let s := 2^k*3^l
  decide (0<c ∧ c%9=1 ∧ s%9=0 ∧ B09M9Descent.free c s=true ∧
    16*c<15*b9 a ∧ 16*s≤15*(294912*d))

private def move (a d : ℕ) (x : Form) : Op → Option Form
  | .row c k l => if good a d c k l then turn x (nf k c (3^l)) (nf k (9*c-1) (9*3^l)) else none
  | .bit _ _ _ => none

private def walk (a d : ℕ) (x : Form) : List Op → Option Form
  | [] => some x
  | o::w => (move a d x o).bind (fun y => walk a d y w)

private def test (a q : ℕ) (w : List Op) : Bool :=
  walk a (3^q) (48340+59049*a,59049*3^q) w == some (48341+59049*a,59049*3^q)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem edgeOk {a d t c k l : ℕ} (paid : Cheap P (b9 (a+d*t)))
    (ok : good a d c k l=true) :
    P (value (nf k c (3^l)) t) ↔ P (value (nf k (9*c-1) (9*3^l)) t) := by
  simp only [good, decide_eq_true_eq] at ok
  obtain ⟨pos,cong,stride,fr,lo,hi⟩ := ok
  have h : Q P (c+2^k*3^l*t) := by
    apply paid _ (Nat.add_pos_left pos _) (test_mod _ _ _ _ _ cong stride)
      (B09M9Descent.low t fr)
    rw [show b9 (a+d*t)=b9 a+294912*d*t by unfold b9;ring]
    have h1 := Nat.mul_le_mul_right t hi
    rw [Nat.mul_assoc 16, Nat.mul_assoc 15] at h1
    rw [Nat.mul_add, Nat.mul_add 15]
    exact Nat.add_lt_add_of_lt_of_le lo h1
  unfold Q at h
  have e : 9*(c+2^k*3^l*t)-1=9*c-1+2^k*(9*3^l)*t := by
    rw [mul_add,show 9*(2^k*3^l*t)=2^k*(9*3^l)*t by ring];omega
  rw [e,scale inv k,scale inv k] at h
  exact h

omit inv in
private theorem turnEq {t : ℕ} {x y u v : Form} (eq : P (value u t) ↔ P (value v t))
    (ok : turn x u v=some y) : P (value x t) ↔ P (value y t) := by
  unfold turn at ok
  split_ifs at ok <;> simp_all

private theorem soundStep {a d t : ℕ} {x y : Form} {o : Op}
    (paid : Cheap P (b9 (a+d*t))) (h : move a d x o=some y) :
    P (value x t) ↔ P (value y t) := by
  cases o with
  | row c k l =>
    simp only [move] at h
    split at h
    · exact turnEq (edgeOk inv paid (by assumption)) h
    contradiction
  | bit u l i => simp [move] at h

private theorem soundWalk {a d t : ℕ} {x y : Form} {ops : List Op}
    (paid : Cheap P (b9 (a+d*t))) (h : walk a d x ops=some y) :
    P (value x t) ↔ P (value y t) := by
  induction ops generalizing x with
  | nil => simp only [walk,Option.some.injEq] at h;rw [h]
  | cons hd tl ih =>
    rw [walk] at h
    cases e : move a d x hd with
    | none => simp [e] at h
    | some z =>
      rw [e] at h
      exact (soundStep inv paid e).trans (ih h)

private theorem onePath (a q : ℕ) (w : List Op) (ok : test a q w=true) (t : ℕ)
    (paid : Cheap P (b9 (a+3^q*t))) : Q P (b9 (a+3^q*t)) := by
  unfold test at ok
  have h := soundWalk inv paid (beq_iff_eq.mp ok)
  rw [nine inv]
  unfold Near
  change (P (48340+59049*a+(59049*3^q)*t) ↔ P (48341+59049*a+(59049*3^q)*t)) at h
  rw [show 1+(48339+59049*(a+3^q*t))=48340+59049*a+(59049*3^q)*t by ring,
      show 2+(48339+59049*(a+3^q*t))=48341+59049*a+(59049*3^q)*t by ring]
  exact h

private def Covers (P : ℕ → Prop) (a d : ℕ) : Prop :=
  ∀ t, ((a+d*t)%19683≠7196 ∧ (a+d*t)%59049≠53123) → Cheap P (b9 (a+d*t)) → Q P (b9 (a+d*t))

omit inv in
private theorem split3 {P : ℕ → Prop} {a d : ℕ}
    (a0 : Covers P a (3*d)) (a1 : Covers P (a+d) (3*d))
    (a2 : Covers P (a+2*d) (3*d)) : Covers P a d := by
  intro t
  obtain ⟨u,h⟩ : ∃ u : ℕ, t=3*u ∨ t=1+3*u ∨ t=2+3*u := ⟨t/3,by omega⟩
  rcases h with h|h|h
  · rw [show a+d*t=a+3*d*u by rw [h]; ring]
    exact a0 u
  · rw [show a+d*t=a+d+3*d*u by rw [h]; ring]
    exact a1 u
  · rw [show a+d*t=a+2*d+3*d*u by rw [h]; ring]
    exact a2 u


private theorem r149d2187 : Covers P 149 2187 := by
  intro t _
  exact onePath inv 149 7 [.row 41375134 26 2, .row 23273515 22 4]
    (by decide +kernel) t

private theorem r878d2187 : Covers P 878 2187 := by
  intro t _
  exact onePath inv 878 7 [.row 121350862 25 2, .row 86391388 15 8, .row 136519723 22 4]
    (by decide +kernel) t

private theorem r1607d6561 : Covers P 1607 6561 := by
  intro t _
  exact onePath inv 1607 8 [.row 148009438 26 2, .row 249765931 22 5]
    (by decide +kernel) t

private theorem r3794d6561 : Covers P 3794 6561 := by
  intro t _
  exact onePath inv 3794 8 [.row 698672062 27 2, .row 663192622 19 7, .row 589504555 22 5]
    (by decide +kernel) t

private theorem r5981d177147 : Covers P 5981 177147 := by
  intro t _
  exact onePath inv 5981 11 [.row 326318590 30 2, .row 929243179 22 8]
    (by decide +kernel) t

private theorem r65030d177147 : Covers P 65030 177147 := by
  intro t _
  exact onePath inv 65030 11 [.row 1773772030 29 2, .row 5321316106 29 3, .row 2130929866 15 11, .row 8090874334 9 16]
    (by decide +kernel) t

private theorem r124079d177147 : Covers P 124079 177147 := by
  intro t _
  exact onePath inv 124079 11 [.row 13537539064 31 2, .row 9637564438 21 8, .row 19275128875 22 8]
    (by decide +kernel) t

private theorem r5981d59049 : Covers P 5981 59049 :=
  split3 (a:=5981) (d:=59049) (r5981d177147 inv) (r65030d177147 inv) (r124079d177147 inv)

private theorem r25664d59049 : Covers P 25664 59049 := by
  intro t _
  exact onePath inv 25664 10 [.row 1050045310 28 2, .row 1993445398 21 7, .row 3986890795 22 7]
    (by decide +kernel) t

private theorem r45347d59049 : Covers P 45347 59049 := by
  intro t _
  exact onePath inv 45347 10 [.row 3710703358 29 2, .row 7044538411 22 7]
    (by decide +kernel) t

private theorem r5981d19683 : Covers P 5981 19683 :=
  split3 (a:=5981) (d:=19683) (r5981d59049 inv) (r25664d59049 inv) (r45347d59049 inv)

private theorem r12542d19683 : Covers P 12542 19683 := by
  intro t _
  exact onePath inv 12542 9 [.row 1539523198 28 2, .row 1233009244 15 10, .row 1948459051 22 6]
    (by decide +kernel) t

private theorem r19103d19683 : Covers P 19103 19683 := by
  intro t _
  exact onePath inv 19103 9 [.row 1172414782 27 2, .row 2967674923 22 6]
    (by decide +kernel) t

private theorem r5981d6561 : Covers P 5981 6561 :=
  split3 (a:=5981) (d:=6561) (r5981d19683 inv) (r12542d19683 inv) (r19103d19683 inv)

private theorem r1607d2187 : Covers P 1607 2187 :=
  split3 (a:=1607) (d:=2187) (r1607d6561 inv) (r3794d6561 inv) (r5981d6561 inv)

private theorem r149d729 : Covers P 149 729 :=
  split3 (a:=149) (d:=729) (r149d2187 inv) (r878d2187 inv) (r1607d2187 inv)

private theorem r392d729 : Covers P 392 729 := by
  intro t _
  exact onePath inv 392 6 [.row 81362998 24 2, .row 68650030 19 5, .row 61022251 22 3]
    (by decide +kernel) t

private theorem r635d19683 : Covers P 635 19683 := by
  intro t _
  exact onePath inv 635 9 [.row 39020635 27 2, .row 98770987 22 6]
    (by decide +kernel) t

omit inv in
private theorem r7196d19683 : Covers P 7196 19683 := by
  intro t h
  exact False.elim (by omega)

private theorem r13757d177147 : Covers P 13757 177147 := by
  intro t _
  exact onePath inv 13757 11 [.row 3002051566 32 2, .row 2137202731 22 8]
    (by decide +kernel) t

private theorem r72806d177147 : Covers P 72806 177147 := by
  intro t _
  exact onePath inv 72806 11 [.row 7943476726 31 2, .row 11310145579 22 8]
    (by decide +kernel) t

private theorem r131855d1594323 : Covers P 131855 1594323 := by
  intro t _
  exact onePath inv 131855 13 [.row 6393745630 33 2, .row 12787491259 34 2, .row 25574982526 35 2, .row 20483088427 22 10]
    (by decide +kernel) t

private theorem r663296d1594323 : Covers P 663296 1594323 := by
  intro t _
  exact onePath inv 663296 13 [.row 128654197624 35 2, .row 65204730460 15 14, .row 103039574059 22 10]
    (by decide +kernel) t

private theorem r1194737d1594323 : Covers P 1194737 1594323 := by
  intro t _
  exact onePath inv 1194737 13 [.row 115866706366 34 2, .row 185596059691 22 10]
    (by decide +kernel) t

private theorem r131855d531441 : Covers P 131855 531441 :=
  split3 (a:=131855) (d:=531441) (r131855d1594323 inv) (r663296d1594323 inv) (r1194737d1594323 inv)

private theorem r309002d531441 : Covers P 309002 531441 := by
  intro t _
  exact onePath inv 309002 12 [.row 22475520334 32 2, .row 44951040667 33 2, .row 64002555964 24 8]
    (by decide +kernel) t

private theorem r486149d531441 : Covers P 486149 531441 := by
  intro t _
  exact onePath inv 486149 12 [.row 70720844446 33 2, .row 59670712504 28 5, .row 75520745515 22 9]
    (by decide +kernel) t

private theorem r131855d177147 : Covers P 131855 177147 :=
  split3 (a:=131855) (d:=177147) (r131855d531441 inv) (r309002d531441 inv) (r486149d531441 inv)

private theorem r13757d59049 : Covers P 13757 59049 :=
  split3 (a:=13757) (d:=59049) (r13757d177147 inv) (r72806d177147 inv) (r131855d177147 inv)

private theorem r33440d59049 : Covers P 33440 59049 := by
  intro t _
  exact onePath inv 33440 10 [.row 5472764146 30 2, .row 6926467132 24 6]
    (by decide +kernel) t

omit inv in
private theorem r53123d59049 : Covers P 53123 59049 := by
  intro t h
  exact False.elim (by omega)

private theorem r13757d19683 : Covers P 13757 19683 :=
  split3 (a:=13757) (d:=19683) (r13757d59049 inv) (r33440d59049 inv) r53123d59049

private theorem r635d6561 : Covers P 635 6561 :=
  split3 (a:=635) (d:=6561) (r635d19683 inv) r7196d19683 (r13757d19683 inv)

private theorem r2822d6561 : Covers P 2822 6561 := by
  intro t _
  exact onePath inv 2822 8 [.row 519715090 27 2, .row 702407602 10 13, .row 123330826 17 7, .row 584679484 24 4]
    (by decide +kernel) t

private theorem r5009d59049 : Covers P 5009 59049 := by
  intro t _
  exact onePath inv 5009 10 [.row 819882910 30 2, .row 461184139 26 4, .row 1037664316 24 6]
    (by decide +kernel) t

private theorem r24692d59049 : Covers P 24692 59049 := by
  intro t _
  exact onePath inv 24692 10 [.row 2020554190 29 2, .row 3835895851 22 7]
    (by decide +kernel) t

private theorem r44375d177147 : Covers P 44375 177147 := by
  intro t _
  exact onePath inv 44375 11 [.row 9683111800 32 2, .row 1938809098 17 10, .row 9191391292 24 7]
    (by decide +kernel) t

private theorem r103424d177147 : Covers P 103424 177147 := by
  intro t _
  exact onePath inv 103424 11 [.row 5642003422 30 2, .row 11284006843 31 2, .row 21421981756 24 7]
    (by decide +kernel) t

private theorem r162473d177147 : Covers P 162473 177147 := by
  intro t _
  exact onePath inv 162473 11 [.row 17726457790 31 2, .row 25239429163 22 8]
    (by decide +kernel) t

private theorem r44375d59049 : Covers P 44375 59049 :=
  split3 (a:=44375) (d:=59049) (r44375d177147 inv) (r103424d177147 inv) (r162473d177147 inv)

private theorem r5009d19683 : Covers P 5009 19683 :=
  split3 (a:=5009) (d:=19683) (r5009d59049 inv) (r24692d59049 inv) (r44375d59049 inv)

private theorem r11570d19683 : Covers P 11570 19683 := by
  intro t _
  exact onePath inv 11570 9 [.row 1420218550 28 2, .row 1797464107 22 6]
    (by decide +kernel) t

private theorem r18131d19683 : Covers P 18131 19683 := by
  intro t _
  exact onePath inv 18131 9 [.row 4451049838 29 2, .row 1782430300 15 10, .row 2816679979 22 6]
    (by decide +kernel) t

private theorem r5009d6561 : Covers P 5009 6561 :=
  split3 (a:=5009) (d:=6561) (r5009d19683 inv) (r11570d19683 inv) (r18131d19683 inv)

private theorem r635d2187 : Covers P 635 2187 :=
  split3 (a:=635) (d:=2187) (r635d6561 inv) (r2822d6561 inv) (r5009d6561 inv)

private theorem r1364d2187 : Covers P 1364 2187 := by
  intro t _
  exact onePath inv 1364 7 [.row 376919452 26 2, .row 339610546 10 12, .row 59629834 17 6, .row 282689596 24 3]
    (by decide +kernel) t

private theorem r2093d6561 : Covers P 2093 6561 := by
  intro t _
  exact onePath inv 2093 8 [.row 72280756 23 3, .row 385497370 27 2, .row 260504542 9 13]
    (by decide +kernel) t

private theorem r4280d6561 : Covers P 4280 6561 := by
  intro t _
  exact onePath inv 4280 8 [.row 147778228 23 3, .row 788150548 27 2, .row 665002027 22 5]
    (by decide +kernel) t

private theorem r6467d6561 : Covers P 6467 6561 := by
  intro t _
  exact onePath inv 6467 8 [.row 223275700 23 3, .row 595401868 26 2]
    (by decide +kernel) t

private theorem r2093d2187 : Covers P 2093 2187 :=
  split3 (a:=2093) (d:=2187) (r2093d6561 inv) (r4280d6561 inv) (r6467d6561 inv)

private theorem r635d729 : Covers P 635 729 :=
  split3 (a:=635) (d:=729) (r635d2187 inv) (r1364d2187 inv) (r2093d2187 inv)

private theorem r149d243 : Covers P 149 243 :=
  split3 (a:=149) (d:=243) (r149d729 inv) (r392d729 inv) (r635d729 inv)


/-- All table addresses can be taken unmarked and strictly below 15H/16. -/
theorem direct149 (j : ℕ) (base : j%243=149)
    (h : j%19683≠7196) (k : j%59049≠53123)
    (paid : ∀ x, 0<x → x%9=1 → rank x=x → 16*x<15*b9 j → Q P x) :
    Q P (b9 j) := by
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, j=149+243*u := ⟨j/243,by omega⟩
  exact r149d243 inv u ⟨h,k⟩ paid

private theorem anchor {t : ℕ} (p : Paid P (38*(2*S t))) : P (S t) ↔ P 1 := by
  unfold S at p
  have a := B09TritTransport.switch inv p t 5416498 18 3 135566 11 1220089 13
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := B09TritTransport.switch inv p t 1354123 16 3 135566 11 406700 12
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := B09TritTransport.switch inv p t 112843 14 2 45191 10 406700 12
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  exact a.symm.trans (b.trans (c.symm.trans (interval inv p (by positivity) (by norm_num;omega))))

private theorem one {d : ℕ} (p : Paid P (38*(2*S (4*d+1)))) : P (3*S (4*d+1)+1) ↔ P 1 := by
  unfold S at p
  have a := B09TritTransport.switch inv p d 56224756 19 5 6332429 15 6332428 15
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := B09TritTransport.switch inv p d 33318379 23 2 18997286 16 6332429 15
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := B09TritTransport.switch inv p d 133273522 25 2 26060 10 18997286 16
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have u := B09TritTransport.image inv 8443237 2 14 d
  rw [show shortcutStep^[2] 8443237=6332428 by decide +kernel,
      show shortcutOddCount 2 8443237+14=15 by decide +kernel] at u
  rw [show 3*S (4*d+1)+1=8443237+2^2*3^14*d by unfold S;norm_num;omega]
  exact u.trans (a.symm.trans (b.symm.trans (c.symm.trans
    (interval inv p (by positivity) (by norm_num;omega)))))

private theorem three {d : ℕ} (p : Paid P (38*(2*S (4*d+3)))) : P (3*S (4*d+3)+1) ↔ P 1 := by
  unfold S at p
  have a := B09TritTransport.switch inv p d 119925748 19 5 40520648 16 40520645 16
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have b := B09TritTransport.switch inv p d 24012235 4 13 40520648 16 121561940 17
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have c := B09TritTransport.switch inv p d 284268466 25 2 166754 11 121561940 17
    (by unfold Bottom;decide) (by norm_num;omega) (by decide +kernel) (by decide +kernel)
  have u := B09TritTransport.image inv 18009175 2 14 d
  rw [show shortcutStep^[2] 18009175=40520645 by decide +kernel,
      show shortcutOddCount 2 18009175+14=16 by decide +kernel] at u
  rw [show 3*S (4*d+3)+1=18009175+2^2*3^14*d by unfold S;norm_num;omega]
  exact u.trans (a.symm.trans (b.trans (c.symm.trans
    (interval inv p (by positivity) (by norm_num;omega)))))

private theorem other {t : ℕ} (p : Paid P (38*(2*S t))) : P (3*S t+1) ↔ P 1 := by
  by_cases e : t%2=0
  · have o : S t%2=1 := by unfold S;norm_num;omega
    have g := odd_label inv o (show 2*((3*S t+1)/2)=3*S t+1 by omega)
    have l := double_label inv ((3*S t+1)/2)
    rw [show 2*((3*S t+1)/2)=3*S t+1 by omega] at l
    exact l.trans (g.symm.trans (anchor inv p))
  by_cases h : t%4=1
  · rw [show t=4*(t/4)+1 by omega] at p ⊢
    exact one inv p
  rw [show t=4*(t/4)+3 by omega] at p ⊢
  exact three inv p



/-- The equivalence itself works on the entire quarter at price 38. -/
theorem quarter38 {t : ℕ} (p : Paid P (38*(2*S t))) :
    Q P (H t) ↔ Q P (2*S t) := by
  obtain ⟨x,_,v,_⟩ := B09PaidQuarter.inputs inv t
  have k := x.trans (other inv p)
  have h : Q P (H t) ↔ (P 1 ↔ P (8*S t-1)) :=
    (B09PaidQuarter.direct inv t).trans (iff_congr k v)
  exact h.trans (iff_congr ((double_label inv _).trans (anchor inv p)).symm
    (B09PaidQuarter.edge inv t).1)

omit inv in
private theorem rankBottom {x : ℕ} (h : Bottom x) : rank x=x := by
  have a : B09M9Descent.free x 576=true := by
    simp only [B09M9Descent.free,decide_eq_true_eq]
    rcases h with h|h|h
    · exact Or.inl ⟨by decide,Or.inr (Or.inr h)⟩
    · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inr (Or.inr h))⟩)
    · exact Or.inr (Or.inl ⟨by decide,Or.inr (Or.inl h)⟩)
  simpa using B09M9Descent.low 0 a

/-- On this subfamily only unmarked residue-1 comparisons below 45c
are required to prove the residue-8 comparison at c. -/
theorem price45 (t : ℕ) (base : J t%243=149)
    (h : J t%19683≠7196) (k : J t%59049≠53123)
    (e : Earlier P (45*(2*S t))) : Q P (2*S t) := by
  have hsize : b9 (J t)<48*(2*S t) := (B09PaidQuarter.sizes t).2.2.2.2.1
  have p : Paid P (38*(2*S t)) := by
    intro x pos bot lt
    exact e x pos (by unfold Bottom at bot; omega) (rankBottom bot) (by omega)
  apply (quarter38 inv p).mp
  apply direct149 inv (J t) base h k
  intro x pos modx free lt
  exact e x pos modx free (by omega)

/-- A failed target in the indicated family returns to the M9 domain
at a smaller price. -/
theorem return45 (t : ℕ) (base : J t%243=149)
    (h : J t%19683≠7196) (k : J t%59049≠53123) (f : ¬Q P (2*S t)) :
    45*(2*S t)<H t ∧ ∃ x, 0<x ∧ x%9=1 ∧ rank x=x ∧ x<45*(2*S t) ∧ ¬Q P x := by
  constructor
  · have e := (B09PaidQuarter.sizes t).2.2.2.1
    omega
  by_contra no
  apply f
  apply price45 inv t base h k
  intro x pos m fee lt
  exact Classical.byContradiction (fun g => no ⟨x,pos,m,fee,lt,g⟩)

end CollatzConjecture.B09QuarterRank
