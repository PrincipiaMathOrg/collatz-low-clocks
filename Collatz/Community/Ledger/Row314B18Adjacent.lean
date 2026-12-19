import Collatz.Ledger.MixedResiduesMore

/-! Original B18 node 2143. Primitive 9 is the buyer. Primitive 10
has the same upper image and its lower image is the predecessor of the
buyer's lower image. The actual affordability test is an explicit premise.
The final lemma treats the other physical hull, node 2526. -/

namespace CollatzConjecture.Row314B18Adjacent

open Function
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def buyer (q : ℕ) := 189174935314 + 391378894848*q
def other (q : ℕ) := 42038874514 + 86973087744*q
def left (q : ℕ) := 187261621 + 387420489*q
def top (q : ℕ) := 5056063745 + 10460353203*q

private theorem travel (h a m x y t : ℕ) (p : m=2^h*(m/2^h))
    (u : shortcutStep^[h] a=x) (v : shortcutSlope h a*(m/2^h)=y) :
    shortcutStep^[h] (a+m*t)=x+y*t := by
  rw [show a+m*t=a+2^h*(m/2^h*t) by rw [← Nat.mul_assoc,p.symm],
    shortcutIterate_add_pow, u, ← Nat.mul_assoc, v]

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply]; exact (inv n).trans (ih _)

theorem endpoints (q : ℕ) :
    shortcutStep^[29] (buyer q)=left q+1 ∧
    shortcutStep^[30] (other q)=left q ∧
    shortcutStep^[29] (9*buyer q-1)=top q ∧
    shortcutStep^[30] (9*other q-1)=top q := by
  unfold buyer other left top
  rw [show 9*(189174935314+391378894848*q)-1=1702574417825+3522410053632*q by omega,
      show 9*(42038874514+86973087744*q)-1=378349870625+782757789696*q by omega,
      show 187261621+387420489*q+1=187261622+387420489*q by omega]
  refine ⟨?_,?_,?_,?_⟩ <;> apply travel <;> decide +kernel

theorem adjacent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (q : ℕ) (paid : P (other q) ↔ P (9*other q-1)) :
    (P (buyer q) ↔ P (9*buyer q-1)) ↔ (P (left q+1) ↔ P (left q)) := by
  obtain ⟨a,b,c,d⟩ := endpoints q
  rw [labels inv 30 (other q), labels inv 30 (9*other q-1), b,d] at paid
  rw [labels inv 29 (buyer q), labels inv 29 (9*buyer q-1),a,c,← paid]

theorem priced {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (q : ℕ)
    (low : W (other q) < W (buyer q))
    (below : ∀ d, 0<d → d%9=1 → W d < W (buyer q) → (P d ↔ P (9*d-1))) :
    (P (buyer q) ↔ P (9*buyer q-1)) ↔ (P (left q+1) ↔ P (left q)) :=
  adjacent inv q (below _ (by unfold other; omega) (by unfold other; omega) low)

private theorem agree {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h a b m t : ℕ) (p : m=2^h*(m/2^h))
    (u : shortcutStep^[h] a=shortcutStep^[h] b)
    (v : shortcutSlope h a=shortcutSlope h b) :
    P (a+m*t) ↔ P (b+m*t) := by
  rw [labels inv h (a+m*t), labels inv h (b+m*t),
    travel h a m _ _ t p rfl rfl,travel h b m _ _ t p rfl rfl, u,v]

theorem five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (cl : q%16=5 ∨ q%128=97)
    (paid : P (other q) ↔ P (9*other q-1)) :
    P (buyer q) ↔ P (9*buyer q-1) := by
  apply (adjacent inv q paid).mpr
  unfold left
  rcases cl with h | h
  · convert agree inv 4 2124364067 2124364066 6198727824 (q/16)
      (by decide) (by decide +kernel) (by decide +kernel) using 2 <;> omega
  · convert agree inv 7 37767049055 37767049054 49589822592 (q/128)
      (by decide) (by decide +kernel) (by decide +kernel) using 2 <;> omega

theorem direct (q : ℕ) (cl : q%262144=37901) :
    shortcutStep^[47] (buyer q)=shortcutStep^[47] (9*buyer q-1) := by
  obtain ⟨a,_,b,_⟩ := endpoints q
  rw [show 47=18+29 by rfl,iterate_add_apply,iterate_add_apply,a,b]
  unfold left top
  have h := travel 18 14683811215211 101559956668416 1102529358479 7625597484987
    (q/262144) (by decide) (by decide +kernel) (by decide +kernel)
  have k := travel 18 396462902810648 2742118830047232 1102529358479 7625597484987
    (q/262144) (by decide) (by decide +kernel) (by decide +kernel)
  convert h.trans k.symm using 2 <;> omega

theorem hull2526 (t : ℕ) :
    shortcutStep^[14] (21597490+35831808*t) = 2882918+4782969*t ∧
    shortcutStep^[14] (9*(21597490+35831808*t)-1) = 2882917+4782969*t ∧
    393218*(2882918+4782969*t) ≤ 1791382286098+2972033482752*t := by
  rw [show 9*(21597490+35831808*t)-1=194377409+322486272*t by omega]
  refine ⟨?_,?_,by omega⟩ <;> apply travel <;> decide +kernel


/-- Nine issuer occurrences remaining in the joint preimage screen.
The hypotheses here are just the residue classes, with the earlier comparison
exposed. This does not require SparsePrior or a statement about the catalogue. -/
def Nine (q : ℕ) : Prop :=
  q%262144=163629 ∨ q%262144=237141 ∨ q%1048576=300045 ∨
  q%2048=1953 ∨ q%8192=4705 ∨ q%497664=427489 ∨ q%1492992=980449 ∨
  q%1492992=1478113 ∨ q%2097152=2042004

theorem residual {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (key : Nine q) (paid : P (other q) ↔ P (9*other q-1))
    (bad : ¬(P (buyer q) ↔ P (9*buyer q-1))) :
    (q%262144=163629 ∨ q%2048=1953 ∨ q%2097152=2042004) ∧
    ¬(P (left q+1) ↔ P (left q)) := by
  refine ⟨?_,fun h => bad ((adjacent inv q paid).mpr h)⟩
  have miss : ¬(q%16=5 ∨ q%128=97) := fun h => bad (five inv h paid)
  have apart : q%262144 ≠ 37901 := by
    intro hit
    apply bad
    rw [labels inv 47 (buyer q),labels inv 47 (9*buyer q-1),direct q hit]
  unfold Nine at key
  omega

def owner (q : ℕ) := 541234+1119744*q

theorem upper0 (t : ℕ) :
    shortcutStep^[27] (9*owner (163629+262144*t)-1) =
    shortcutStep^[8] (185722893915+297538935552*t) ∧
    7*196609*(185722893915+297538935552*t) < 4*buyer (163629+262144*t) := by
  unfold owner buyer
  constructor
  · rw [show 9*(541234+1119744*(163629+262144*t))-1=1649008189889+2641807540224*t by omega]
    exact (travel 27 1649008189889 2641807540224 528874959629 847288609443 t
      (by decide) (by decide +kernel) (by decide +kernel)).trans
      (travel 8 185722893915 297538935552 528874959629 847288609443 t
      (by decide) (by decide +kernel) (by decide +kernel)).symm
  · omega

theorem upper3 (t : ℕ) :
    shortcutStep^[20] (9*owner (1953+2048*t)-1) =
    shortcutStep^[1] (2217244561+2324522934*t) ∧
    7*196609*(2217244561+2324522934*t) < 4*buyer (1953+2048*t) := by
  unfold owner buyer
  constructor
  · rw [show 9*(541234+1119744*(1953+2048*t))-1=19686611393+20639121408*t by omega]
    exact (travel 20 19686611393 20639121408 3325866842 3486784401 t
      (by decide) (by decide +kernel) (by decide +kernel)).trans
      (travel 1 2217244561 2324522934 3325866842 3486784401 t
      (by decide) (by decide +kernel) (by decide +kernel)).symm
  · omega

theorem upper8 (t : ℕ) :
    shortcutStep^[30] (9*owner (2042004+2097152*t)-1) =
    shortcutStep^[3] (2200021284967+2259436291848*t) ∧
    7*196609*(2200021284967+2259436291848*t) < 4*buyer (2042004+2097152*t) := by
  unfold owner buyer
  constructor
  · rw [show 9*(541234+1119744*(2042004+2097152*t))-1=20578700413889+21134460321792*t by omega]
    exact (travel 30 20578700413889 21134460321792 7425071836766 7625597484987 t
      (by decide) (by decide +kernel) (by decide +kernel)).trans
      (travel 3 2200021284967 2259436291848 7425071836766 7625597484987 t
      (by decide) (by decide +kernel) (by decide +kernel)).symm
  · omega


/-- An actual owner with an upper nonreach and a failed comparison on the
nine occurrences has a nonreaching positive input within this smaller window. -/
theorem narrow {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (key : Nine q) (paid : P (other q) ↔ P (9*other q-1))
    (bad : ¬(P (buyer q) ↔ P (9*buyer q-1))) (fail : ¬P (9*owner q-1)) :
    ∃ y : ℕ, 0<y ∧ 7*196609*y < 4*buyer q ∧ ¬P y := by
  have lift (r x a b : ℕ) (e : shortcutStep^[a] (9*owner r-1) = shortcutStep^[b] x)
      (no : ¬P (9*owner r-1)) : ¬P x := by
    rw [labels inv a _,e] at no
    exact fun t => no ((labels inv b _).mp t)
  rcases (residual inv key paid bad).1 with h|h|h
  · let t := q/262144
    have eq : q=163629+262144*t := by unfold t; omega
    rw [eq] at fail ⊢
    exact ⟨185722893915+297538935552*t, by omega, (upper0 t).2, lift _ _ _ _ (upper0 t).1 fail⟩
  · let t := q/2048
    have eq : q=1953+2048*t := by unfold t; omega
    rw [eq] at fail ⊢
    exact ⟨2217244561+2324522934*t, by omega, (upper3 t).2, lift _ _ _ _ (upper3 t).1 fail⟩
  · let t := q/2097152
    have eq : q=2042004+2097152*t := by unfold t; omega
    rw [eq] at fail ⊢
    exact ⟨2200021284967+2259436291848*t, by omega, (upper8 t).2, lift _ _ _ _ (upper8 t).1 fail⟩

#print axioms endpoints
#print axioms priced
#print axioms five
#print axioms direct
#print axioms hull2526
#print axioms residual
#print axioms narrow
end CollatzConjecture.Row314B18Adjacent
