import Collatz.Community.Ledger.Row314CompFiveGraph
import Mathlib.Data.Nat.ModEq

/-!
# Owners of the composite-five terminals that end at the Guarded (2,15) line

`B t = 6582034 + 18874368 t` is the (2,15) tile line of the Guarded route (part lean-ece6c7ad3453).
Every `Row314CompFiveGraph.Used i u c` path with `c = B t` starts at one of 21 explicit owner
families `u = u0 + du k`, `t = r + h k` (`fams`).  The proof is an induction on `Terminal` plus a
whole-graph Boolean check (`sample`, paged in `GuardedB15OwnersBlock*`), exactly in the style of
`Row314B15PrimitiveCut`, using one exact two-variable Diophantine lemma for every edge.
-/

namespace CollatzConjecture.GuardedB15Owners
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

theorem dioph_left {a m b n x y x0 y0 : ℕ} (hn : 0 < n)
    (e : a + m*x = b + n*y) (e0 : a + m*x0 = b + n*y0) (small : x0 < n / Nat.gcd n m) :
    ∃ k, x = x0 + n / Nat.gcd n m * k ∧ y = y0 + m / Nat.gcd n m * k := by
  have c1 : m*x ≡ m*x0 [MOD n] := by
    apply Nat.ModEq.add_left_cancel' a
    unfold Nat.ModEq
    rw [e, e0, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have c2 := Nat.ModEq.cancel_left_div_gcd hn c1
  have key : m * (n / Nat.gcd n m) = n * (m / Nat.gcd n m) := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left n m), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right n m),
      Nat.mul_comm]
  generalize n / Nat.gcd n m = p at c2 small key ⊢
  generalize m / Nat.gcd n m = q at key ⊢
  have hx : x % p = x0 := by
    unfold Nat.ModEq at c2; rw [c2]; exact Nat.mod_eq_of_lt small
  have hx' : x = x0 + p * (x / p) := by
    have := Nat.mod_add_div x p; omega
  refine ⟨x / p, hx', ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hn
  have : n*y + b = n*(y0 + q*(x/p)) + b := by
    calc n*y + b = a + m*(x0 + p*(x/p)) := by rw [← hx']; omega
      _ = (a + m*x0) + (m*p)*(x/p) := by ring
      _ = b + n*y0 + (n*q)*(x/p) := by rw [e0, key]
      _ = _ := by ring
  omega

theorem dioph {a m b n x y x0 y0 : ℕ} (hn : 0 < n) (hm : 0 < m)
    (e : a + m*x = b + n*y) (e0 : a + m*x0 = b + n*y0)
    (small : x0 < n / Nat.gcd n m ∨ y0 < m / Nat.gcd n m) :
    ∃ k, x = x0 + n / Nat.gcd n m * k ∧ y = y0 + m / Nat.gcd n m * k := by
  rcases small with s | s
  · exact dioph_left hn e e0 s
  · rw [Nat.gcd_comm] at s ⊢
    obtain ⟨k, hy, hx⟩ := dioph_left hm e.symm e0.symm s
    exact ⟨k, hx, hy⟩

theorem nosol {a m b n x y : ℕ} (bad : a % Nat.gcd n m ≠ b % Nat.gcd n m) :
    a + m*x ≠ b + n*y := by
  intro eq
  have f : m % Nat.gcd n m = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have g : n % Nat.gcd n m = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have same := congrArg (· % Nat.gcd n m) eq
  apply bad
  simpa [Nat.add_mod, Nat.mul_mod, f, g] using same


/-- An owner family: node `node`, parameters `u0 + du k`, tile index `t = r + h k`. -/
structure Fam where
  node : ℕ
  u0 : ℕ
  du : ℕ
  r : ℕ
  h : ℕ

def fams : List Fam := [
  ⟨143,125,256,29058,59049⟩,
  ⟨618,0,1,23408,24576⟩,
  ⟨837,1505,2048,10548200,14348907⟩,
  ⟨1050,546,1024,31499,59049⟩,
  ⟨1495,99,128,5113,6561⟩,
  ⟨2737,0,1,10096,49152⟩,
  ⟨3207,1654,8192,11923,59049⟩,
  ⟨3820,0,1,1258,6912⟩,
  ⟨3885,0,1,22384,49152⟩,
  ⟨4041,956,8192,45228935,387420489⟩,
  ⟨4244,26,128,460,2187⟩,
  ⟨4319,12,64,145,729⟩,
  ⟨4575,5236,8192,27514235,43046721⟩,
  ⟨4683,28,128,1051749,4782969⟩,
  ⟨2421,0,1,45387987824,51539607552⟩,
  ⟨3902,0,1,2715349680106,18786186952704⟩,
  ⟨4233,0,1,433236758506,782757789696⟩,
  ⟨4594,0,1,50761473514,115964116992⟩,
  ⟨4663,0,1,31963933567978,37572373905408⟩,
  ⟨4649,0,1,606754672,859963392⟩,
  ⟨4539,0,1,74612905750581226,410390516044136448⟩]

theorem fams_pos : ∀ f ∈ fams, 0 < f.du ∧ 0 < f.h := by decide

/-- `(i,u)` with tile index `t` lies on a listed owner family. -/
def In (i u t : ℕ) : Prop := ∃ f ∈ fams, f.node = i ∧ ∃ k, u = f.u0 + f.du*k ∧ t = f.r + f.h*k

def primOK (i : ℕ) (g : Form) : Bool :=
  decide (g.constant % Nat.gcd 18874368 g.slope ≠ 6582034 % Nat.gcd 18874368 g.slope) ||
  fams.any (fun f => f.node == i && f.du == 18874368 / Nat.gcd 18874368 g.slope &&
    f.h == g.slope / Nat.gcd 18874368 g.slope && decide (0 < g.slope) &&
    g.constant + g.slope*f.u0 == 6582034 + 18874368*f.r &&
    (decide (f.u0 < f.du) || decide (f.r < f.h)))

def viaOK (i : ℕ) (cf g : Form) (f : Fam) : Bool :=
  decide (offset cf g % Nat.gcd f.du (stride cf g) ≠ f.u0 % Nat.gcd f.du (stride cf g)) ||
  fams.any (fun e => e.node == i && e.du == f.du / Nat.gcd f.du (stride cf g) &&
    decide (0 < stride cf g) && decide (f.r ≤ e.r) && (e.r - f.r) % f.h == 0 &&
    offset cf g + stride cf g*e.u0 == f.u0 + f.du*((e.r - f.r)/f.h) &&
    e.h == f.h * (stride cf g / Nat.gcd f.du (stride cf g)) &&
    (decide (e.u0 < e.du) || decide ((e.r - f.r)/f.h < stride cf g / Nat.gcd f.du (stride cf g))))

/-- `j`'s header is the claim `d`. -/
def same (j : ℕ) (d : Claim) : Bool :=
  match Row314CompFiveData.header j with
  | none => false
  | some d' => d'.form == d.form && d'.fee == d.fee

def edgeOK (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => primOK i e.gate.form
  | some k =>
    match (n.claims Row314CompFiveData.header)[k]? with
    | none => true
    | some d => n.deps.all (fun j => !same j d || fams.all (fun f => f.node != j || viaOK i d.form e.gate.form f))

def sample (i : ℕ) : Bool :=
  match book.get i with
  | none => true
  | some node => node.edges.all (edgeOK i node)

def Good (start count : ℕ) := ∀ i, start ≤ i → i < start+count → sample i = true

theorem page {a n : ℕ} (ok : (List.range n).all (fun t => sample (a+t)) = true) : Good a n := by
  intro i ge lt
  have hit := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega : i-a<n))
  simpa only [show a+(i-a)=i by omega] using hit

theorem join {a n m : ℕ} (l : Good a n) (r : Good (a+n) m) : Good a (n+m) := by
  intro i ge lt
  by_cases test : i<a+n
  · exact l i ge test
  · exact r i (by omega) (by omega)

private theorem prim_step {i u t : ℕ} {g : Form} (ok : primOK i g = true)
    (ht : value g u = 6582034 + 18874368*t) : In i u t := by
  unfold primOK at ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at ok
  rcases ok with bad | ⟨f, mem, ⟨⟨⟨⟨⟨node, du⟩, h⟩, pos⟩, e0⟩, small⟩⟩
  · exact (nosol bad ht).elim
  · obtain ⟨k, hu, htk⟩ := dioph (by norm_num) pos ht e0 (by rw [← du, ← h]; simpa using small)
    exact ⟨f, mem, node, k, by rw [du]; exact hu, by rw [h]; exact htk⟩

private theorem via_step {i u t : ℕ} {cf g : Form} {f : Fam} (fmem : f ∈ fams)
    (ok : viaOK i cf g f = true) {kk : ℕ}
    (hu : offset cf g + stride cf g * u = f.u0 + f.du*kk) (ht : t = f.r + f.h*kk) : In i u t := by
  have fpos := fams_pos f fmem
  unfold viaOK at ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at ok
  rcases ok with bad | ⟨e, mem, ⟨⟨⟨⟨⟨⟨⟨node, du⟩, spos⟩, le⟩, dv⟩, e0⟩, h⟩, small⟩⟩
  · exact (nosol bad hu).elim
  · obtain ⟨k, hu', hk⟩ := dioph fpos.1 spos hu e0 (by rw [← du]; simpa using small)
    have split : e.r = f.r + f.h * ((e.r - f.r)/f.h) := by
      have := Nat.div_add_mod (e.r - f.r) f.h
      rw [dv] at this; omega
    refine ⟨e, mem, node, k, by rw [du]; exact hu', ?_⟩
    generalize (e.r - f.r)/f.h = k0 at split hk
    rw [ht, hk, h, split]
    ring

private theorem walk {G : ℕ → Option Node}
    (checked : ∀ i n, G i = some n → n.edges.all (edgeOK i n) = true)
    {i u c : ℕ} (used : Row314AffineTerminals.Terminal G Row314CompFiveData.header i u c) :
    ∀ t, c = 6582034 + 18874368*t → In i u t := by
  induction used with
  | @primitive i u n e found mem bare =>
    intro t ht
    have ok := List.all_eq_true.mp (checked i n found) e mem
    simp only [edgeOK, bare] at ok
    exact prim_step ok ht
  | @via i u n e k d j c found mem ref dep member index below ih =>
    intro t ht
    obtain ⟨f, fmem, fnode, kk, hu, htk⟩ := ih t ht
    have ok := List.all_eq_true.mp (checked i n found) e mem
    simp only [edgeOK, ref, dep] at ok
    have sj : same j d = true := by simp [same, index]
    have ok2 := List.all_eq_true.mp ok j member
    simp only [sj, Bool.not_true, Bool.false_or] at ok2
    have ok3 := List.all_eq_true.mp ok2 f fmem
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, fnode, not_true_eq_false, false_or] at ok3
    exact via_step fmem ok3 hu htk

set_option maxRecDepth 64000 in
set_option maxHeartbeats 5000000 in
private theorem after_end (k : ℕ) : book.get (k+4865) = none := by rfl

/-- Every composite-five terminal path ending at the Guarded (2,15) line `6582034 + 18874368 t`
starts on a listed owner family, given the paged whole-graph check. -/
theorem owners (complete : Good 0 4865) {i u t : ℕ}
    (path : Used i u (6582034 + 18874368*t)) : In i u t := by
  refine walk (G := book.get) ?_ path t rfl
  intro k n found
  by_cases small : k < 4865
  · have h := complete k (Nat.zero_le _) small
    unfold sample at h
    rw [found] at h
    exact h
  · have eq : k-4865+4865=k := by omega
    have h := after_end (k-4865)
    rw [eq, found] at h
    contradiction

#print axioms owners
end CollatzConjecture.GuardedB15Owners
