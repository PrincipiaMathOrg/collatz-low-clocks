import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Nine-bit simultaneous extension: finite G/transition core and block
extension step.

Source: jackrichardson note `n-2dbbad1716`, triage `n-0b16f3c3b0`,
part `lean-d020e5964a64`.

Plain significance: `G` is the set of residues mod 512 whose first nine
shortcut steps contain at least six odd values; it has 130 elements.
The transition count `#{q in G : (v + u*q) % 512 in G}` is at least 11
for every `u % 8 in {1,3}` and every `v < 512`, tight at `(83,347)`.
That finite check is done here in an exact 512-bit mask encoding
(SWAP popcount of `Gmask &&& rotMask (permMask u) v`), split into four
`u`-chunks for kernel memory.  The tight case is also checked in the
literal filter-count form.

Also proved: the affine shift lemma
`iter n (x + 2^n * t) = iter n x + 3^(oddCount n x) * t` with odd-count
invariance, `good` depends only on the residue mod 512, and the block
extension step: from a nodup list of seeds `s < 512^r` whose two arms
are good on `r` aligned 9-blocks, together with, for each seed, a nodup
list of at least 11 lift digits `a in [512,1024)` making both last
blocks good, one obtains a nodup list of at least `11^(r+1)` integers
in `[512^(r+1), 2*512^(r+1))` good on `r+1` blocks.

Explicit remaining links (not proved here): equivalence of the mask
popcount with the literal filter count for all `(u,v)`, and deriving
the 11 lift digits per seed from the transition count (the bijection
`a |-> (Vx + Ux*a) % 512`).  No callback is discharged.
-/

namespace NineBitExtension

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- Iterate the shortcut step. -/
def iter : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

/-- Number of odd values among `n, T n, ..., T^(k-1) n`. -/
def oddCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) + oddCount k (T n)

/-- At least six odd values in the first nine shortcut steps. -/
def good (u : Nat) : Prop := 6 <= oddCount 9 u

instance (u : Nat) : Decidable (good u) := by unfold good; infer_instance

/-- The 130 good residues mod 512 (jackrichardson `n-2dbbad1716`). -/
def Glist : List Nat := [27, 31, 41, 47, 54, 55, 62, 63, 71, 73, 82, 83, 91, 94, 95, 103, 105, 107, 108, 109, 110, 111, 121, 124, 125, 126, 127, 129, 137, 142, 143, 155, 159, 161, 164, 165, 166, 167, 169, 175, 182, 183, 187, 191, 206, 207, 219, 222, 223, 225, 231, 233, 235, 239, 242, 243, 251, 252, 253, 254, 255, 263, 265, 274, 275, 281, 283, 287, 295, 297, 303, 310, 311, 313, 318, 319, 327, 334, 335, 337, 338, 339, 347, 353, 359, 367, 377, 379, 382, 383, 393, 395, 411, 412, 413, 414, 415, 423, 425, 427, 444, 445, 446, 447, 450, 451, 455, 462, 463, 466, 467, 470, 471, 478, 479, 481, 487, 489, 491, 495, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]

theorem g_count : ((List.range 512).filter (fun u => decide (good u))).length = 130 := by
  decide +kernel

theorem glist_eq : Glist = (List.range 512).filter (fun u => decide (good u)) := by
  decide +kernel

/-- Bitmask of `Glist`: bit `q` set iff `q` is in the list. -/
def Gmask : Nat := Glist.foldl (fun m q => m ||| (1 <<< q)) 0

def mask512 : Nat := 2 ^ 512 - 1

/-- SWAR popcount for 512-bit masks. -/
def popcount (x0 : Nat) : Nat :=
  let x1 := x0 - ((x0 >>> 1) &&& 4469269309980865699858008332735282042493121940197464459241187147907254676691182325600624766055634475896677286062162016951251294270648856648811216335361365)
  let x2 := (x1 &&& 2681561585988519419914804999641169225495873164118478675544712288744352806014709395360374859633380685538006371637297210170750776562389313989286729801216819) + ((x1 >>> 2) &&& 2681561585988519419914804999641169225495873164118478675544712288744352806014709395360374859633380685538006371637297210170750776562389313989286729801216819)
  let x3 := (x2 + (x2 >>> 4)) &&& 788694584114270417622001470482696831028197989446611375160209496689515531180796880988345546950994319275884226952146238285514934283055680585084332294475535
  let x4 := (x3 + (x3 >>> 8)) &&& 52170458871371973150093482483291230068013096578180518979469110675960171323243373450590950576524916061050707619402669458574917831953099493954994743214335
  let x5 := (x4 + (x4 >>> 16)) &&& 204583791292591926691396081575382549208529011407180575518006033900266475884974090617542369930984076593222635430161375266700549045759594884514604711935
  let x6 := (x5 + (x5 >>> 32)) &&& 3121748549589153507255220667214744133005063442417264435278786581112765113115492710770662312255297115872319494912905282327171554901817584187867135
  let x7 := (x6 + (x6 >>> 64)) &&& 726838724295606890509921801691610055143498307623095356558689689527106077364635040561028680485123622079561121241075102686324128571457535
  let x8 := (x7 + (x7 >>> 128)) &&& 39402006196394479212279040100143613804963947181228130472524722419237033863644280909115546629308921431406146628878335
  (x8 + (x8 >>> 256)) &&& 1023

/-- Bitmask of `{(u*q) % 512 : q in G}`. -/
def permMask (u : Nat) : Nat :=
  Glist.foldl (fun m q => m ||| (1 <<< ((u * q) % 512))) 0

/-- Rotate a 512-bit mask left by `v` positions. -/
def rotMask (m v : Nat) : Nat := ((m <<< v) ||| (m >>> (512 - v))) &&& mask512

/-- Mask form of the transition count. -/
def maskCount (u v : Nat) : Nat := popcount (Gmask &&& rotMask (permMask u) v)

theorem popcount_gmask : popcount Gmask = 130 := by decide +kernel

theorem tight_mask : maskCount 83 347 = 11 := by decide +kernel

/-- Literal filter form of the transition count. -/
def transCount (u v : Nat) : Nat :=
  (Glist.filter (fun q => decide (good ((v + u * q) % 512)))).length

theorem tight_count : transCount 83 347 = 11 := by decide +kernel

/-- Admissible multipliers in a `u`-chunk. -/
def Uchunk (lo hi : Nat) : List Nat :=
  (List.range 512).filter (fun u => decide (lo <= u ∧ u < hi ∧ (u % 8 = 1 ∨ u % 8 = 3)))

theorem transition_chunk1 :
    (Uchunk 0 128).all (fun u => (List.range 512).all (fun v => decide (11 <= maskCount u v))) = true := by
  decide +kernel

theorem transition_chunk2 :
    (Uchunk 128 256).all (fun u => (List.range 512).all (fun v => decide (11 <= maskCount u v))) = true := by
  decide +kernel

theorem transition_chunk3 :
    (Uchunk 256 384).all (fun u => (List.range 512).all (fun v => decide (11 <= maskCount u v))) = true := by
  decide +kernel

theorem transition_chunk4 :
    (Uchunk 384 512).all (fun u => (List.range 512).all (fun v => decide (11 <= maskCount u v))) = true := by
  decide +kernel

/-- Transition lower bound in mask form, all admissible `u`, all `v`. -/
theorem transition_mask {u v : Nat} (hu : u < 512) (hu8 : u % 8 = 1 ∨ u % 8 = 3)
    (hv : v < 512) : 11 <= maskCount u v := by
  have hchunk : ∀ lo hi : Nat, lo <= u -> u < hi ->
      (Uchunk lo hi).all (fun u => (List.range 512).all (fun v => decide (11 <= maskCount u v))) = true ->
      11 <= maskCount u v := by
    intro lo hi hlo hhi hall
    rw [List.all_eq_true] at hall
    have hmem : u ∈ Uchunk lo hi := by
      simp [Uchunk, hlo, hhi, hu, hu8]
    have h1 := hall u hmem
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    exact of_decide_eq_true h2
  rcases Nat.lt_or_ge u 128 with h | h
  · exact hchunk 0 128 (Nat.zero_le _) h transition_chunk1
  rcases Nat.lt_or_ge u 256 with h' | h'
  · exact hchunk 128 256 h h' transition_chunk2
  rcases Nat.lt_or_ge u 384 with h'' | h''
  · exact hchunk 256 384 h' h'' transition_chunk3
  · exact hchunk 384 512 h'' hu transition_chunk4

/-- Affine shift lemma: shifting the start by `2^n * t` preserves the
parity word of length `n` and shifts the endpoint by `3^(oddCount) * t`. -/
theorem iter_add_pow : ∀ (n x t : Nat),
    iter n (x + 2 ^ n * t) = iter n x + 3 ^ (oddCount n x) * t ∧
    oddCount n (x + 2 ^ n * t) = oddCount n x := by
  intro n
  induction n with
  | zero => intro x t; simp [iter, oddCount]
  | succ n ih =>
    intro x t
    have hpar : (x + 2 ^ (n + 1) * t) % 2 = x % 2 := by
      have : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by
        rw [pow_succ]; ring
      omega
    by_cases hx : x % 2 = 1
    · have hT : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * (3 * t) := by
        unfold T
        rw [if_pos (by omega : (x + 2 ^ (n + 1) * t) % 2 = 1), if_pos hx]
        have h1 : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by rw [pow_succ]; ring
        have h2 : 2 ^ n * (3 * t) = 3 * (2 ^ n * t) := by ring
        omega
      obtain ⟨hiter, hcount⟩ := ih (T x) (3 * t)
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) = _
        rw [hT, hiter]
        show iter n (T x) + 3 ^ (oddCount n (T x)) * (3 * t) =
          iter n (T x) + 3 ^ (x % 2 + oddCount n (T x)) * t
        rw [hx]
        have : (1 + oddCount n (T x)) = oddCount n (T x) + 1 := by omega
        rw [this, pow_succ]
        ring
      · show (x + 2 ^ (n + 1) * t) % 2 + oddCount n (T (x + 2 ^ (n + 1) * t)) =
          x % 2 + oddCount n (T x)
        rw [hpar, hT, hcount]
    · have hx0 : x % 2 = 0 := by omega
      have hT : T (x + 2 ^ (n + 1) * t) = T x + 2 ^ n * t := by
        unfold T
        rw [if_neg (by omega : ¬ (x + 2 ^ (n + 1) * t) % 2 = 1), if_neg hx]
        have h1 : 2 ^ (n + 1) * t = 2 * (2 ^ n * t) := by rw [pow_succ]; ring
        omega
      obtain ⟨hiter, hcount⟩ := ih (T x) t
      constructor
      · show iter n (T (x + 2 ^ (n + 1) * t)) = _
        rw [hT, hiter]
        show iter n (T x) + 3 ^ (oddCount n (T x)) * t =
          iter n (T x) + 3 ^ (x % 2 + oddCount n (T x)) * t
        rw [hx0]
        simp
      · show (x + 2 ^ (n + 1) * t) % 2 + oddCount n (T (x + 2 ^ (n + 1) * t)) =
          x % 2 + oddCount n (T x)
        rw [hpar, hT, hcount]

/-- `good` depends only on the residue mod 512. -/
theorem good_mod512 (n : Nat) : good n ↔ good (n % 512) := by
  have hn : n = n % 512 + 2 ^ 9 * (n / 512) := by omega
  have h : oddCount 9 n = oddCount 9 (n % 512) := by
    conv_lhs => rw [hn]
    exact (iter_add_pow 9 (n % 512) (n / 512)).2
  unfold good
  rw [h]

/-- Odd count splits over consecutive blocks. -/
theorem oddCount_add : ∀ (m n x : Nat),
    oddCount (m + n) x = oddCount m x + oddCount n (iter m x) := by
  intro m
  induction m with
  | zero => intro n x; simp [oddCount, iter]
  | succ m ih =>
    intro n x
    rw [show m + 1 + n = (m + n) + 1 from by omega]
    show (x % 2) + oddCount (m + n) (T x) =
      ((x % 2) + oddCount m (T x)) + oddCount n (iter m (T x))
    rw [ih n (T x)]
    omega

theorem iter_add : ∀ (m n x : Nat), iter (m + n) x = iter n (iter m x) := by
  intro m
  induction m with
  | zero => intro n x; simp [iter]
  | succ m ih =>
    intro n x
    rw [show m + 1 + n = (m + n) + 1 from by omega]
    show iter (m + n) (T x) = iter n (iter m (T x))
    exact ih n (T x)

/-- Both arms good on the first `r` aligned 9-blocks. -/
def ArmsGood (x y i j r z : Nat) : Prop :=
  (∀ b < r, good (iter (9 * b) (x + 3 ^ i * z))) ∧
  (∀ b < r, good (iter (9 * b) (y + 3 ^ j * z)))

/-- `good` is invariant under adding a multiple of 512. -/
theorem good_add_512 (v u : Nat) : good (v + 512 * u) ↔ good v := by
  have h512 : (512 : Nat) = 2 ^ 9 := by norm_num
  rw [h512]
  have h := (iter_add_pow 9 v u).2
  unfold good
  constructor <;> intro hh <;> omega

/-- Earlier blocks are unchanged by adding a lift digit `a * 512^r`. -/
theorem armsGood_lift_early {x y i j r s a : Nat}
    (h : ArmsGood x y i j r s) :
    ∀ b < r, good (iter (9 * b) (x + 3 ^ i * (s + a * 512 ^ r))) ∧
             good (iter (9 * b) (y + 3 ^ j * (s + a * 512 ^ r))) := by
  intro b hb
  have key : ∀ (w k : Nat), good (iter (9 * b) (w + 3 ^ k * s)) ->
      good (iter (9 * b) (w + 3 ^ k * (s + a * 512 ^ r))) := by
    intro w k hw
    have h512 : (512 : Nat) ^ r = 2 ^ (9 * r) := by
      have hb : (512 : Nat) = 2 ^ 9 := by norm_num
      rw [hb, ← pow_mul]
    have hsplit : 9 * r = 9 * b + 9 * (r - b) := by omega
    have hshift : w + 3 ^ k * (s + a * 512 ^ r) =
        (w + 3 ^ k * s) + 2 ^ (9 * b) * (2 ^ (9 * (r - b)) * (3 ^ k * a)) := by
      rw [h512, hsplit, pow_add]; ring
    rw [hshift, (iter_add_pow (9 * b) (w + 3 ^ k * s) (2 ^ (9 * (r - b)) * (3 ^ k * a))).1]
    have hrb : 9 * (r - b) = 9 + 9 * (r - b - 1) := by omega
    have hmul : 3 ^ (oddCount (9 * b) (w + 3 ^ k * s)) * (2 ^ (9 * (r - b)) * (3 ^ k * a)) =
        512 * (3 ^ (oddCount (9 * b) (w + 3 ^ k * s)) * (2 ^ (9 * (r - b - 1)) * (3 ^ k * a))) := by
      rw [hrb, pow_add]; ring
    rw [hmul]
    exact (good_add_512 _ _).mpr hw
  exact ⟨key x i (h.1 b hb), key y j (h.2 b hb)⟩

/-- Last block after adding a lift digit, in shifted form. -/
theorem iter_lift_last (w k r s a : Nat) :
    iter (9 * r) (w + 3 ^ k * (s + a * 512 ^ r)) =
      iter (9 * r) (w + 3 ^ k * s) +
        3 ^ (oddCount (9 * r) (w + 3 ^ k * s)) * 3 ^ k * a := by
  have h512 : (512 : Nat) ^ r = 2 ^ (9 * r) := by
    have hb : (512 : Nat) = 2 ^ 9 := by norm_num
    rw [hb, ← pow_mul]
  have hshift : w + 3 ^ k * (s + a * 512 ^ r) =
      (w + 3 ^ k * s) + 2 ^ (9 * r) * (3 ^ k * a) := by
    rw [h512]; ring
  rw [hshift, (iter_add_pow (9 * r) (w + 3 ^ k * s) (3 ^ k * a)).1]
  ring

/-- Length of a flatMap with each fibre of length at least 11. -/
theorem length_flatMap_ge {L : List Nat} {f : Nat -> List Nat}
    (h : ∀ z ∈ L, 11 ≤ (f z).length) :
    11 * L.length ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have hz := h z (by simp)
    have ih' := ih (fun w hw => h w (by simp [hw]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- Nodup of a flatMap with nodup fibres and pairwise disjoint fibres. -/
theorem nodup_flatMap_of_disjoint {L : List Nat} {f : Nat -> List Nat}
    (hL : L.Nodup) (hf : ∀ z ∈ L, (f z).Nodup)
    (hdisj : ∀ z ∈ L, ∀ w ∈ L, z ≠ w -> ∀ t, t ∈ f z -> t ∉ f w) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons z L ih =>
    have hzL : z ∉ L := by
      have := hL
      simp only [List.nodup_cons] at this
      exact this.1
    have hL' : L.Nodup := by
      have := hL
      simp only [List.nodup_cons] at this
      exact this.2
    have ih' := ih hL' (fun w hw => hf w (by simp [hw]))
      (fun w hw w' hw' hne => hdisj w (by simp [hw]) w' (by simp [hw']) hne)
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf z (by simp), ih', ?_⟩
    intro t ht w hw heq
    subst heq
    rw [List.mem_flatMap] at hw
    obtain ⟨w', hw', htw'⟩ := hw
    exact hdisj z (by simp) w' (by simp [hw']) (fun h => hzL (h ▸ hw')) t ht htw'


/-- Nodup of a map injective on the list. -/
theorem nodup_map_injOn {l : List Nat} {f : Nat -> Nat}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ a' ∈ l, f a = f a' -> a = a') :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun b hb b' hb' h => hinj b (by simp [hb]) b' (by simp [hb']) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨a', ha', heq⟩ := hmem
    have : a = a' := hinj a (by simp) a' (by simp [ha']) heq.symm
    exact hl.1 (this ▸ ha')

/-- Block extension step: 11 lift digits per seed multiply the count
of good integers by 11 and extend goodness by one aligned 9-block.
The lift-digit existence is the explicit hypothesis `hA`. -/
theorem extension_step {x y i j r : Nat} {L : List Nat} {A : Nat -> List Nat}
    (hLnodup : L.Nodup) (hLlen : 11 ^ r ≤ L.length)
    (hL : ∀ s ∈ L, s < 512 ^ r ∧ ArmsGood x y i j r s)
    (hA : ∀ s ∈ L, (A s).Nodup ∧ 11 ≤ (A s).length ∧
      ∀ a ∈ A s, 512 ≤ a ∧ a < 1024 ∧
        good (iter (9 * r) (x + 3 ^ i * s) +
          3 ^ (oddCount (9 * r) (x + 3 ^ i * s)) * 3 ^ i * a) ∧
        good (iter (9 * r) (y + 3 ^ j * s) +
          3 ^ (oddCount (9 * r) (y + 3 ^ j * s)) * 3 ^ j * a)) :
    ∃ L' : List Nat, L'.Nodup ∧ 11 ^ (r + 1) ≤ L'.length ∧
      ∀ z ∈ L', 512 ^ (r + 1) ≤ z ∧ z < 2 * 512 ^ (r + 1) ∧
        ArmsGood x y i j (r + 1) z := by
  refine ⟨L.flatMap (fun s => (A s).map (fun a => s + a * 512 ^ r)), ?_, ?_, ?_⟩
  · -- nodup: representation `s + a * 512^r` with `s < 512^r` is unique
    have hP : 0 < 512 ^ r := by positivity
    apply nodup_flatMap_of_disjoint hLnodup
    · intro s hs
      apply nodup_map_injOn (hA s hs).1
      intro a _ a' _ heq
      have hdiv : ∀ b : Nat, (s + b * 512 ^ r) / 512 ^ r = b := by
        intro b
        rw [Nat.mul_comm b (512 ^ r), Nat.add_mul_div_left _ _ hP,
          Nat.div_eq_of_lt (hL s hs).1]
        simp
      rw [← hdiv a, ← hdiv a', heq]
    · intro s hs s' hs' hne t ht ht'
      rw [List.mem_map] at ht ht'
      obtain ⟨a, -, rfl⟩ := ht
      obtain ⟨a', -, heq⟩ := ht'
      have hmod : (s + a * 512 ^ r) % 512 ^ r = s := by
        rw [Nat.mul_comm a (512 ^ r), Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (hL s hs).1
      have hmod' : (s' + a' * 512 ^ r) % 512 ^ r = s' := by
        rw [Nat.mul_comm a' (512 ^ r), Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (hL s' hs').1
      exact hne (by rw [← hmod, ← hmod', heq])
  · have hlen := length_flatMap_ge (L := L)
      (f := fun s => (A s).map (fun a => s + a * 512 ^ r))
      (fun s hs => by
        rw [List.length_map]
        exact (hA s hs).2.1)
    have : 11 ^ (r + 1) = 11 * 11 ^ r := by rw [pow_succ]; ring
    rw [this]
    exact le_trans (Nat.mul_le_mul_left 11 hLlen) hlen
  · intro z hz
    rw [List.mem_flatMap] at hz
    obtain ⟨s, hs, hz⟩ := hz
    rw [List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨hslt, hsgood⟩ := hL s hs
    obtain ⟨ha512, ha1024, hlastx, hlasty⟩ := (hA s hs).2.2 a ha
    have hP : 0 < 512 ^ r := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : 512 ^ (r + 1) = 512 * 512 ^ r := by rw [pow_succ]; ring
      rw [h1]
      have h2 : 512 * 512 ^ r ≤ a * 512 ^ r :=
        Nat.mul_le_mul_right _ ha512
      omega
    · have h1 : 2 * 512 ^ (r + 1) = 1024 * 512 ^ r := by rw [pow_succ]; ring
      rw [h1]
      have h3 : a * 512 ^ r ≤ 1023 * 512 ^ r :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : (1023 : Nat) * 512 ^ r + 512 ^ r = 1024 * 512 ^ r := by ring
      omega
    · intro b hb
      rcases Nat.lt_or_ge b r with hbr | hbr
      · exact (armsGood_lift_early hsgood b hbr).1
      · have hbr' : b = r := by omega
        subst hbr'
        rw [iter_lift_last]
        exact hlastx
    · intro b hb
      rcases Nat.lt_or_ge b r with hbr | hbr
      · exact (armsGood_lift_early hsgood b hbr).2
      · have hbr' : b = r := by omega
        subst hbr'
        rw [iter_lift_last]
        exact hlasty

end NineBitExtension
