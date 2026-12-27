import Mathlib
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.ShortcutBasics

/-! # A residue tree for descent, checked by the kernel in one pass

`tree` walks the binary tree of residue classes `r mod 2^k`. A node carries the affine form
`T^k (r + 2^k t) = c + p t` of the `k`-th shortcut iterate on its class (`p` a power of `3`).

* If `p ≤ 2^k` and `c < r` the whole class descends at step `k`, and the node is closed.
* Otherwise the class splits into `r` and `r + 2^k` modulo `2^(k+1)`; the affine forms of the
  two children come from one more step (`child_even`, `child_odd`).
* At depth `N` only the start `x = r` itself is left below `2^N`; its orbit is continued from
  `c = T^N r` by `fall`, eight steps at a time (`jump`, a table lookup: `jump_eq`).

So no start is iterated from scratch: the first `N` steps of all starts below `2^N` are shared
along the tree. A gate at depth `K` restricts a run to the classes `lo ≤ x mod 2^K < hi`, so that
a large range can be cut into kernel checks of bounded size.

The definitions are written with recursors and `Nat.add`, `Nat.mul`, … applied directly: the
kernel then spends its steps on arithmetic, not on unfolding notation.

* `descent_of_tree`: if `tree F g lo hi N 1 0 0 1 = true` with `N = K + g + 1`, every
  `2 ≤ x < 2^N` with `lo ≤ x mod 2^K < hi` falls below itself. -/

namespace CollatzConjecture.DescentTree

open CollatzConjecture

/-- `a || b`, one recursor step. -/
noncomputable def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a

/-- `a && b`, one recursor step. -/
noncomputable def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl

theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl

/-- Entry `b < 256`, in `26` bits: `8192 * 3^(odd steps) + T^8 b` for the first eight steps of `b`. -/
def tab : ℕ :=
  362480158347131104380116909694647773587681681630796605016641062943315670704048699549764404124507987198719341141104881966267053496345468365439433331029820148763399971357420595504684286644959294430231174503575906928735540828019610715594357320928853971346107846996257957804959307330034564479929268699186347714685883842971953132266648899238467204914836936109618183414383277144495862788421433084710291473977889863618756494070741892035182350375448116641399768892721295505881835736358872633500667970821911668187121408380526960563744136035815808952910238526493387883627575520753071382958793813531339265208577706816523772687813212078065440552176949878293764478049609319255223425454349947370239560434239051125654212130130709627706865146967141513174756466405677567200006428855679247276448283145972148074486638198645949500953583163024652853856953255119845491710585215638928752713326632177777522685997845314546056268605120395087793968336143235228181360846397704293430586844879753552110450059434933411478405299198796731172249569600770858865873789694807472405069051730609369289602823916781944954042575679208069373578539788152825760203436018270023767493984042755856801467116848128498695809794317827201899447036455505450954598491956675529856401373081240057973929410634394350866827333009554973836888057102150548533985663933565418096837683274252276995477223347461673038423757540170383891413978583690574042765086964058314557220861510539475081921833659054896087678679935504464767575155941170079126655104048778288836909330680269626792946350891823136664249764879108959449451608110750231345131461776043179973802423018068669036092516601685317795426211976139665438880883409883026273522457024502341223777642520886103517629153986395558539802564829795619132805163929014510572998976920010140251302314370900888971261935511984452699219080371841568575388372608190805688361248758147431086967840722633753733961506127601334949805897734571057992590235299439968357146104999747494543751742940669315027870554151326046662279949306453249553866752

/-- The table entry of `b`. -/
def entry (b : ℕ) : ℕ := Nat.mod (Nat.shiftRight tab (Nat.mul 26 b)) 67108864

theorem entry_spec : ∀ b < 256, entry b % 8192 = shortcutStep^[8] b ∧
    shortcutStep^[8] b + entry b / 8192 = shortcutStep^[8] (b + 256) := by
  decide +kernel

/-- Eight shortcut steps at once. -/
def jump (n : ℕ) : ℕ :=
  (fun e => Nat.add (Nat.mul (Nat.div e 8192) (Nat.div n 256)) (Nat.mod e 8192))
    (Nat.mod (Nat.shiftRight tab (Nat.mul 26 (Nat.mod n 256))) 67108864)

theorem jump_def (n : ℕ) :
    jump n = entry (n % 256) / 8192 * (n / 256) + entry (n % 256) % 8192 := rfl

theorem jump_eq (n : ℕ) : jump n = shortcutStep^[8] n := by
  obtain ⟨h1, h2⟩ := entry_spec (n % 256) (Nat.mod_lt _ (by norm_num))
  have e8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  have h3 := shortcutIterate_add_pow 8 (n % 256) 1
  have h4 := shortcutIterate_add_pow 8 (n % 256) (n / 256)
  rw [e8] at h3 h4
  rw [Nat.mod_add_div] at h4
  simp only [mul_one] at h3
  have hS : shortcutSlope 8 (n % 256) = entry (n % 256) / 8192 := by omega
  rw [jump_def, h4, hS, ← h1]
  exact Nat.add_comm _ _

/-- `fall x f n`: the orbit of `n` is seen below `x` at one of its first `f` multiples of
eight steps. -/
noncomputable def fall (x f : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih n => bor (Nat.ble (Nat.succ n) x) (ih (jump n))) f

theorem fall_zero (x n : ℕ) : fall x 0 n = false := rfl

theorem fall_succ (x f n : ℕ) :
    fall x (f + 1) n = bor (Nat.ble (n + 1) x) (fall x f (jump n)) := rfl

theorem fall_spec (x : ℕ) : ∀ f n, fall x f n = true → ∃ j, shortcutStep^[j] n < x
  | 0, n, h => by
    rw [fall_zero] at h
    exact absurd h Bool.false_ne_true
  | f + 1, n, h => by
    rw [fall_succ, bor_eq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.le_of_ble_eq_true h⟩
    · obtain ⟨j, hj⟩ := fall_spec x f _ h
      rw [jump_eq] at hj
      exact ⟨j + 8, by rw [Function.iterate_add_apply]; exact hj⟩

/-- One child of a node: the next step is a halving or a `(3v+1)/2` by the parity of `v`. -/
noncomputable def kid (ih : ℕ → ℕ → ℕ → ℕ → Bool) (Q r v p : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (ih Q r (Nat.div (Nat.succ (Nat.mul 3 v)) 2) (Nat.mul 3 p))
    (ih Q r (Nat.div v 2) p) (Nat.beq (Nat.mod v 2) 0)

theorem kid_cases {ih : ℕ → ℕ → ℕ → ℕ → Bool} {Q r v p : ℕ} (h : kid ih Q r v p = true) :
    (v % 2 = 0 ∧ ih Q r (v / 2) p = true) ∨
      (v % 2 = 1 ∧ ih Q r ((3 * v + 1) / 2) (3 * p) = true) := by
  unfold kid at h
  cases hb : Nat.beq (Nat.mod v 2) 0
  · rw [hb] at h
    have hne : ¬(v % 2 = 0) := Nat.ne_of_beq_eq_false hb
    exact Or.inr ⟨by omega, h⟩
  · rw [hb] at h
    exact Or.inl ⟨Nat.eq_of_beq_eq_true hb, h⟩

/-- `tree F g lo hi d P r c p`: the class `r mod P` (`P = 2^k`, `T^k (r + P t) = c + p t`),
cut to the `2^d` starts `r + P t` with `t < 2^d`, descends. The node with `d = g + 1` is
skipped unless `lo ≤ r < hi`. `F` is the fuel of `fall` at the leaves. -/
noncomputable def tree (F g lo hi d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ r c _ => bor (Nat.ble r 1) (fall r F c))
    (fun d ih P r c p =>
      bor (band (Nat.beq d g) (bor (Nat.ble (Nat.succ r) lo) (Nat.ble hi r)))
        (bor (band (Nat.ble p P) (Nat.ble (Nat.succ c) r))
          (band (kid ih (Nat.mul 2 P) r c p)
            (kid ih (Nat.mul 2 P) (Nat.add r P) (Nat.add c p) p))))
    d

theorem tree_zero (F g lo hi P r c p : ℕ) :
    tree F g lo hi 0 P r c p = bor (Nat.ble r 1) (fall r F c) := rfl

theorem tree_succ (F g lo hi d P r c p : ℕ) :
    tree F g lo hi (d + 1) P r c p =
      bor (band (Nat.beq d g) (bor (Nat.ble (r + 1) lo) (Nat.ble hi r)))
        (bor (band (Nat.ble p P) (Nat.ble (c + 1) r))
          (band (kid (tree F g lo hi d) (2 * P) r c p)
            (kid (tree F g lo hi d) (2 * P) (r + P) (c + p) p))) := rfl

/-- One more step on the half `t = 2 s` of a class, a halving. -/
theorem child_even {k P r c p : ℕ} (hinv : ∀ t, shortcutStep^[k] (r + P * t) = c + p * t)
    (hc : c % 2 = 0) (s : ℕ) : shortcutStep^[k + 1] (r + 2 * P * s) = c / 2 + p * s := by
  rw [Function.iterate_succ_apply', show r + 2 * P * s = r + P * (2 * s) by ring, hinv]
  obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
  rw [show 2 * m + p * (2 * s) = 2 * (m + p * s) by ring, shortcutStep_two_mul,
    Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]

/-- One more step on the half `t = 2 s` of a class, a `(3v+1)/2`. -/
theorem child_odd {k P r c p : ℕ} (hinv : ∀ t, shortcutStep^[k] (r + P * t) = c + p * t)
    (hc : c % 2 = 1) (s : ℕ) :
    shortcutStep^[k + 1] (r + 2 * P * s) = (3 * c + 1) / 2 + 3 * p * s := by
  rw [Function.iterate_succ_apply', show r + 2 * P * s = r + P * (2 * s) by ring, hinv]
  obtain ⟨m, rfl⟩ : ∃ m, c = 2 * m + 1 := ⟨c / 2, by omega⟩
  have e : (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 := by omega
  rw [show 2 * m + 1 + p * (2 * s) = 2 * (m + p * s) + 1 by ring,
    shortcutStep_two_mul_add_one, e]
  ring

theorem tree_spec (F g lo hi K : ℕ) : ∀ (d k P r c p : ℕ), P = 2 ^ k → r < P →
    k + d = K + g + 1 → (∀ t, shortcutStep^[k] (r + P * t) = c + p * t) →
    tree F g lo hi d P r c p = true → ∀ t, t < 2 ^ d → 2 ≤ r + P * t →
    lo ≤ (r + P * t) % 2 ^ K → (r + P * t) % 2 ^ K < hi →
    ∃ j, shortcutStep^[j] (r + P * t) < r + P * t
  | 0, k, P, r, c, p, _, _, _, hinv, h, t, ht, h2, _, _ => by
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    rw [tree_zero, bor_eq, Bool.or_eq_true] at h
    have hc := hinv 0
    simp only [mul_zero, add_zero] at hc h2 ⊢
    rcases h with h | h
    · have := Nat.le_of_ble_eq_true h
      omega
    · obtain ⟨j, hj⟩ := fall_spec r F c h
      refine ⟨j + k, ?_⟩
      rw [Function.iterate_add_apply, hc]
      exact hj
  | d + 1, k, P, r, c, p, hP, hr, hkd, hinv, h, t, ht, h2, hlo, hhi => by
    rw [tree_succ] at h
    simp only [bor_eq, band_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hg, hout⟩ | ⟨h1, h3⟩ | ⟨hL, hR⟩
    · have hdg : d = g := Nat.eq_of_beq_eq_true hg
      have hkK : k = K := by omega
      have hP' : P = 2 ^ K := by rw [hP, hkK]
      have hmod : (r + P * t) % 2 ^ K = r := by
        rw [← hP', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [hmod] at hlo hhi
      rcases hout with ho | ho
      · have := Nat.le_of_ble_eq_true ho
        omega
      · have := Nat.le_of_ble_eq_true ho
        omega
    · have a := Nat.le_of_ble_eq_true h1
      have b : c < r := Nat.le_of_ble_eq_true h3
      refine ⟨k, ?_⟩
      rw [hinv t]
      exact Nat.add_lt_add_of_lt_of_le b (Nat.mul_le_mul_right t a)
    · have hP2 : 2 * P = 2 ^ (k + 1) := by rw [hP]; ring
      obtain ⟨t', rfl | rfl⟩ : ∃ t', t = 2 * t' ∨ t = 2 * t' + 1 := ⟨t / 2, by omega⟩
      · have ht' : t' < 2 ^ d := by
          rw [pow_succ] at ht
          omega
        have e : r + P * (2 * t') = r + 2 * P * t' := by ring
        rw [e] at h2 hlo hhi ⊢
        rcases kid_cases hL with ⟨hv, hk⟩ | ⟨hv, hk⟩
        · exact tree_spec F g lo hi K d (k + 1) (2 * P) r _ _ hP2 (by omega) (by omega)
            (child_even hinv hv) hk t' ht' h2 hlo hhi
        · exact tree_spec F g lo hi K d (k + 1) (2 * P) r _ _ hP2 (by omega) (by omega)
            (child_odd hinv hv) hk t' ht' h2 hlo hhi
      · have ht' : t' < 2 ^ d := by
          rw [pow_succ] at ht
          omega
        have e : r + P * (2 * t' + 1) = r + P + 2 * P * t' := by ring
        rw [e] at h2 hlo hhi ⊢
        have hinv1 : ∀ s, shortcutStep^[k] (r + P + P * s) = c + p + p * s := fun s => by
          have h0 := hinv (s + 1)
          rw [show r + P * (s + 1) = r + P + P * s by ring] at h0
          rw [h0]
          ring
        rcases kid_cases hR with ⟨hv, hk⟩ | ⟨hv, hk⟩
        · exact tree_spec F g lo hi K d (k + 1) (2 * P) (r + P) _ _ hP2 (by omega) (by omega)
            (child_even hinv1 hv) hk t' ht' h2 hlo hhi
        · exact tree_spec F g lo hi K d (k + 1) (2 * P) (r + P) _ _ hP2 (by omega) (by omega)
            (child_odd hinv1 hv) hk t' ht' h2 hlo hhi

/-- **Descent from one tree run.** -/
theorem descent_of_tree {F g lo hi K N : ℕ} (hN : N = K + g + 1)
    (h : tree F g lo hi N 1 0 0 1 = true) {x : ℕ} (h2 : 2 ≤ x) (hx : x < 2 ^ N)
    (hlo : lo ≤ x % 2 ^ K) (hhi : x % 2 ^ K < hi) : ∃ j, shortcutStep^[j] x < x := by
  have key := tree_spec F g lo hi K N 0 1 0 0 1 (by norm_num) (by norm_num) (by omega)
    (fun t => by simp) h x hx (by omega) (by simpa using hlo) (by simpa using hhi)
  simpa using key

end CollatzConjecture.DescentTree
