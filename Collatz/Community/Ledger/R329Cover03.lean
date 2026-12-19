/- R329 forest cover group 3 (z % 32 = 3):
   276 leaves in 6 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group03Part1
import Collatz.Community.Ledger.R329Group03Part2
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup03 : List (Nat × Nat × List Int) :=
  leavesGlobal03_01 ++
  leavesGlobal03_02 ++
  leavesGlobal03_03 ++
  leavesGlobal03_04 ++
  leavesGlobal03_05 ++
  leavesGlobal03_06

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie03 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 3 16384) (.leaf 8195 16384)) (.node (.leaf 4099 16384) (.node (.leaf 12291 32768) (.leaf 28675 32768)))) (.node (.leaf 2051 8192) (.leaf 6147 8192))) (.node (.leaf 1027 4096) (.leaf 3075 4096))) (.node (.node (.leaf 515 4096) (.node (.node (.leaf 2563 16384) (.node (.leaf 10755 32768) (.leaf 27139 32768))) (.leaf 6659 8192))) (.leaf 1539 2048))) (.node (.node (.node (.leaf 259 4096) (.node (.leaf 2307 8192) (.node (.leaf 6403 16384) (.leaf 14595 16384)))) (.leaf 1283 2048)) (.node (.node (.node (.leaf 771 8192) (.node (.node (.node (.leaf 4867 65536) (.leaf 37635 65536)) (.leaf 21251 32768)) (.leaf 13059 16384))) (.leaf 2819 4096)) (.node (.node (.node (.node (.leaf 1795 32768) (.leaf 18179 32768)) (.node (.leaf 9987 32768) (.leaf 26371 32768))) (.leaf 5891 8192)) (.leaf 3843 4096))))) (.node (.node (.node (.leaf 131 2048) (.leaf 1155 2048)) (.node (.leaf 643 2048) (.leaf 1667 2048))) (.node (.node (.node (.leaf 387 4096) (.node (.leaf 2435 8192) (.leaf 6531 8192))) (.node (.leaf 1411 4096) (.leaf 3459 4096))) (.node (.node (.node (.node (.leaf 899 16384) (.leaf 9091 16384)) (.node (.leaf 4995 16384) (.leaf 13187 16384))) (.node (.node (.node (.leaf 2947 32768) (.leaf 19331 32768)) (.leaf 11139 16384)) (.node (.leaf 7043 16384) (.leaf 15235 16384)))) (.leaf 1923 2048))))) (.node (.node (.node (.node (.leaf 67 2048) (.node (.node (.leaf 1091 8192) (.node (.leaf 5187 16384) (.node (.leaf 13379 32768) (.leaf 29763 32768)))) (.node (.leaf 3139 8192) (.leaf 7235 8192)))) (.node (.node (.leaf 579 4096) (.leaf 2627 4096)) (.node (.leaf 1603 4096) (.node (.leaf 3651 8192) (.node (.leaf 7747 16384) (.leaf 15939 16384)))))) (.node (.leaf 323 1024) (.leaf 835 1024))) (.node (.node (.leaf 195 1024) (.node (.node (.node (.node (.leaf 707 16384) (.node (.leaf 8899 32768) (.leaf 25283 32768))) (.leaf 4803 8192)) (.node (.leaf 2755 8192) (.leaf 6851 8192))) (.node (.node (.leaf 1731 8192) (.node (.leaf 5827 16384) (.node (.leaf 14019 32768) (.leaf 30403 32768)))) (.node (.node (.leaf 3779 16384) (.node (.leaf 11971 32768) (.leaf 28355 32768))) (.node (.leaf 7875 16384) (.leaf 16067 16384)))))) (.node (.node (.node (.leaf 451 4096) (.leaf 2499 4096)) (.node (.node (.leaf 1475 8192) (.node (.node (.leaf 5571 32768) (.leaf 21955 32768)) (.node (.node (.leaf 13763 65536) (.leaf 46531 65536)) (.leaf 30147 32768)))) (.node (.node (.leaf 3523 16384) (.node (.node (.leaf 11715 65536) (.leaf 44483 65536)) (.node (.leaf 28099 65536) (.leaf 60867 65536)))) (.leaf 7619 8192)))) (.node (.node (.node (.leaf 963 8192) (.leaf 5059 8192)) (.node (.node (.node (.leaf 3011 32768) (.leaf 19395 32768)) (.node (.leaf 11203 32768) (.leaf 27587 32768))) (.leaf 7107 8192))) (.node (.node (.node (.node (.leaf 1987 32768) (.leaf 18371 32768)) (.leaf 10179 16384)) (.node (.leaf 6083 16384) (.leaf 14275 16384))) (.node (.node (.leaf 4035 16384) (.node (.leaf 12227 32768) (.node (.node (.leaf 28611 131072) (.leaf 94147 131072)) (.leaf 61379 65536)))) (.node (.node (.leaf 8131 32768) (.node (.leaf 24515 65536) (.node (.leaf 57283 131072) (.leaf 122819 131072)))) (.node (.leaf 16323 32768) (.leaf 32707 32768)))))))))) (.node (.node (.node (.node (.node (.node (.leaf 35 4096) (.node (.leaf 2083 8192) (.leaf 6179 8192))) (.node (.node (.leaf 1059 8192) (.leaf 5155 8192)) (.leaf 3107 4096))) (.node (.leaf 547 2048) (.node (.leaf 1571 4096) (.node (.node (.leaf 3619 16384) (.leaf 11811 16384)) (.leaf 7715 8192))))) (.node (.node (.node (.leaf 291 4096) (.node (.leaf 2339 8192) (.node (.leaf 6435 16384) (.leaf 14627 16384)))) (.node (.node (.leaf 1315 8192) (.leaf 5411 8192)) (.node (.node (.leaf 3363 16384) (.leaf 11555 16384)) (.node (.node (.leaf 7459 32768) (.node (.node (.leaf 23843 131072) (.leaf 89379 131072)) (.leaf 56611 65536))) (.leaf 15651 16384))))) (.node (.leaf 803 2048) (.node (.node (.leaf 1827 8192) (.node (.leaf 5923 16384) (.leaf 14115 16384))) (.node (.leaf 3875 8192) (.leaf 7971 8192)))))) (.node (.node (.node (.node (.node (.leaf 163 8192) (.leaf 4259 8192)) (.node (.leaf 2211 8192) (.node (.node (.node (.node (.leaf 6307 131072) (.leaf 71843 131072)) (.leaf 39075 65536)) (.leaf 22691 32768)) (.leaf 14499 16384)))) (.node (.node (.leaf 1187 8192) (.node (.node (.leaf 5283 32768) (.leaf 21667 32768)) (.leaf 13475 16384))) (.leaf 3235 4096))) (.node (.leaf 675 2048) (.node (.node (.node (.leaf 1699 16384) (.node (.leaf 9891 32768) (.node (.leaf 26275 65536) (.leaf 59043 65536)))) (.node (.node (.leaf 5795 32768) (.leaf 22179 32768)) (.node (.leaf 13987 32768) (.node (.leaf 30371 65536) (.leaf 63139 65536))))) (.leaf 3747 4096)))) (.node (.node (.node (.node (.leaf 419 8192) (.leaf 4515 8192)) (.leaf 2467 4096)) (.node (.leaf 1443 4096) (.node (.node (.leaf 3491 16384) (.leaf 11683 16384)) (.leaf 7587 8192)))) (.node (.node (.node (.node (.leaf 931 16384) (.node (.leaf 9123 32768) (.leaf 25507 32768))) (.node (.leaf 5027 16384) (.node (.leaf 13219 32768) (.leaf 29603 32768)))) (.node (.leaf 2979 8192) (.node (.leaf 7075 16384) (.leaf 15267 16384)))) (.node (.node (.leaf 1955 8192) (.node (.leaf 6051 16384) (.leaf 14243 16384))) (.node (.leaf 4003 8192) (.node (.leaf 8099 16384) (.node (.leaf 16291 32768) (.leaf 32675 32768))))))))) (.node (.node (.node (.node (.leaf 99 2048) (.node (.leaf 1123 4096) (.leaf 3171 4096))) (.node (.node (.leaf 611 4096) (.node (.node (.leaf 2659 16384) (.leaf 10851 16384)) (.leaf 6755 8192))) (.node (.leaf 1635 4096) (.node (.node (.leaf 3683 16384) (.node (.node (.leaf 11875 65536) (.leaf 44643 65536)) (.leaf 28259 32768))) (.node (.leaf 7779 16384) (.node (.node (.leaf 15971 65536) (.leaf 48739 65536)) (.node (.leaf 32355 65536) (.node (.leaf 65123 131072) (.leaf 130659 131072))))))))) (.node (.node (.node (.leaf 355 4096) (.node (.node (.node (.node (.node (.leaf 2403 131072) (.node (.leaf 67939 262144) (.leaf 199011 262144))) (.leaf 35171 65536)) (.leaf 18787 32768)) (.leaf 10595 16384)) (.node (.node (.leaf 6499 32768) (.leaf 22883 32768)) (.node (.leaf 14691 32768) (.leaf 31075 32768))))) (.node (.node (.leaf 1379 8192) (.leaf 5475 8192)) (.leaf 3427 4096))) (.node (.node (.node (.node (.leaf 867 16384) (.node (.leaf 9059 32768) (.leaf 25443 32768))) (.leaf 4963 8192)) (.leaf 2915 4096)) (.node (.node (.node (.leaf 1891 16384) (.leaf 10083 16384)) (.node (.node (.leaf 5987 32768) (.node (.leaf 22371 65536) (.leaf 55139 65536))) (.node (.leaf 14179 32768) (.leaf 30563 32768)))) (.node (.node (.leaf 3939 16384) (.leaf 12131 16384)) (.leaf 8035 8192)))))) (.node (.node (.node (.node (.node (.node (.leaf 227 16384) (.leaf 8419 16384)) (.node (.node (.leaf 4323 32768) (.leaf 20707 32768)) (.leaf 12515 16384))) (.node (.leaf 2275 8192) (.node (.leaf 6371 16384) (.node (.leaf 14563 32768) (.node (.node (.leaf 30947 131072) (.leaf 96483 131072)) (.leaf 63715 65536)))))) (.node (.node (.node (.leaf 1251 16384) (.leaf 9443 16384)) (.leaf 5347 8192)) (.node (.leaf 3299 8192) (.leaf 7395 8192)))) (.node (.node (.leaf 739 4096) (.leaf 2787 4096)) (.leaf 1763 2048))) (.node (.node (.node (.leaf 483 4096) (.leaf 2531 4096)) (.node (.node (.leaf 1507 8192) (.leaf 5603 8192)) (.node (.node (.leaf 3555 16384) (.leaf 11747 16384)) (.node (.leaf 7651 16384) (.leaf 15843 16384))))) (.node (.node (.leaf 995 4096) (.node (.leaf 3043 8192) (.node (.node (.leaf 7139 32768) (.leaf 23523 32768)) (.leaf 15331 16384)))) (.leaf 2019 2048)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check03 : coverTrie03.check 3 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie03_cylinders :
    coverTrie03.cylinders =
      leavesGroup03.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup03_shape :
    (leavesGroup03.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup03, leavesGlobal03_01, leavesGlobal03_02, leavesGlobal03_03, leavesGlobal03_04, leavesGlobal03_05, leavesGlobal03_06, List.all_append,
    leavesGlobal_shape_of leavesChunk03_01_shape.2 table03_01_shape,
    leavesGlobal_shape_of leavesChunk03_02_shape.2 table03_02_shape,
    leavesGlobal_shape_of leavesChunk03_03_shape.2 table03_03_shape,
    leavesGlobal_shape_of leavesChunk03_04_shape.2 table03_04_shape,
    leavesGlobal_shape_of leavesChunk03_05_shape.2 table03_05_shape,
    leavesGlobal_shape_of leavesChunk03_06_shape.2 table03_06_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global03 :
    (leavesGroup03.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup03, List.all_append,
    leavesGlobal03_01_all endsAt endsAt_natAbs table03_01_endsAt,
    leavesGlobal03_02_all endsAt endsAt_natAbs table03_02_endsAt,
    leavesGlobal03_03_all endsAt endsAt_natAbs table03_03_endsAt,
    leavesGlobal03_04_all endsAt endsAt_natAbs table03_04_endsAt,
    leavesGlobal03_05_all endsAt endsAt_natAbs table03_05_endsAt,
    leavesGlobal03_06_all endsAt endsAt_natAbs table03_06_endsAt, Bool.and_self]

theorem path_all_group03 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 3) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie03) (r := 3)
      (d := 5) (z := z) trie_check03 hz
  rw [coverTrie03_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup03_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global03
    (r, d, path) hleaf
  have hadm' : ∀ j ∈ path, ∃ f, endsAt j =
      (runFull 128 f, runFull 128 (up f)) ∧ HelperAdm V W f := by
    intro j hj
    have hjshape := List.all_eq_true.mp hshape.2 j hj
    simp only [decide_eq_true_eq] at hjshape
    exact ⟨helperAt j, rfl,
      helperOK_of_mem (helperAt_mem hjshape),
      helperAt_endsOdd hjshape,
      hadm (helperAt j) (helperAt_mem hjshape)⟩
  have hmod : z % 2 ^ d = r := by
    have h1 : rp.1 = r := congrArg Prod.fst hleaf_eq.symm
    have h2 : rp.2 = 2 ^ d := congrArg Prod.snd hleaf_eq.symm
    rw [h2, h1] at hzrp
    exact hzrp
  have hz' : z = r + 2 ^ d * (z / 2 ^ d) := by
    have hdm := Nat.div_add_mod z (2 ^ d)
    omega
  rw [hz']
  exact leaf_sound_img hadm' hshape.1 hcheck (z / 2 ^ d)

#print axioms trie_check03
#print axioms coverTrie03_cylinders
#print axioms leavesGroup03_shape
#print axioms all_leaves_global03
#print axioms path_all_group03

end R329Forest
