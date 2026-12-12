import Collatz.Community.Ledger.Row314RawTwoHelperCoverage
import Collatz.Community.Ledger.Row314CommonRank
import Collatz.Community.Ledger.Original54CrossedRank

/-! One-donor forms of raw TwoHelperBook rows 9, 13, 19, 26, 45 (part lean-5b0fdeb0203f,
source: findings note of think-7533c1d8265a). Rows 13 and 19 are ordinary `Row314CommonRank.Paid`
(straight helper clause) and rows 9, 26, 45 are `Original54CrossedRank.Swapped`, at every weight W,
given the single fee inequality for the one donor. Each contact is one affine identity in t. -/

namespace CollatzConjecture.Row314RawOneDonor
open TwoHelperBook (B D E)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

private theorem join {f g : Form} {i j : ℕ} (hf : 2^i ∣ f.slope) (hg : 2^j ∣ g.slope)
    (e : endpoint f i = endpoint g j) (t : ℕ) :
    shortcutStep^[i] (value f t) = shortcutStep^[j] (value g t) := by
  rw [endpoint_value f i t hf, endpoint_value g j t hg, e]

private theorem joinU {f g : Form} {i j : ℕ} (fp : 0 < f.constant) (gp : 0 < g.constant)
    (hf : 2^i ∣ (upper f).slope) (hg : 2^j ∣ (upper g).slope)
    (e : endpoint (upper f) i = endpoint (upper g) j) (t : ℕ) :
    shortcutStep^[i] (9*value f t-1) = shortcutStep^[j] (9*value g t-1) := by
  rw [← upper_value f t fp, ← upper_value g t gp]; exact join hf hg e t

private theorem joinUL {f g : Form} {i j : ℕ} (fp : 0 < f.constant)
    (hf : 2^i ∣ (upper f).slope) (hg : 2^j ∣ g.slope)
    (e : endpoint (upper f) i = endpoint g j) (t : ℕ) :
    shortcutStep^[i] (9*value f t-1) = shortcutStep^[j] (value g t) := by
  rw [← upper_value f t fp]; exact join hf hg e t

private theorem joinLU {f g : Form} {i j : ℕ} (gp : 0 < g.constant)
    (hf : 2^i ∣ f.slope) (hg : 2^j ∣ (upper g).slope)
    (e : endpoint f i = endpoint (upper g) j) (t : ℕ) :
    shortcutStep^[i] (value f t) = shortcutStep^[j] (9*value g t-1) := by
  rw [← upper_value g t gp]; exact join hf hg e t

private theorem p24 : (2:ℕ)^24 = 16777216 := by norm_num

theorem row13_ordinary {W : ℕ → ℕ} (t : ℕ) (cheap : W (D 13 t) < W (B 13 t)) :
    Row314CommonRank.Paid W (6867407 + 2^24*t) := by
  have eB : Row314CommonRank.parent (6867407 + 2^24*t) = B 13 t := by
    show 82+288*(6867407 + 2^24*t) = 1977813298+4831838208*t; rw [p24]; omega
  have eC : D 13 t = value ⟨69532498,169869312⟩ t := rfl
  have eV : B 13 t = value ⟨1977813298,4831838208⟩ t := rfl
  have pos : 0 < D 13 t := by show 0 < 69532498+169869312*t; omega
  have m9 : D 13 t % 9 = 1 := by show (69532498+169869312*t) % 9 = 1; omega
  have low : shortcutStep^[19] (B 13 t) = shortcutStep^[11] (D 13 t) := by
    rw [eV, eC]; exact join (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have high : shortcutStep^[29] (9*B 13 t-1) = shortcutStep^[21] (9*D 13 t-1) := by
    rw [eV, eC]; exact joinU (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  refine Or.inr (Or.inr (Or.inl ⟨D 13 t, pos, m9, ?_, ?_, ?_⟩))
  · rw [eB]; exact cheap
  · rw [eB]; exact ⟨19, 11, low⟩
  · rw [eB]; exact ⟨29, 21, high⟩

theorem row19_ordinary {W : ℕ → ℕ} (t : ℕ) (cheap : W (E 19 t) < W (B 19 t)) :
    Row314CommonRank.Paid W (302226 + 2^24*t) := by
  have eB : Row314CommonRank.parent (302226 + 2^24*t) = B 19 t := by
    show 82+288*(302226 + 2^24*t) = 87041170+4831838208*t; rw [p24]; omega
  have eC : E 19 t = value ⟨1838098,102036672⟩ t := rfl
  have eV : B 19 t = value ⟨87041170,4831838208⟩ t := rfl
  have pos : 0 < E 19 t := by show 0 < 1838098+102036672*t; omega
  have m9 : E 19 t % 9 = 1 := by show (1838098+102036672*t) % 9 = 1; omega
  have low : shortcutStep^[27] (B 19 t) = shortcutStep^[4] (E 19 t) := by
    rw [eV, eC]; exact join (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have high : shortcutStep^[26] (9*B 19 t-1) = shortcutStep^[3] (9*E 19 t-1) := by
    rw [eV, eC]; exact joinU (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  refine Or.inr (Or.inr (Or.inl ⟨E 19 t, pos, m9, ?_, ?_, ?_⟩))
  · rw [eB]; exact cheap
  · rw [eB]; exact ⟨27, 4, low⟩
  · rw [eB]; exact ⟨26, 3, high⟩

theorem row9_swapped {W : ℕ → ℕ} (t : ℕ) (cheap : W (E 9 t) < W (B 9 t)) :
    Original54CrossedRank.Swapped W (B 9 t) := by
  have eC : E 9 t = value ⟨115398711442,626913312768⟩ t := rfl
  have eV : B 9 t = value ⟨1821527797042,9895604649984⟩ t := rfl
  have pos : 0 < E 9 t := by show 0 < 115398711442+626913312768*t; omega
  have m9 : E 9 t % 9 = 1 := by show (115398711442+626913312768*t) % 9 = 1; omega
  have up : shortcutStep^[23] (9*B 9 t-1) = shortcutStep^[0] (E 9 t) := by
    rw [eV, eC]; exact joinUL (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have low : shortcutStep^[40] (B 9 t) = shortcutStep^[17] (9*E 9 t-1) := by
    rw [eV, eC]; exact joinLU (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  exact ⟨E 9 t, 23, 0, 40, 17, pos, m9, cheap, up, low⟩

theorem row26_swapped {W : ℕ → ℕ} (t : ℕ) (cheap : W (E 26 t) < W (B 26 t)) :
    Original54CrossedRank.Swapped W (B 26 t) := by
  have eC : E 26 t = value ⟨965334805138,1320903770112⟩ t := rfl
  have eV : B 26 t = value ⟨14463690395410,19791209299968⟩ t := rfl
  have pos : 0 < E 26 t := by show 0 < 965334805138+1320903770112*t; omega
  have m9 : E 26 t % 9 = 1 := by show (965334805138+1320903770112*t) % 9 = 1; omega
  have up : shortcutStep^[15] (9*B 26 t-1) = shortcutStep^[0] (E 26 t) := by
    rw [eV, eC]; exact joinUL (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have low : shortcutStep^[41] (B 26 t) = shortcutStep^[26] (9*E 26 t-1) := by
    rw [eV, eC]; exact joinLU (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  exact ⟨E 26 t, 15, 0, 41, 26, pos, m9, cheap, up, low⟩

theorem row45_swapped {W : ℕ → ℕ} (t : ℕ) (cheap : W (E 45 t) < W (B 45 t)) :
    Original54CrossedRank.Swapped W (B 45 t) := by
  have eC : E 45 t = value ⟨1287673653394,40122452017152⟩ t := rfl
  have eV : B 45 t = value ⟨20325472649362,633318697598976⟩ t := rfl
  have pos : 0 < E 45 t := by show 0 < 1287673653394+40122452017152*t; omega
  have m9 : E 45 t % 9 = 1 := by show (1287673653394+40122452017152*t) % 9 = 1; omega
  have up : shortcutStep^[27] (9*B 45 t-1) = shortcutStep^[4] (E 45 t) := by
    rw [eV, eC]; exact joinUL (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  have low : shortcutStep^[46] (B 45 t) = shortcutStep^[23] (9*E 45 t-1) := by
    rw [eV, eC]; exact joinLU (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) t
  exact ⟨E 45 t, 27, 4, 46, 23, pos, m9, cheap, up, low⟩

#print axioms row13_ordinary
#print axioms row19_ordinary
#print axioms row9_swapped
#print axioms row26_swapped
#print axioms row45_swapped
end CollatzConjecture.Row314RawOneDonor
