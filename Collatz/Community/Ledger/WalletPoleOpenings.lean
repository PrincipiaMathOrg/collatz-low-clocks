import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.WalletPoleOpenings
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000
private theorem contact (a b : Form) (i j k : ℕ) (da : 2^i∣a.slope) (db : 2^j∣b.slope)
    (word : endpoint a i=endpoint b j) : shortcutStep^[i] (value a k)=shortcutStep^[j] (value b k) := by
  rw [endpoint_value _ _ _ da,endpoint_value _ _ _ db,word]
theorem contact_114241740 (k : ℕ) :
    shortcutStep^[14] (37252435483017010+41645929731342336*k)=shortcutStep^[52] (326307384827788481+364791569817010176*k) :=
  contact ⟨37252435483017010,41645929731342336⟩ ⟨326307384827788481,364791569817010176⟩ _ _ k (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms contact_114241740
theorem contact_1521168 (k : ℕ) :
    shortcutStep^[14] (69812547388719759154+91079648322445688832*k)=shortcutStep^[42] (48371636309644421938+63107160369505763328*k) :=
  contact ⟨69812547388719759154,91079648322445688832⟩ ⟨48371636309644421938,63107160369505763328⟩ _ _ k (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms contact_1521168
theorem contact_17829888 (k : ℕ) :
    shortcutStep^[14] (1179642712455391002418+2459150504706033598464*k)=shortcutStep^[47] (8718394293907424545985+18174862186417659838464*k) :=
  contact ⟨1179642712455391002418,2459150504706033598464⟩ ⟨8718394293907424545985,18174862186417659838464⟩ _ _ k (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms contact_17829888
theorem contact_237093 (k : ℕ) :
    shortcutStep^[14] (790740408692588338+1124440102746243072*k)=shortcutStep^[44] (2191549163885556929+3116402981210161152*k) :=
  contact ⟨790740408692588338,1124440102746243072⟩ ⟨2191549163885556929,3116402981210161152⟩ _ _ k (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms contact_237093
theorem contact_846641625 (k : ℕ) :
    shortcutStep^[14] (4765596746479378661170+7377451514118100795392*k)=shortcutStep^[48] (23480754549874372323521+36349724372835319676928*k) :=
  contact ⟨4765596746479378661170,7377451514118100795392⟩ ⟨23480754549874372323521,36349724372835319676928⟩ _ _ k (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms contact_846641625
end CollatzConjecture.WalletPoleOpenings
