import Collatz.Community.Ledger.OriginalOwnerGateFloor
namespace CollatzConjecture.OriginalNativeOwnerTable

def level (i : ℕ) : ℕ := if i<1974 then (if i<1195 then (if i<201 then (if i<20 then (if i<11 then (if i=5 then 67 else 128) else (if i=11 then 67 else 128)) else (if i<63 then (if i=20 then 14 else 128) else (if i<196 then (if i=63 then 14 else 128) else (if i=196 then 67 else 128)))) else (if i<835 then (if i<206 then (if i=201 then 101 else 128) else (if i=206 then 14 else 128)) else (if i<886 then (if i=835 then 89 else 128) else (if i<1015 then (if i=886 then 89 else 128) else (if i=1015 then 67 else 128))))) else (if i<1765 then (if i<1638 then (if i<1600 then (if i=1195 then 67 else 128) else (if i=1600 then 119 else 128)) else (if i<1667 then (if i=1638 then 119 else 128) else (if i<1753 then (if i=1667 then 67 else 128) else (if i=1753 then 54 else 128)))) else (if i<1872 then (if i<1766 then (if i=1765 then 89 else 128) else (if i=1766 then 54 else 128)) else (if i<1924 then (if i=1872 then 119 else 128) else (if i<1972 then (if i=1924 then 119 else 128) else (if i=1972 then 14 else 128)))))) else (if i<3340 then (if i<2081 then (if i<1980 then (if i<1978 then (if i=1974 then 14 else 128) else (if i=1978 then 14 else 128)) else (if i<1982 then (if i=1980 then 14 else 128) else (if i<2079 then (if i=1982 then 14 else 128) else (if i=2079 then 101 else 128)))) else (if i<3198 then (if i<2951 then (if i=2081 then 14 else 128) else (if i=2951 then 89 else 128)) else (if i<3207 then (if i=3198 then 54 else 128) else (if i<3246 then (if i=3207 then 54 else 128) else (if i=3246 then 81 else 128))))) else (if i<4020 then (if i<3922 then (if i<3459 then (if i=3340 then 119 else 128) else (if i=3459 then 14 else 128)) else (if i<3993 then (if i=3922 then 89 else 128) else (if i<4019 then (if i=3993 then 107 else 128) else (if i=4019 then 89 else 128)))) else (if i<4731 then (if i<4273 then (if i=4020 then 89 else 128) else (if i=4273 then 67 else 128)) else (if i<4759 then (if i=4731 then 67 else 128) else (if i<4864 then (if i=4759 then 67 else 128) else (if i=4864 then 72 else 128))))))

def exceptions : List ℕ := [20, 63, 206, 1753, 1766, 1972, 1974, 1978, 1980, 1982, 2081, 3198, 3207, 3459]

theorem room {i : ℕ} (off : i∉exceptions) : 64<level i := by
  unfold level
  unfold exceptions at off
  simp only [List.mem_cons,List.not_mem_nil,or_false] at off
  split_ifs <;> omega
#print axioms room
end CollatzConjecture.OriginalNativeOwnerTable
