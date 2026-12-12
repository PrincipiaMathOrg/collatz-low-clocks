import Collatz.Community.Ledger.Row314DetachedBatch0
import Collatz.Community.Ledger.Row314DetachedBatch1

namespace CollatzConjecture.Row314DetachedData
open Row314DetachedBook
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def file : File := (F 128 (F 256 (F 512 (F 1024 (F 2048 (F 4096 c0 c1) c2) (F 2048 c3 c4)) (F 1024 (F 2048 c5 (F 4096 c6 (F 8192 (F 16384 c7 (F 32768 c8 (F 131072 (F 524288 c9 (F 1048576 c10 (F 2097152 c11 c12))) c13))) c14))) (F 2048 (F 4096 c15 c16) (F 4096 c17 c18)))) (F 512 (F 1024 (F 2048 (F 4096 (F 8192 (F 16384 c19 (F 32768 (F 65536 c20 c21) c22)) c23) (F 8192 (F 16384 (F 32768 c24 c25) (F 32768 c26 (F 65536 (F 524288 c27 (F 1048576 (F 8388608 c28 (F 16777216 c29 c30)) c31)) c32))) c33)) (F 4096 (F 8192 c34 (F 16384 c35 (F 32768 (F 65536 (F 131072 (F 524288 (F 1048576 (F 4194304 (F 134217728 c36 c37) c38) c39) c40) c41) c42) c43))) (F 8192 c44 (F 16384 (F 32768 c45 c46) c47)))) (F 2048 (F 4096 (F 8192 c48 c49) (F 8192 c50 c51)) (F 4096 (F 8192 c52 (F 16384 c53 c54)) c55))) (F 1024 (F 2048 (F 4096 (F 8192 (F 16384 c56 c57) c58) (F 8192 c59 c60)) (F 4096 (F 8192 c61 c62) (F 8192 c63 (F 16384 c64 (F 32768 (F 65536 (F 131072 (F 262144 c65 (F 524288 c66 (F 1048576 (F 4194304 c67 (F 8388608 (F 16777216 c68 c69) c70)) c71))) c72) c73) c74))))) (F 2048 (F 4096 (F 8192 c75 c76) (F 8192 (F 16384 (F 32768 c77 c78) c79) c80)) c81)))) (F 256 (F 512 (F 1024 c82 c83) (F 1024 c84 (F 2048 c85 c86))) (F 512 (F 1024 (F 2048 c87 c88) (F 2048 (F 4096 c89 c90) (F 4096 c91 c92))) (F 1024 (F 2048 (F 4096 c93 c94) c95) (F 2048 c96 c97)))))
theorem ready : Ready file := (combine (combine (combine (combine (combine (combine v0 v1) v2) (combine v3 v4)) (combine (combine v5 (combine v6 (combine (combine v7 (combine v8 (combine (combine v9 (combine v10 (combine v11 v12))) v13))) v14))) (combine (combine v15 v16) (combine v17 v18)))) (combine (combine (combine (combine (combine (combine v19 (combine (combine v20 v21) v22)) v23) (combine (combine (combine v24 v25) (combine v26 (combine (combine v27 (combine (combine v28 (combine v29 v30)) v31)) v32))) v33)) (combine (combine v34 (combine v35 (combine (combine (combine (combine (combine (combine (combine v36 v37) v38) v39) v40) v41) v42) v43))) (combine v44 (combine (combine v45 v46) v47)))) (combine (combine (combine v48 v49) (combine v50 v51)) (combine (combine v52 (combine v53 v54)) v55))) (combine (combine (combine (combine (combine v56 v57) v58) (combine v59 v60)) (combine (combine v61 v62) (combine v63 (combine v64 (combine (combine (combine (combine v65 (combine v66 (combine (combine v67 (combine (combine v68 v69) v70)) v71))) v72) v73) v74))))) (combine (combine (combine v75 v76) (combine (combine (combine v77 v78) v79) v80)) v81)))) (combine (combine (combine v82 v83) (combine v84 (combine v85 v86))) (combine (combine (combine v87 v88) (combine (combine v89 v90) (combine v91 v92))) (combine (combine (combine v93 v94) v95) (combine v96 v97)))))

abbrev bank := file.bank
abbrev Family (b : ℕ) := bank.Has b

theorem count : bank.items.length=7935 := by decide +kernel
theorem ordered : bank.ordered=true := by decide +kernel

theorem origin {b} (hit : Family b) :
    b%576=82 ∧ Row314TwoFamilyIndependentFootprints.Shield b := earlier ready hit

#print axioms count
#print axioms ordered
#print axioms origin

end CollatzConjecture.Row314DetachedData
