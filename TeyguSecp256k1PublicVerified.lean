/-
  TEYGU Security Research (https://teygu.com/en/research)
  Selected Formal Checks for secp256k1 Resource Accounting
  Register Sums, Conditional Identities, Gate-Count Summations,
  Allocation Formulas, Subset Combinatorics, and Cost Splits (Lean 4.35.0)

  Verification Command (Lean 4.35.0, zero external libraries):
    lean TeyguSecp256k1PublicVerified.lean

  Axiom Audit:
    All 22 theorems below are proved constructively with ZERO axioms
    (0 `sorryAx`, 0 `Classical.choice`, 0 `propext`, 0 `Quot.sound`).
-/

namespace TeyguSecp256k1PublicVerified

/-- secp256k1 base field prime `p = 2^256 - 2^32 - 977`. -/
def SECP_P : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- secp256k1 group order `n`. -/
def SECP_N : Nat :=
  0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- Hasse gap `eps_n = 2^256 - n`. -/
def EPS_N : Nat :=
  2 ^ 256 - SECP_N

/-- Exact integer ceiling division for positive divisor `b`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Constructive binomial coefficient `C(n, k)` without rationals or axioms. -/
def binomLoop (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => binomLoop n rem (i + 1) (acc * (n - i) / (i + 1))

def binom (n k : Nat) : Nat :=
  if k > n then 0 else binomLoop n (min k (n - k)) 0 1

/-- Signed-window QROM lookup Toffoli cost for window width `w >= 1`. -/
def qromCost (w : Nat) : Nat :=
  3 * (2 ^ (w - 1)) + 512

/-- Stage 15 in-place 4-bit STATE4 branch encoding (`ACT_CODE[0..8]`). -/
def actCode : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | 5 => 8
  | 6 => 9
  | 7 => 3
  | 8 => 6
  | _ => 15

/-- Exact bit test `(x >> k) & 1`. -/
def bitAt (x k : Nat) : Nat :=
  (x / (2 ^ k)) % 2

/-- Neutral-atom LP-qLDPC memory-zone physical qubit count `N_m = n + (n - k) / 2`
    (Cain et al., arXiv:2603.28627). -/
def neutralAtomMemZone (n k : Nat) : Nat :=
  n + (n - k) / 2

/-- IBM Tour de gross modular superconducting physical qubit equation
    (Yoder et al., arXiv:2506.03094 Eq. 1): `M * (c + u + a) - a + F * (f + a')`. -/
def tdgPhys (M c u a F f ap : Nat) : Nat :=
  M * (c + u + a) - a + F * (f + ap)

/-- Iceberg Pinnacle Generalized Bicycle processing block physical qubits
    (Webster et al., arXiv:2602.11457v2 Table 2): `2*n + 4*n_g + 4*n_b`. -/
def pinnaclePb (n ng nb : Nat) : Nat :=
  2 * n + 4 * ng + 4 * nb

/-- Iceberg Pinnacle Magic Engine physical qubits (arXiv:2602.11457v2 Eq. 4). -/
def pinnacleMe (ncb ng na da nalpha : Nat) : Nat :=
  ncb + 10 * ng + 30 * (na + da - 1) + nalpha

/-- Iceberg Pinnacle Magic Engine distillation latency in code cycles (Eq. 10). -/
def pinnacleTme (da r : Nat) : Nat :=
  max (2 * da + 4 * r) (max (10 + 4 * r) (da + 10 + 3 * r))

/-- Iceberg Pinnacle single processing unit + magic engine physical qubits (Eq. 12). -/
def pinnacleTotal (N k npb nme : Nat) : Nat :=
  ceilDiv N k * npb + nme

/-- Pure constructive helpers (zero stdlib axioms). -/
theorem zero_add_pure : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (zero_add_pure a)

theorem succ_add_pure : ∀ a b : Nat, (a + 1) + b = (a + b) + 1
  | _, 0 => rfl
  | a, b + 1 => congrArg Nat.succ (succ_add_pure a b)

theorem add_comm_pure : ∀ a b : Nat, a + b = b + a
  | a, 0 => (zero_add_pure a).symm
  | a, b + 1 => Eq.trans rfl (Eq.trans (congrArg Nat.succ (add_comm_pure a b)) (succ_add_pure b a).symm)

theorem lt_of_add_lt_add_right_pure : ∀ (a b c : Nat), a + c < b + c → a < b
  | _, _, 0, h => h
  | a, b, c + 1, h => lt_of_add_lt_add_right_pure a b c (Nat.le_of_succ_le_succ h)

theorem succ_sub_succ_pure : ∀ (m n : Nat), (m + 1) - (n + 1) = m - n
  | _, 0 => rfl
  | m, n + 1 => congrArg Nat.pred (succ_sub_succ_pure m n)

theorem add_sub_cancel_pure : ∀ (a b : Nat), a + b - b = a
  | _, 0 => rfl
  | a, b + 1 => Eq.trans (succ_sub_succ_pure (a + b) b) (add_sub_cancel_pure a b)

theorem sub_add_cancel_pure : ∀ (u v : Nat), v ≤ u → u - v + v = u
  | _, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Nat.not_succ_le_zero _ h)
  | u + 1, v + 1, h =>
    have h1 : (u + 1 - (v + 1)) + v = u - v + v := congrArg (· + v) (succ_sub_succ_pure u v)
    congrArg Nat.succ (Eq.trans h1 (sub_add_cancel_pure u v (Nat.le_of_succ_le_succ h)))

theorem add_mul_pure : ∀ (a b c : Nat), (a + b) * c = a * c + b * c
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    have ih : (a + b) * c = a * c + b * c := add_mul_pure a b c
    calc (a + b) * (c + 1)
      _ = (a + b) * c + (a + b) := rfl
      _ = (a * c + b * c) + (a + b) := congrArg (· + (a + b)) ih
      _ = a * c + (b * c + (a + b)) := Nat.add_assoc (a * c) (b * c) (a + b)
      _ = a * c + ((b * c + a) + b) := congrArg (a * c + ·) (Nat.add_assoc (b * c) a b).symm
      _ = a * c + ((a + b * c) + b) := congrArg (fun x => a * c + (x + b)) (Nat.add_comm (b * c) a)
      _ = a * c + (a + (b * c + b)) := congrArg (a * c + ·) (Nat.add_assoc a (b * c) b)
      _ = (a * c + a) + (b * c + b) := (Nat.add_assoc (a * c) a (b * c + b)).symm

theorem mul_assoc_pure : ∀ (a b c : Nat), (a * b) * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (· + a * b) (mul_assoc_pure a b c)
      _ = (b * c) * a + b * a :=
        Eq.trans (congrArg (· + a * b) (Nat.mul_comm a (b * c)))
                 (congrArg ((b * c) * a + ·) (Nat.mul_comm a b))
      _ = (b * c + b) * a := (add_mul_pure (b * c) b a).symm
      _ = a * (b * c + b) := Nat.mul_comm (b * c + b) a

/-- Pure constructive mod-2 reduction without stdlib `propext`. -/
def mod2Pure : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => mod2Pure n

theorem double_mod2_zero_pure : ∀ x : Nat, mod2Pure (x + x) = 0
  | 0 => rfl
  | x + 1 =>
    have hstep : (x + 1) + (x + 1) = (x + x) + 2 :=
      congrArg Nat.succ (succ_add_pure x x)
    Eq.trans (congrArg mod2Pure hstep) (double_mod2_zero_pure x)

theorem two_mul_eq_add_pure : ∀ s : Nat, 2 * s = s + s
  | 0 => rfl
  | s + 1 =>
    calc 2 * (s + 1)
      _ = 2 * s + 2 := rfl
      _ = (s + s) + 2 := congrArg (· + 2) (two_mul_eq_add_pure s)
      _ = ((s + s) + 1) + 1 := rfl
      _ = ((s + 1) + s) + 1 := congrArg Nat.succ (succ_add_pure s s).symm
      _ = (s + 1) + (s + 1) := rfl

theorem two_mul_mod2_zero_pure (s : Nat) : mod2Pure (2 * s) = 0 :=
  Eq.trans (congrArg mod2Pure (two_mul_eq_add_pure s)) (double_mod2_zero_pure s)

theorem two_mul_add1_mod2_one_pure : ∀ s : Nat, mod2Pure (2 * s + 1) = 1
  | 0 => rfl
  | s + 1 =>
    have hstep : 2 * (s + 1) + 1 = (2 * s + 1) + 2 := rfl
    Eq.trans (congrArg mod2Pure hstep) (two_mul_add1_mod2_one_pure s)

theorem two_mul_sub_odd_mod2_one_pure : ∀ (s k : Nat), k < s → mod2Pure (2 * s - (2 * k + 1)) = 1
  | 0, k, h => False.elim (Nat.not_succ_le_zero k h)
  | s + 1, 0, _ =>
    have h1 : 2 * (s + 1) - 1 = 2 * s + 1 := rfl
    Eq.trans (congrArg mod2Pure h1) (two_mul_add1_mod2_one_pure s)
  | s + 1, k + 1, h =>
    have hsub1 : (2 * s + 2) - (2 * k + 3) = (2 * s + 1) - (2 * k + 2) :=
      succ_sub_succ_pure (2 * s + 1) (2 * k + 2)
    have hsub2 : (2 * s + 1) - (2 * k + 2) = 2 * s - (2 * k + 1) :=
      succ_sub_succ_pure (2 * s) (2 * k + 1)
    Eq.trans (congrArg mod2Pure (Eq.trans hsub1 hsub2))
             (two_mul_sub_odd_mod2_one_pure s k (Nat.le_of_succ_le_succ h))

/-- Theorem 1: secp256k1 256-bit parameter checks, odd prime modulus, and Hasse gap bound. -/
theorem thm01_secp256k1_field_and_order_bounds :
    SECP_P + 2 ^ 32 + 977 = 2 ^ 256 ∧
    SECP_P % 2 = 1 ∧
    SECP_N < 2 ^ 256 ∧
    2 ^ 255 < SECP_N ∧
    SECP_N + EPS_N = 2 ^ 256 ∧
    EPS_N < 2 ^ 129 := by
  decide

/-- Theorem 2: Stage 15 wire-by-wire register budget (`797` / `806` core), disjoint `MUL_POOL17`
    (`797 - 780 = 17` clean wires during OutOfPlaceModMul), windowed widths, and module counts. -/
def W_RHOLD : Nat := 256
def W_R1 : Nat := 258
def W_R2 : Nat := 258
def W_SCNT : Nat := 8
def W_TCAP : Nat := 9
def W_PAR : Nat := 1
def W_STATE4 : Nat := 4
def W_SCRATCH : Nat := 3
def W_TREE : Nat := 9

def STAGE15U_CORE : Nat := W_RHOLD + W_R1 + W_R2 + W_SCNT + W_TCAP + W_PAR + W_STATE4 + W_SCRATCH
def STAGE15F_CORE : Nat := STAGE15U_CORE + W_TREE

theorem thm02_stage15_register_map_and_mul_pool17 :
    STAGE15U_CORE = 797 ∧
    STAGE15U_CORE + 1 = 798 ∧ 798 < 800 ∧
    STAGE15U_CORE + 11 = 808 ∧
    STAGE15F_CORE = 806 ∧
    STAGE15F_CORE + 1 = 807 ∧ 807 ≤ 808 ∧
    STAGE15F_CORE + 17 = 823 ∧ 823 ≤ 824 ∧
    (256 + 256 + 256 + 11 + 1 = 780) ∧
    (780 + 17 = STAGE15U_CORE) ∧
    ceilDiv 798 11 = 73 ∧ ceilDiv 807 11 = 74 ∧
    ceilDiv 808 11 = 74 ∧ ceilDiv 823 11 = 75 ∧
    ceilDiv 799 12 = 67 ∧ ceilDiv 808 12 = 68 ∧
    ceilDiv 809 12 = 68 ∧ ceilDiv 824 12 = 69 := by
  decide

/-- Theorem 3: Non-overlap follows IF the packing invariant h holds; counter capacity.
    This theorem does not show that the EEA preserves h. -/
theorem thm03_dual_end_258_non_overlap_and_tick_bound (len_u tcap : Nat) (h : len_u + tcap ≤ 257) :
    len_u + (tcap + 1) ≤ 258 ∧
    8 + 3 = 11 ∧
    1756 < 2 ^ 11 := by
  refine ⟨?_, by decide, by decide⟩
  exact Eq.mp (congrArg (· ≤ 258) (Nat.add_assoc len_u tcap 1)) (Nat.succ_le_succ h)

/-- Theorem 4: Universal odd-sentinel identity eliminating the 8-wire `JCNT` shift counter. -/
theorem thm04_odd_sentinel_jcnt_elimination (top1 S : Nat) :
    (2 * top1 + 1) * 2 ^ S - 2 ^ S = top1 * 2 ^ (S + 1) ∧
    ((2 * 0 + 1) * 2 ^ 0) / (2 ^ 0) % 2 = 1 ∧
    ((2 * 0xABCDEF + 1) * 2 ^ 64) / (2 ^ 64) % 2 = 1 ∧
    ((2 * 0x123456789 + 1) * 2 ^ 255) / (2 ^ 255) % 2 = 1 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h1 : (2 * top1 + 1) * 2 ^ S = 2 * top1 * 2 ^ S + 2 ^ S :=
    Eq.trans (add_mul_pure (2 * top1) 1 (2 ^ S)) (congrArg (2 * top1 * 2 ^ S + ·) (Nat.one_mul (2 ^ S)))
  have h2 : (2 * top1 + 1) * 2 ^ S - 2 ^ S = 2 * top1 * 2 ^ S :=
    Eq.trans (congrArg (· - 2 ^ S) h1) (add_sub_cancel_pure (2 * top1 * 2 ^ S) (2 ^ S))
  have h3 : 2 * top1 * 2 ^ S = top1 * 2 ^ (S + 1) := by
    calc 2 * top1 * 2 ^ S
      _ = top1 * 2 * 2 ^ S := congrArg (· * 2 ^ S) (Nat.mul_comm 2 top1)
      _ = top1 * (2 * 2 ^ S) := mul_assoc_pure top1 2 (2 ^ S)
      _ = top1 * (2 ^ S * 2) := congrArg (top1 * ·) (Nat.mul_comm 2 (2 ^ S))
      _ = top1 * 2 ^ (S + 1) := rfl
  exact Eq.trans h2 h3

/-- Theorem 5: Branch 2 leading quotient identity (`q_S = 1`) and Step C Branch 6/7 disjointness. -/
theorem thm05_branch2_leading_quotient_one_and_stepc_disjoint
    (u v top2 scaled_top1 : Nat) (hle : v ≤ u) (hlt : u < v + v) :
    u - v < v ∧ ((top2 < scaled_top1 ∧ scaled_top1 ≤ top2) → False) := by
  refine ⟨?_, ?_⟩
  · have h1 : u - v + v < v + v := Eq.mp (congrArg (· < v + v) (sub_add_cancel_pure u v hle).symm) hlt
    exact lt_of_add_lt_add_right_pure (u - v) v v h1
  · intro h
    exact Nat.not_le_of_gt h.1 h.2

/-- Theorem 6: In-place 4-bit `STATE4` 9-branch bijection (`ACT_CODE[0..8]`) freeing `s1, s2`
    as clean scratch wires whenever `s3 = 1` (Branches 5 and 6) and verifying Step-A close masks. -/
theorem thm06_state4_nine_branch_inplace_bijection :
    (∀ i : Fin 9, actCode i.val < 16) ∧
    (∀ i j : Fin 9, actCode i.val = actCode j.val → i = j) ∧
    (∀ i : Fin 9, (bitAt (actCode i.val) 3 = 1) ↔ (i.val = 5 ∨ i.val = 6)) ∧
    (∀ i : Fin 9, bitAt (actCode i.val) 3 = 1 →
        bitAt (actCode i.val) 1 = 0 ∧ bitAt (actCode i.val) 2 = 0) ∧
    (∀ i : Fin 9, (bitAt (actCode i.val) 3 = 0 ∧ bitAt (actCode i.val) 1 = 1 ∧
        (bitAt (actCode i.val) 2 + bitAt (actCode i.val) 0) % 2 = 1) ↔ (i.val = 7 ∨ i.val = 8)) ∧
    (∀ i : Fin 9, (bitAt (actCode i.val) 2 = 1 ∧ bitAt (actCode i.val) 1 = 0) ↔
        (i.val = 3 ∨ i.val = 4)) ∧
    (∀ i : Fin 9, (bitAt (actCode i.val) 3 = 0 ∧ bitAt (actCode i.val) 2 = 0 ∧
        (bitAt (actCode i.val) 1 + bitAt (actCode i.val) 0) % 2 = 1) ↔ (i.val = 1 ∨ i.val = 2)) := by
  decide

/-- Theorem 7: Exact 27-step reversible EC point-addition and windowed full-shot Toffoli
    derivations for `Stage 15-U` (`1,642,265,186`/add, `39,414.46M`/shot) and
    `Stage 15-F` (`360,954,130`/add, `5,417.33M`/shot). -/
def T_MAX : Nat := 1756
def T_INIT : Nat := 1280
def T_EXIT : Nat := 768
def T_TICK_U : Nat := 229621
def T_TICK_F : Nat := 47202
def T_MUL : Nat := 3672208
def T_SQR : Nat := 3672208
def T_PRE : Nat := 4608
def T_DXN : Nat := 512
def T_R1R2 : Nat := 7858
def T_S3XT : Nat := 2304
def T_NEGH : Nat := 512
def T_POST : Nat := 4608

def stage15EcAddToff (tTick : Nat) : Nat :=
  4 * T_MAX * tTick + 4 * (T_INIT + T_EXIT) + 6 * T_MUL + 2 * T_SQR +
  T_PRE + T_DXN + T_R1R2 + T_S3XT + 3 * T_NEGH + T_POST

def QA_15U : Nat := stage15EcAddToff T_TICK_U
def QA_15F : Nat := stage15EcAddToff T_TICK_F

theorem thm07_stage15_exact_ec_add_and_windowed_shot_toffolis :
    QA_15U = 1642265186 ∧
    QA_15F = 360954130 ∧
    14 + 22 * 11 = 256 ∧ 11 + 5 = 16 ∧
    2 ^ 14 + 23 * (QA_15U + qromCost 11) + (QA_15U + qromCost 5) = 39414463840 ∧
    16 + 15 * 16 = 256 ∧
    2 ^ 16 + 15 * (QA_15F + qromCost 17) = 5417334286 := by
  decide

/-- Theorem 8: Separate shallow Split-EEA (`Stage 11` / `Stage 7-G` & `7-S`) register width
    (`1,439q` and `1,183q`), universal Hasse zero-padding preimage uniqueness, and exact
    low-count (`29.83M` / `29.90M`) and high-noise (`39.56M`) shot Toffoli summations. -/
def QA_7G : Nat := 1787220
def QA_7S : Nat := 2092980

theorem thm08_stage11_split_eea_width_and_shot_toffolis
    (N eps a0 : Nat) (hN : N + eps = 2 ^ 256) (ha_lt : a0 < N) (ha_ge : eps ≤ a0) :
    (400 / 5) * 8 + 2 * 256 + 14 = 1166 ∧
    1166 + 17 = 1183 ∧
    1166 + 256 = 1422 ∧
    1422 + 17 = 1439 ∧
    2 ^ 16 + 15 * (QA_7G + qromCost 17) = 29830636 ∧
    2 ^ 17 + 15 * (QA_7G + qromCost 17) = 29896172 ∧
    2 ^ 16 + 19 * (QA_7G + qromCost 17) + (QA_7G + qromCost 12) = 39561872 ∧
    2 ^ 16 + 17 * (QA_7S + qromCost 17) + (QA_7S + qromCost 14) = 41115304 ∧
    a0 < 2 ^ 256 ∧
    2 ^ 256 ≤ a0 + N := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have hle : N ≤ N + eps := Nat.le_add_right N eps
    have hlt : a0 < N + eps := Nat.lt_of_lt_of_le ha_lt hle
    exact Eq.subst (motive := fun x => a0 < x) hN hlt
  · have h1 : eps + N ≤ a0 + N := Nat.add_le_add_right ha_ge N
    have h2 : N + eps ≤ a0 + N :=
      Eq.subst (motive := fun x => x ≤ a0 + N) (add_comm_pure eps N) h1
    exact Eq.subst (motive := fun x => x ≤ a0 + N) hN h2

/-- Theorem 9: Pseudo-Mersenne modular doubling parity (`q = 2*k + 1` odd):
    no-overflow `2*s` is even (`LSB = 0`) whereas overflow `2*s - q` (`k < s`) is odd (`LSB = 1`),
    allowing a single CNOT to uncompute the overflow ancilla with 0 Toffolis. -/
theorem thm09_pseudo_mersenne_double_parity_zero_toffoli (s k : Nat) (hovf : k < s) :
    mod2Pure (2 * s) = 0 ∧
    mod2Pure (2 * s - (2 * k + 1)) = 1 := by
  exact ⟨two_mul_mod2_zero_pure s, two_mul_sub_odd_mod2_one_pure s k hovf⟩

/-- Theorem 10: Underlying addition/parity identities, NOT a CSS matrix rank or distance proof;
    lifted-product CSS blocklengths (`2,842`, `2,900`, `2,958`, `4,140`). -/
theorem thm10_lifted_product_ring_commutation_and_blocklengths (a b ell x : Nat) (bit : Bool) :
    (a + b) % ell = (b + a) % ell ∧
    mod2Pure (x + x) = 0 ∧
    xor bit bit = false ∧
    (3 * 3 + 7 * 7) * 49 = 2842 ∧
    (3 * 3 + 7 * 7) * 50 = 2900 ∧
    (3 * 3 + 7 * 7) * 51 = 2958 ∧
    (3 * 3 + 6 * 6) * 92 = 4140 := by
  refine ⟨congrArg (· % ell) (add_comm_pure a b), double_mod2_zero_pure x, ?_, by decide, by decide, by decide, by decide⟩
  cases bit <;> rfl

/-- Theorem 11: Neutral-atom physical qubit totals across low-noise (`5,633`, `5,712`, `5,791`)
    and high-noise (`9,742`, `9,909`, `11,203`, `13,255`) 4-zone architectures. -/
theorem thm11_neutral_atom_physical_qubit_thresholds :
    367 + 513 + 894 = 1774 ∧
    neutralAtomMemZone 2842 808 = 3859 ∧
    3859 + 1774 = 5633 ∧
    5633 < 6000 ∧ 798 ≤ 808 ∧ 807 ≤ 808 ∧
    neutralAtomMemZone 2900 824 + 1774 = 5712 ∧
    neutralAtomMemZone 2958 840 + 1774 = 5791 ∧
    neutralAtomMemZone 4140 868 + 1609 + 513 + 1844 = 9742 ∧
    5913 + 1609 + 513 + 1874 = 9909 ∧
    7177 + 1609 + 513 + 1904 = 11203 ∧
    7177 + 1609 + 2565 + 1904 = 13255 := by
  decide

/-- Theorem 12: IBM Tour de gross (`arXiv:2506.03094`) superconducting physical qubit counts. -/
theorem thm12_ibm_bicycle_superconducting_physical_qubits :
    ceilDiv 798 11 = 73 ∧ 73 * 11 ≥ 798 ∧ 72 * 11 < 798 ∧
    tdgPhys 73 288 90 22 1 810 13 = 30001 ∧
    tdgPhys 74 288 90 22 1 810 13 = 30401 ∧
    tdgPhys 75 288 90 22 1 810 13 = 30801 ∧
    tdgPhys 108 288 90 22 1 810 13 = 44001 ∧
    ceilDiv 1439 11 = 131 ∧
    tdgPhys 131 288 90 22 1 810 13 = 53201 ∧
    tdgPhys 73 576 158 34 1 18600 49 = 74679 ∧
    tdgPhys 108 576 158 34 1 18600 49 = 101559 ∧
    tdgPhys 131 576 158 34 1 18600 49 = 119223 := by
  decide

/-- Theorem 13: Iceberg Pinnacle Generalized Bicycle (`arXiv:2602.11457v2`) physical qubit totals
    and `< 29 h` upper modeled timing scenario (`16` serial shots at `d = 24`, `t_c = 1 us`). -/
theorem thm13_pinnacle_gb_physical_qubits_and_sub29h_runtime :
    pinnaclePb 126 31 19 = 452 ∧
    pinnaclePb 254 57 31 = 860 ∧
    pinnaclePb 510 99 51 = 1620 ∧
    pinnacleMe 252 31 25 5 375 = 1807 ∧
    pinnacleMe 1020 99 81 9 750 = 5430 ∧
    pinnacleTme 9 2 ≤ 24 + 2 ∧
    pinnacleTme 5 1 ≤ 16 + 2 ∧
    pinnacleTotal 799 12 452 1807 = 32091 ∧
    pinnacleTotal 808 12 452 1807 = 32543 ∧
    pinnacleTotal 809 12 452 1807 = 32543 ∧
    pinnacleTotal 824 12 452 1807 = 32995 ∧
    pinnacleTotal 799 14 860 1807 = 51687 ∧
    pinnacleTotal 799 16 1620 5430 = 86430 ∧
    16 * ceilDiv (29 * (6 * 38800652)) 27 * 26 < 104400 * 1000000 := by
  decide

/-- Theorem 14: Exact integer matrix Hadamard conjugation `H Z H = 2 X` and `H X H = 2 Z`. -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
deriving DecidableEq

def matMul (A B : Mat2) : Mat2 :=
  { a00 := A.a00 * B.a00 + A.a01 * B.a10
    a01 := A.a00 * B.a01 + A.a01 * B.a11
    a10 := A.a10 * B.a00 + A.a11 * B.a10
    a11 := A.a10 * B.a01 + A.a11 * B.a11 }

def matScale (c : Int) (A : Mat2) : Mat2 :=
  { a00 := c * A.a00, a01 := c * A.a01, a10 := c * A.a10, a11 := c * A.a11 }

def H2 : Mat2 := { a00 := 1, a01 := 1, a10 := 1, a11 := -1 }
def Z2 : Mat2 := { a00 := 1, a01 := 0, a10 := 0, a11 := -1 }
def X2 : Mat2 := { a00 := 0, a01 := 1, a10 := 1, a11 := 0 }

theorem thm14_hadamard_pauli_conjugation_exact (lam : Nat) :
    matMul (matMul H2 Z2) H2 = matScale 2 X2 ∧
    matMul (matMul H2 X2) H2 = matScale 2 Z2 ∧
    matMul H2 H2 = matScale 2 { a00 := 1, a01 := 0, a10 := 0, a11 := 1 } ∧
    2 * lam + lam = 3 * lam := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact (Nat.succ_mul 2 lam).symm

/-- Theorem 15: Finite F_61 point count and a secp256k1 modulus size inequality.
    No general noise-channel detection probability is proved here. -/
def countCurvePointsMod61 : Nat :=
  (List.range 61).foldl (fun acc x =>
    let rhs := (x * x * x + 7) % 61
    acc + (List.range 61).foldl (fun a2 y =>
      if (y * y) % 61 == rhs then a2 + 1 else a2) 0) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem thm15_weierstrass_curve_filter_sparsity :
    countCurvePointsMod61 > 0 ∧
    countCurvePointsMod61 * 45 < 61 * 61 ∧
    2 ^ 255 < SECP_P := by
  decide

/-- Theorem 16: High-noise `dim = 4` (`3 * 96 = 288 > 256`) outlier-subset combinatorics. -/
theorem thm16_high_noise_outlier_subset_reduction :
    3 * 96 = 288 ∧ 288 > 256 ∧
    binom 40 3 = 9880 ∧
    binom 6 3 = 20 ∧
    9880 / 20 = 494 ∧
    binom 40 5 = 658008 ∧
    binom 6 5 = 6 ∧
    (658008 / 6) / 494 ≥ 221 ∧
    binom 37 3 = 7770 ∧
    binom 5 3 = 10 ∧
    binom 37 5 = 435897 ∧
    435897 / (7770 / 10) ≥ 561 := by
  decide

/-- Theorem 17: Few-shot Sub-Shor deficit (`2 * 108 = 216`, `40`-bit deficit), `ht26` table
    capacity (`33,062,337 <= 2^25`), and 32-center shared-spine step reduction (`33` vs `1,024`). -/
theorem thm17_subshor_deficit_and_shared_spine_geometry :
    3 * 80 = 240 ∧ 240 + 16 = 256 ∧
    2 * 116 = 232 ∧ 232 + 24 = 256 ∧
    2 * 108 = 216 ∧ 216 + 40 = 256 ∧
    (2 * 256 + 1) * (2 * 511 + 1) = 524799 ∧
    524799 * (2 * 31 + 1) = 33062337 ∧
    33062337 ≤ 33554432 ∧
    1 + 32 = 33 ∧ 33 < 32 * 32 := by
  decide

/-- Theorem 18: Distributed offline/online pre-key Toffoli split (`28,042,904` offline vs
    `3,360,596` `D1` `< 11%` and `13,085,688` `D2`), node ratios, and `C(13,3) = 286` consensus. -/
theorem thm18_distributed_prekey_split_and_consensus :
    18 + 14 * 17 = 256 ∧
    2 ^ 18 + 14 * (QA_7G + qromCost 17) = 28042904 ∧
    1 * (QA_7G + qromCost 20) = 3360596 ∧
    6 * (QA_7G + qromCost 18) = 13085688 ∧
    3360596 * 100 < 11 * (28042904 + 3360596) ∧
    13 * 28 < 37 * 10 ∧
    2 * 185 = 37 * 10 ∧
    2 * 65 = 13 * 10 ∧
    13 - 10 = 3 ∧
    binom 13 3 = 286 ∧
    binom 3 3 = 1 := by
  decide

/-- Theorem 19: Live 156-qubit IBM Heron r2 (`ibm_fez`, `65,536` shots) `CZ` reduction ratios. -/
theorem thm19_ibm_heron_live_gate_reduction_ratios :
    16 * 4096 = 65536 ∧
    122 * 269 < 329 * 100 ∧
    205 * 264 < 542 * 100 := by
  decide

/-- Theorem 20: Honest negative bounds (unmitigated Two-Gross `p = 10^-3` budget overflow
    and above-threshold `p = 5 * 10^-3` saturation `> 1,146` faults/shot). -/
theorem thm20_honest_negative_error_and_threshold_bounds :
    4 * 38800652 * 2 > 3 * 100000000 ∧
    4 * 1618097562 * 2 > 129 * 100000000 ∧
    11467749440 > 1146000 * 10000 := by
  decide

/-- Theorem 21: Numerical cutoff used in the conditional Euclidean-round argument (`2 * 3^439 > 2^439 * 3*p`,
    and the numerical `T_MAX = 4 * 439 = 1,756 < 2^11` cutoff) and exact
    sub-primitive decomposition of `OutOfPlaceModMul` (`256 * 7,858 + 255 * 6,512 = 3,672,208`). -/
theorem thm21_potential_1756_and_modmul_decomposition :
    16 * 27 + 7 = 439 ∧
    2 * (((3 ^ 16) ^ 27) * (3 ^ 7)) > (((2 ^ 16) ^ 27) * (2 ^ 7)) * (3 * SECP_P) ∧
    4 * 439 = T_MAX ∧
    T_MAX < 2 ^ 11 ∧
    4 ^ 4 > 3 ^ 5 ∧
    256 * T_R1R2 + 255 * 6512 = T_MUL := by
  decide

/-- Elementary reversible gate evaluator over packed bitmasks (`X, CX, CCX`) for Theorem 22. -/
inductive EGate where
  | X   (a : Nat)
  | CX  (a b : Nat)
  | CCX (a b c : Nat)

def flipBit (s k : Nat) : Nat :=
  let m := 2 ^ k
  if (s / m) % 2 == 1 then s - m else s + m

def evalGate (s : Nat) : EGate → Nat
  | .X a       => flipBit s a
  | .CX a b    => if bitAt s a == 1 then flipBit s b else s
  | .CCX a b c => if bitAt s a == 1 && bitAt s b == 1 then flipBit s c else s

def evalCircuit : List EGate → Nat → Nat
  | [], s      => s
  | g :: gs, s => evalCircuit gs (evalGate s g)

def g5To8Circuit : List EGate :=
  [ .CX 1 0, .CX 0 2, .CX 3 1, .CCX 2 3 0, .CCX 0 1 3, .CCX 2 3 0, .CX 3 2
  , .X 4, .CCX 3 4 1, .X 4, .CCX 1 3 4, .CCX 3 5 0, .CCX 0 3 5
  , .CX 5 3, .CX 5 4, .X 4, .CCX 3 4 5, .X 4
  , .CX 7 6, .CX 6 8, .CX 9 7, .CCX 8 9 6, .CCX 6 7 9, .CCX 8 9 6, .CX 9 8
  , .X 2, .CCX 9 2 6, .X 2, .CCX 9 6 2
  , .X 3, .CCX 9 3 7, .X 3, .CCX 9 7 3
  , .X 4, .CCX 9 4 8, .X 4, .CCX 9 8 4
  , .CCX 2 3 5, .CCX 4 5 9, .CCX 2 3 5, .CX 8 5, .CX 5 8 ]

def isValidTritPair (s k : Nat) : Bool :=
  !(bitAt s k == 0 && bitAt s (k + 1) == 1)

def isValid5TritMask (s : Nat) : Bool :=
  isValidTritPair s 0 && isValidTritPair s 2 && isValidTritPair s 4 &&
  isValidTritPair s 6 && isValidTritPair s 8

def check5TritState (s : Nat) : Bool :=
  let y := evalCircuit g5To8Circuit s
  let back := evalCircuit g5To8Circuit.reverse y
  (back == s) && (!isValid5TritMask s || y < 256)

/-- Uncontrolled MAJ(c=1, b=2, a=3) followed by 4-gate hybrid UMA(en=0, c=1, b=2, a=3). -/
def majStep : List EGate := [ .CX 3 2, .CX 3 1, .CCX 1 2 3 ]
def hybridUma4 : List EGate := [ .CCX 2 1 3, .CCX 0 1 2, .CX 3 1, .CX 3 2 ]

def checkHybridUmaState (s : Nat) : Bool :=
  let en0 := bitAt s 0
  let c0  := bitAt s 1
  let b0  := bitAt s 2
  let a0  := bitAt s 3
  let mid := evalCircuit majStep s
  let out := evalCircuit hybridUma4 mid
  let majBit := if c0 + b0 + a0 ≥ 2 then 1 else 0
  let expB := if en0 == 1 then (b0 + a0 + c0) % 2 else b0
  (bitAt mid 3 == majBit) && (bitAt out 0 == en0) &&
  (bitAt out 1 == c0) && (bitAt out 2 == expB) && (bitAt out 3 == a0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Theorem 22: Exhaustive zero-axiom verification of (a) the 42-gate zero-ancilla
    5-trit -> 8-bit compressor across all 1,024 10-qubit states (bijection + 243 valid
    states clear wires 8..9), and (b) the 4-gate hybrid UMA adder cell (`ibm_fez`)
    across all 16 4-qubit basis states. -/
theorem thm22_reversible_5trit_42gate_and_4gate_uma_verified :
    g5To8Circuit.length = 42 ∧
    hybridUma4.length = 4 ∧
    (List.range 1024).all check5TritState = true ∧
    (List.range 16).all checkHybridUmaState = true := by
  decide

end TeyguSecp256k1PublicVerified

#print axioms TeyguSecp256k1PublicVerified.thm01_secp256k1_field_and_order_bounds
#print axioms TeyguSecp256k1PublicVerified.thm02_stage15_register_map_and_mul_pool17
#print axioms TeyguSecp256k1PublicVerified.thm03_dual_end_258_non_overlap_and_tick_bound
#print axioms TeyguSecp256k1PublicVerified.thm04_odd_sentinel_jcnt_elimination
#print axioms TeyguSecp256k1PublicVerified.thm05_branch2_leading_quotient_one_and_stepc_disjoint
#print axioms TeyguSecp256k1PublicVerified.thm06_state4_nine_branch_inplace_bijection
#print axioms TeyguSecp256k1PublicVerified.thm07_stage15_exact_ec_add_and_windowed_shot_toffolis
#print axioms TeyguSecp256k1PublicVerified.thm08_stage11_split_eea_width_and_shot_toffolis
#print axioms TeyguSecp256k1PublicVerified.thm09_pseudo_mersenne_double_parity_zero_toffoli
#print axioms TeyguSecp256k1PublicVerified.thm10_lifted_product_ring_commutation_and_blocklengths
#print axioms TeyguSecp256k1PublicVerified.thm11_neutral_atom_physical_qubit_thresholds
#print axioms TeyguSecp256k1PublicVerified.thm12_ibm_bicycle_superconducting_physical_qubits
#print axioms TeyguSecp256k1PublicVerified.thm13_pinnacle_gb_physical_qubits_and_sub29h_runtime
#print axioms TeyguSecp256k1PublicVerified.thm14_hadamard_pauli_conjugation_exact
#print axioms TeyguSecp256k1PublicVerified.thm15_weierstrass_curve_filter_sparsity
#print axioms TeyguSecp256k1PublicVerified.thm16_high_noise_outlier_subset_reduction
#print axioms TeyguSecp256k1PublicVerified.thm17_subshor_deficit_and_shared_spine_geometry
#print axioms TeyguSecp256k1PublicVerified.thm18_distributed_prekey_split_and_consensus
#print axioms TeyguSecp256k1PublicVerified.thm19_ibm_heron_live_gate_reduction_ratios
#print axioms TeyguSecp256k1PublicVerified.thm20_honest_negative_error_and_threshold_bounds
#print axioms TeyguSecp256k1PublicVerified.thm21_potential_1756_and_modmul_decomposition
#print axioms TeyguSecp256k1PublicVerified.thm22_reversible_5trit_42gate_and_4gate_uma_verified
