import OMAReductions.R_oeis_a235917_R1


namespace OMA.P_oeis_a235917_R1_H1

/-- Trial division of `m` by the members of `S` up to `√m`. -/
def td (S : List ℕ) (m : ℕ) : Bool := 2 ≤ m && S.all (fun d => m < d * d || m % d != 0)

theorem td_prime (S : List ℕ) (B : ℕ) (hS : ∀ d, d < B → d.Prime → d ∈ S) (m : ℕ)
    (hm : m < B * B) (h : td S m = true) : m.Prime := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt : m.minFac < B := by
    by_contra hc
    have : B * B ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases hall _ (hS _ hlt hp) with h | h
  · rw [sq] at hsq; omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

theorem prime_td (S : List ℕ) (hS : ∀ d ∈ S, d.Prime) (m : ℕ) (hm : m.Prime) : td S m = true := by
  simp only [td, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨hm.two_le, fun d hd => ?_⟩
  by_cases h : m < d * d
  · exact Or.inl h
  · right
    intro hmod
    have hd2 := (hS d hd).two_le
    rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · omega
    · subst h1
      have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd2
      omega

/-- Walk upwards from `v`, keeping `c = count Prime v`; the targets `t :: ts` are to be the
primes with indices `j, j + 1, ...`. -/
def walk (S : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | _ + 1, _, _, _, [] => true
  | f + 1, v, c, j, t :: ts =>
    if v = t then (c == j && td S v && walk S f (v + 1) (c + 1) (j + 1) ts)
    else if v < t then walk S f (v + 1) (c + if td S v then 1 else 0) j (t :: ts)
    else false

theorem walk_ok (S : List ℕ) (V : ℕ) (hS : ∀ x, x < V → (td S x = true ↔ x.Prime)) :
    ∀ f v c j ts, walk S f v c j ts = true → c = Nat.count Nat.Prime v → (∀ t ∈ ts, t < V) →
      ∀ i (hi : i < ts.length), Nat.nth Nat.Prime (j + i) = ts[i] := by
  intro f
  induction f with
  | zero => intro v c j ts h; simp [walk] at h
  | succ f ih =>
    intro v c j ts h hc hV i hi
    cases ts with
    | nil => simp at hi
    | cons t ts =>
      have htV : t < V := hV t (by simp)
      simp only [walk] at h
      by_cases h1 : v = t
      · rw [if_pos h1] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hcj, htd⟩, hw⟩ := h
        subst h1
        have hp : v.Prime := (hS v htV).mp htd
        cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [← hcj, hc, Nat.nth_count hp]
        | succ i =>
          have := ih (v + 1) (c + 1) (j + 1) ts hw (by rw [Nat.count_succ, if_pos hp, hc])
            (fun t ht => hV t (List.mem_cons_of_mem _ ht)) i (by simp at hi; omega)
          rw [List.getElem_cons_succ, ← this]
          congr 1
          omega
      · rw [if_neg h1] at h
        by_cases h2 : v < t
        · rw [if_pos h2] at h
          have hvV : v < V := lt_trans h2 htV
          apply ih (v + 1) _ j (t :: ts) h _ hV i hi
          rw [Nat.count_succ, hc]
          by_cases hp : v.Prime
          · rw [if_pos hp, if_pos ((hS v hvV).mpr hp)]
          · rw [if_neg hp, if_neg (fun h => hp ((hS v hvV).mp h))]
        · rw [if_neg h2] at h
          exact absurd h Bool.false_ne_true

def SP0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

theorem SP0_complete : ∀ d, d < 80 → d.Prime → d ∈ SP0 := by decide +kernel

theorem SP0_prime : ∀ d ∈ SP0, d.Prime := by decide +kernel

theorem td0 (x : ℕ) (hx : x < 6400) : td SP0 x = true ↔ x.Prime :=
  ⟨td_prime SP0 80 SP0_complete x (by omega), prime_td SP0 SP0_prime x⟩

/-- The primes below 680. -/
def SPb : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677]

theorem SPb_eq : SPb = (List.range 680).filter (td SP0) := by decide +kernel

theorem SPb_complete : ∀ d, d < 680 → d.Prime → d ∈ SPb := fun d hd hp => by
  rw [SPb_eq]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, (td0 d (by omega)).mpr hp⟩

theorem tdb_prime (x : ℕ) (hx : x < 462400) (h : td SPb x = true) : x.Prime :=
  td_prime SPb 680 SPb_complete x (by omega) h

/-- The first 659 primes. -/
def PT : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933]

theorem PT_walk : walk SP0 4983 0 0 0 PT = true := by decide +kernel

theorem PT_lt : ∀ t ∈ PT, t < 6400 := by decide +kernel

theorem PT_len : PT.length = 659 := by decide +kernel

theorem nth_PT (i : ℕ) (hi : i < 659) : Nat.nth Nat.Prime i = PT.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [PT_len]; exact hi)]
  simpa using walk_ok SP0 6400 td0 4983 0 0 0 PT PT_walk (by simp) PT_lt i (by rw [PT_len]; exact hi)

/-- Witnesses `k` for `n = 15, ..., 500`. -/
def W : List ℕ := [3, 3, 2, 2, 2, 1, 13, 2, 1, 3, 4, 2, 2, 1, 3, 4, 3, 2, 12, 2, 2, 2, 3, 12, 1, 4, 33, 2, 3, 18, 3, 2, 1, 6, 4, 2, 3, 2, 2, 12, 1, 4, 17, 17, 23, 4, 3, 2, 3, 9, 5, 2, 6, 2, 16, 2, 19, 17, 8, 4, 18, 4, 4, 17, 14, 20, 11, 2, 6, 1, 21, 57, 14, 4, 11, 5, 9, 17, 28, 4, 4, 20, 9, 2, 4, 15, 11, 11, 15, 2, 6, 11, 16, 7, 9, 13, 12, 8, 7, 27, 4, 17, 17, 5, 9, 8, 4, 2, 21, 9, 2, 14, 8, 6, 32, 6, 14, 1, 5, 12, 10, 12, 92, 8, 4, 28, 5, 5, 15, 14, 119, 11, 4, 8, 14, 4, 8, 4, 10, 14, 14, 4, 11, 14, 9, 6, 8, 14, 11, 8, 5, 2, 1, 16, 41, 14, 12, 28, 16, 5, 5, 8, 6, 2, 4, 26, 22, 14, 8, 12, 15, 4, 4, 8, 4, 31, 8, 6, 9, 4, 6, 14, 5, 12, 34, 39, 11, 2, 8, 6, 11, 11, 6, 12, 5, 12, 15, 10, 6, 54, 17, 8, 23, 8, 11, 4, 8, 2, 4, 6, 48, 4, 11, 21, 4, 14, 5, 4, 11, 22, 4, 14, 5, 4, 9, 32, 9, 14, 27, 16, 5, 8, 11, 2, 11, 16, 13, 4, 4, 10, 15, 4, 2, 2, 2, 10, 23, 5, 1, 3, 40, 2, 20, 8, 39, 12, 11, 6, 13, 4, 19, 15, 4, 42, 5, 7, 11, 24, 23, 14, 9, 16, 40, 8, 4, 4, 11, 7, 13, 8, 5, 8, 27, 30, 9, 4, 3, 2, 7, 3, 14, 12, 6, 4, 15, 5, 7, 4, 17, 4, 19, 8, 11, 8, 4, 8, 5, 2, 11, 28, 13, 34, 33, 6, 23, 6, 9, 2, 8, 18, 23, 4, 43, 11, 19, 22, 32, 2, 5, 8, 17, 36, 11, 6, 13, 15, 10, 3, 5, 4, 2, 18, 9, 8, 14, 10, 12, 11, 28, 26, 11, 17, 30, 8, 17, 4, 11, 22, 13, 4, 13, 4, 7, 27, 37, 8, 17, 10, 23, 6, 70, 2, 7, 22, 19, 3, 15, 20, 6, 22, 3, 7, 17, 8, 19, 4, 11, 14, 13, 8, 43, 10, 15, 6, 3, 2, 9, 40, 23, 9, 11, 20, 17, 22, 20, 6, 15, 10, 9, 12, 14, 22, 19, 8, 26, 14, 11, 30, 3, 8, 21, 4, 8, 11, 7, 7, 29, 4, 8, 3, 7, 17, 13, 4, 17, 13, 7, 32, 39, 4, 17, 14, 17, 8, 30, 4, 17, 14, 7, 1, 7, 4, 38, 32, 28, 8, 19, 4, 17, 14, 7, 23, 24, 19, 5, 9, 9, 2, 19, 22, 17, 9, 5, 7, 34, 16, 16, 18, 3, 10, 30, 8, 39, 15, 19, 5]

def chk (n k : ℕ) : Bool :=
  0 < k && k < n - 2 && 0 < (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) && (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ≤ 659 && (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ^ 2 < 462400 &&
    td SPb (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) && td SPb ((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ^ 2 - 1 - PT.getD ((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) - 1) 0) && td SPb (((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ^ 2 - 1) / 2 - PT.getD ((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) - 1) 0)

def chk0 : ∀ i < 20, chk (15 + i) (W.getD (0 + i) 0) = true := by decide +kernel

def chk1 : ∀ i < 20, chk (35 + i) (W.getD (20 + i) 0) = true := by decide +kernel

def chk2 : ∀ i < 20, chk (55 + i) (W.getD (40 + i) 0) = true := by decide +kernel

def chk3 : ∀ i < 20, chk (75 + i) (W.getD (60 + i) 0) = true := by decide +kernel

def chk4 : ∀ i < 20, chk (95 + i) (W.getD (80 + i) 0) = true := by decide +kernel

def chk5 : ∀ i < 20, chk (115 + i) (W.getD (100 + i) 0) = true := by decide +kernel

def chk6 : ∀ i < 20, chk (135 + i) (W.getD (120 + i) 0) = true := by decide +kernel

def chk7 : ∀ i < 20, chk (155 + i) (W.getD (140 + i) 0) = true := by decide +kernel

def chk8 : ∀ i < 20, chk (175 + i) (W.getD (160 + i) 0) = true := by decide +kernel

def chk9 : ∀ i < 20, chk (195 + i) (W.getD (180 + i) 0) = true := by decide +kernel

def chk10 : ∀ i < 20, chk (215 + i) (W.getD (200 + i) 0) = true := by decide +kernel

def chk11 : ∀ i < 20, chk (235 + i) (W.getD (220 + i) 0) = true := by decide +kernel

def chk12 : ∀ i < 20, chk (255 + i) (W.getD (240 + i) 0) = true := by decide +kernel

def chk13 : ∀ i < 20, chk (275 + i) (W.getD (260 + i) 0) = true := by decide +kernel

def chk14 : ∀ i < 20, chk (295 + i) (W.getD (280 + i) 0) = true := by decide +kernel

def chk15 : ∀ i < 20, chk (315 + i) (W.getD (300 + i) 0) = true := by decide +kernel

def chk16 : ∀ i < 20, chk (335 + i) (W.getD (320 + i) 0) = true := by decide +kernel

def chk17 : ∀ i < 20, chk (355 + i) (W.getD (340 + i) 0) = true := by decide +kernel

def chk18 : ∀ i < 20, chk (375 + i) (W.getD (360 + i) 0) = true := by decide +kernel

def chk19 : ∀ i < 20, chk (395 + i) (W.getD (380 + i) 0) = true := by decide +kernel

def chk20 : ∀ i < 20, chk (415 + i) (W.getD (400 + i) 0) = true := by decide +kernel

def chk21 : ∀ i < 20, chk (435 + i) (W.getD (420 + i) 0) = true := by decide +kernel

def chk22 : ∀ i < 20, chk (455 + i) (W.getD (440 + i) 0) = true := by decide +kernel

def chk23 : ∀ i < 20, chk (475 + i) (W.getD (460 + i) 0) = true := by decide +kernel

def chk24 : ∀ i < 6, chk (495 + i) (W.getD (480 + i) 0) = true := by decide +kernel

theorem chk_all (n : ℕ) (h1 : 15 ≤ n) (h2 : n ≤ 500) : chk n (W.getD (n - 15) 0) = true := by
  have hc : (n - 15) / 20 < 25 := by omega
  generalize hK : (n - 15) / 20 = c at hc
  interval_cases c
  · have := chk0 (n - 15) (by omega)
    rwa [show 15 + (n - 15) = n by omega, show 0 + (n - 15) = n - 15 by omega] at this
  · have := chk1 (n - 35) (by omega)
    rwa [show 35 + (n - 35) = n by omega, show 20 + (n - 35) = n - 15 by omega] at this
  · have := chk2 (n - 55) (by omega)
    rwa [show 55 + (n - 55) = n by omega, show 40 + (n - 55) = n - 15 by omega] at this
  · have := chk3 (n - 75) (by omega)
    rwa [show 75 + (n - 75) = n by omega, show 60 + (n - 75) = n - 15 by omega] at this
  · have := chk4 (n - 95) (by omega)
    rwa [show 95 + (n - 95) = n by omega, show 80 + (n - 95) = n - 15 by omega] at this
  · have := chk5 (n - 115) (by omega)
    rwa [show 115 + (n - 115) = n by omega, show 100 + (n - 115) = n - 15 by omega] at this
  · have := chk6 (n - 135) (by omega)
    rwa [show 135 + (n - 135) = n by omega, show 120 + (n - 135) = n - 15 by omega] at this
  · have := chk7 (n - 155) (by omega)
    rwa [show 155 + (n - 155) = n by omega, show 140 + (n - 155) = n - 15 by omega] at this
  · have := chk8 (n - 175) (by omega)
    rwa [show 175 + (n - 175) = n by omega, show 160 + (n - 175) = n - 15 by omega] at this
  · have := chk9 (n - 195) (by omega)
    rwa [show 195 + (n - 195) = n by omega, show 180 + (n - 195) = n - 15 by omega] at this
  · have := chk10 (n - 215) (by omega)
    rwa [show 215 + (n - 215) = n by omega, show 200 + (n - 215) = n - 15 by omega] at this
  · have := chk11 (n - 235) (by omega)
    rwa [show 235 + (n - 235) = n by omega, show 220 + (n - 235) = n - 15 by omega] at this
  · have := chk12 (n - 255) (by omega)
    rwa [show 255 + (n - 255) = n by omega, show 240 + (n - 255) = n - 15 by omega] at this
  · have := chk13 (n - 275) (by omega)
    rwa [show 275 + (n - 275) = n by omega, show 260 + (n - 275) = n - 15 by omega] at this
  · have := chk14 (n - 295) (by omega)
    rwa [show 295 + (n - 295) = n by omega, show 280 + (n - 295) = n - 15 by omega] at this
  · have := chk15 (n - 315) (by omega)
    rwa [show 315 + (n - 315) = n by omega, show 300 + (n - 315) = n - 15 by omega] at this
  · have := chk16 (n - 335) (by omega)
    rwa [show 335 + (n - 335) = n by omega, show 320 + (n - 335) = n - 15 by omega] at this
  · have := chk17 (n - 355) (by omega)
    rwa [show 355 + (n - 355) = n by omega, show 340 + (n - 355) = n - 15 by omega] at this
  · have := chk18 (n - 375) (by omega)
    rwa [show 375 + (n - 375) = n by omega, show 360 + (n - 375) = n - 15 by omega] at this
  · have := chk19 (n - 395) (by omega)
    rwa [show 395 + (n - 395) = n by omega, show 380 + (n - 395) = n - 15 by omega] at this
  · have := chk20 (n - 415) (by omega)
    rwa [show 415 + (n - 415) = n by omega, show 400 + (n - 415) = n - 15 by omega] at this
  · have := chk21 (n - 435) (by omega)
    rwa [show 435 + (n - 435) = n by omega, show 420 + (n - 435) = n - 15 by omega] at this
  · have := chk22 (n - 455) (by omega)
    rwa [show 455 + (n - 455) = n by omega, show 440 + (n - 455) = n - 15 by omega] at this
  · have := chk23 (n - 475) (by omega)
    rwa [show 475 + (n - 475) = n by omega, show 460 + (n - 475) = n - 15 by omega] at this
  · have := chk24 (n - 495) (by omega)
    rwa [show 495 + (n - 495) = n by omega, show 480 + (n - 495) = n - 15 by omega] at this

end OMA.P_oeis_a235917_R1_H1

theorem OMA.solution : OMA.R_oeis_a235917_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a235917_R1_H1.chk_all n (by omega) h2
  generalize OMA.P_oeis_a235917_R1_H1.W.getD (n - 15) 0 = k at h
  simp only [OMA.P_oeis_a235917_R1_H1.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hp0⟩, hp⟩, hb⟩, hp1⟩, hp2⟩, hp3⟩ := h
  have e1 := OMA.P_oeis_a235917_R1_H1.nth_PT (k - 1) (by omega)
  refine ⟨k, _, hk0, hkn, rfl, ?_, ?_, ?_⟩
  · rw [e1]
    exact OMA.P_oeis_a235917_R1_H1.tdb_prime _ (by omega) hp1
  · rw [e1, OMA.P_oeis_a235917_R1_H1.nth_PT _ (by omega)]
    exact OMA.P_oeis_a235917_R1_H1.tdb_prime _ (by omega) hp2
  · rw [e1, OMA.P_oeis_a235917_R1_H1.nth_PT _ (by omega)]
    exact OMA.P_oeis_a235917_R1_H1.tdb_prime _ (by omega) hp3
