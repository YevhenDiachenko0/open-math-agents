import OMAReductions.R_oeis_a235919_R1


namespace OMA.P_oeis_a235919_R1_H1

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

/-- The first 673 primes. -/
def PT : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021]

theorem PT_walk : walk SP0 5071 0 0 0 PT = true := by decide +kernel

theorem PT_lt : ∀ t ∈ PT, t < 6400 := by decide +kernel

theorem PT_len : PT.length = 673 := by decide +kernel

theorem nth_PT (i : ℕ) (hi : i < 673) : Nat.nth Nat.Prime i = PT.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [PT_len]; exact hi)]
  simpa using walk_ok SP0 6400 td0 5071 0 0 0 PT PT_walk (by simp) PT_lt i (by rw [PT_len]; exact hi)

/-- Witnesses `k` for `n = 25, ..., 500`. -/
def W : List ℕ := [12, 5, 12, 12, 4, 6, 2, 1, 5, 19, 19, 6, 4, 3, 10, 12, 5, 3, 6, 11, 10, 5, 5, 3, 9, 9, 14, 17, 8, 4, 3, 3, 9, 26, 3, 2, 11, 10, 1, 8, 7, 5, 6, 10, 4, 4, 14, 7, 3, 13, 3, 3, 8, 8, 16, 5, 3, 6, 9, 1, 9, 8, 3, 10, 2, 5, 9, 8, 3, 3, 4, 7, 9, 8, 4, 8, 11, 37, 6, 5, 5, 5, 17, 4, 3, 11, 7, 7, 7, 6, 5, 4, 9, 2, 1, 6, 4, 6, 9, 12, 2, 15, 5, 6, 5, 6, 43, 6, 5, 4, 9, 19, 5, 3, 4, 14, 5, 12, 10, 4, 13, 8, 7, 4, 3, 4, 3, 4, 12, 19, 5, 4, 10, 36, 1, 4, 15, 9, 7, 8, 5, 2, 1, 12, 14, 10, 15, 4, 17, 24, 7, 2, 28, 2, 2, 6, 10, 10, 6, 4, 3, 4, 7, 8, 2, 5, 5, 6, 3, 4, 15, 7, 5, 98, 13, 6, 6, 2, 5, 6, 15, 10, 5, 7, 5, 3, 11, 20, 12, 4, 6, 116, 7, 8, 3, 4, 14, 2, 11, 5, 3, 4, 17, 10, 3, 6, 3, 4, 9, 9, 3, 5, 3, 4, 14, 3, 15, 6, 15, 6, 5, 17, 9, 2, 5, 10, 42, 116, 5, 25, 3, 4, 11, 14, 4, 4, 30, 14, 8, 8, 46, 2, 15, 10, 9, 4, 3, 47, 3, 4, 11, 2, 2, 5, 1, 8, 41, 14, 7, 11, 15, 6, 8, 62, 9, 5, 5, 34, 3, 6, 9, 11, 9, 18, 26, 14, 5, 2, 6, 10, 2, 16, 13, 10, 5, 62, 11, 6, 5, 14, 5, 12, 3, 6, 3, 5, 9, 14, 2, 4, 3, 8, 1, 4, 7, 2, 7, 2, 10, 10, 12, 14, 9, 10, 20, 3, 11, 6, 6, 4, 9, 4, 30, 8, 7, 9, 3, 10, 7, 2, 5, 2, 18, 44, 9, 6, 4, 10, 15, 14, 27, 6, 102, 6, 9, 8, 5, 21, 31, 38, 5, 2, 5, 18, 37, 14, 9, 4, 9, 10, 7, 14, 18, 4, 26, 4, 11, 8, 29, 6, 43, 6, 3, 34, 9, 8, 5, 2, 18, 34, 3, 2, 14, 18, 7, 14, 38, 4, 29, 8, 37, 8, 3, 11, 9, 4, 7, 6, 12, 6, 21, 6, 3, 14, 9, 2, 6, 6, 36, 22, 48, 26, 5, 8, 18, 6, 23, 2, 5, 12, 16, 4, 19, 6, 5, 10, 74, 4, 18, 6, 5, 12, 23, 26, 9, 42, 5, 9, 27, 14, 10, 26, 5, 12, 10, 18, 9, 32, 5, 19, 5, 14, 3, 7, 11, 4, 16, 6, 18, 4, 11, 11, 1, 8, 48, 34, 18, 30, 8, 2, 37, 13, 8, 8, 46, 18]

theorem PT_getD_lt (i : ℕ) : PT.getD i 0 < 6400 := by
  by_cases hi : i < PT.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact PT_lt _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    norm_num

def chk (n k : ℕ) : Bool :=
  0 < k && k < n - 2 && 0 < (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) && (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ≤ 673 && (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ^ 2 < 462400 &&
    td SPb (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) && td SPb (PT.getD ((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) - 1) 0 - (PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) + 1) && td SPb (((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) ^ 2 - 1) / 4 - PT.getD ((PT.getD (k - 1) 0 + Nat.totient (n - k) / 2) - 1) 0)

def chk0 : ∀ i < 20, chk (25 + i) (W.getD (0 + i) 0) = true := by decide +kernel

def chk1 : ∀ i < 20, chk (45 + i) (W.getD (20 + i) 0) = true := by decide +kernel

def chk2 : ∀ i < 20, chk (65 + i) (W.getD (40 + i) 0) = true := by decide +kernel

def chk3 : ∀ i < 20, chk (85 + i) (W.getD (60 + i) 0) = true := by decide +kernel

def chk4 : ∀ i < 20, chk (105 + i) (W.getD (80 + i) 0) = true := by decide +kernel

def chk5 : ∀ i < 20, chk (125 + i) (W.getD (100 + i) 0) = true := by decide +kernel

def chk6 : ∀ i < 20, chk (145 + i) (W.getD (120 + i) 0) = true := by decide +kernel

def chk7 : ∀ i < 20, chk (165 + i) (W.getD (140 + i) 0) = true := by decide +kernel

def chk8 : ∀ i < 20, chk (185 + i) (W.getD (160 + i) 0) = true := by decide +kernel

def chk9 : ∀ i < 20, chk (205 + i) (W.getD (180 + i) 0) = true := by decide +kernel

def chk10 : ∀ i < 20, chk (225 + i) (W.getD (200 + i) 0) = true := by decide +kernel

def chk11 : ∀ i < 20, chk (245 + i) (W.getD (220 + i) 0) = true := by decide +kernel

def chk12 : ∀ i < 20, chk (265 + i) (W.getD (240 + i) 0) = true := by decide +kernel

def chk13 : ∀ i < 20, chk (285 + i) (W.getD (260 + i) 0) = true := by decide +kernel

def chk14 : ∀ i < 20, chk (305 + i) (W.getD (280 + i) 0) = true := by decide +kernel

def chk15 : ∀ i < 20, chk (325 + i) (W.getD (300 + i) 0) = true := by decide +kernel

def chk16 : ∀ i < 20, chk (345 + i) (W.getD (320 + i) 0) = true := by decide +kernel

def chk17 : ∀ i < 20, chk (365 + i) (W.getD (340 + i) 0) = true := by decide +kernel

def chk18 : ∀ i < 20, chk (385 + i) (W.getD (360 + i) 0) = true := by decide +kernel

def chk19 : ∀ i < 20, chk (405 + i) (W.getD (380 + i) 0) = true := by decide +kernel

def chk20 : ∀ i < 20, chk (425 + i) (W.getD (400 + i) 0) = true := by decide +kernel

def chk21 : ∀ i < 20, chk (445 + i) (W.getD (420 + i) 0) = true := by decide +kernel

def chk22 : ∀ i < 20, chk (465 + i) (W.getD (440 + i) 0) = true := by decide +kernel

def chk23 : ∀ i < 16, chk (485 + i) (W.getD (460 + i) 0) = true := by decide +kernel

theorem chk_all (n : ℕ) (h1 : 25 ≤ n) (h2 : n ≤ 500) : chk n (W.getD (n - 25) 0) = true := by
  have hc : (n - 25) / 20 < 24 := by omega
  generalize hK : (n - 25) / 20 = c at hc
  interval_cases c
  · have := chk0 (n - 25) (by omega)
    rwa [show 25 + (n - 25) = n by omega, show 0 + (n - 25) = n - 25 by omega] at this
  · have := chk1 (n - 45) (by omega)
    rwa [show 45 + (n - 45) = n by omega, show 20 + (n - 45) = n - 25 by omega] at this
  · have := chk2 (n - 65) (by omega)
    rwa [show 65 + (n - 65) = n by omega, show 40 + (n - 65) = n - 25 by omega] at this
  · have := chk3 (n - 85) (by omega)
    rwa [show 85 + (n - 85) = n by omega, show 60 + (n - 85) = n - 25 by omega] at this
  · have := chk4 (n - 105) (by omega)
    rwa [show 105 + (n - 105) = n by omega, show 80 + (n - 105) = n - 25 by omega] at this
  · have := chk5 (n - 125) (by omega)
    rwa [show 125 + (n - 125) = n by omega, show 100 + (n - 125) = n - 25 by omega] at this
  · have := chk6 (n - 145) (by omega)
    rwa [show 145 + (n - 145) = n by omega, show 120 + (n - 145) = n - 25 by omega] at this
  · have := chk7 (n - 165) (by omega)
    rwa [show 165 + (n - 165) = n by omega, show 140 + (n - 165) = n - 25 by omega] at this
  · have := chk8 (n - 185) (by omega)
    rwa [show 185 + (n - 185) = n by omega, show 160 + (n - 185) = n - 25 by omega] at this
  · have := chk9 (n - 205) (by omega)
    rwa [show 205 + (n - 205) = n by omega, show 180 + (n - 205) = n - 25 by omega] at this
  · have := chk10 (n - 225) (by omega)
    rwa [show 225 + (n - 225) = n by omega, show 200 + (n - 225) = n - 25 by omega] at this
  · have := chk11 (n - 245) (by omega)
    rwa [show 245 + (n - 245) = n by omega, show 220 + (n - 245) = n - 25 by omega] at this
  · have := chk12 (n - 265) (by omega)
    rwa [show 265 + (n - 265) = n by omega, show 240 + (n - 265) = n - 25 by omega] at this
  · have := chk13 (n - 285) (by omega)
    rwa [show 285 + (n - 285) = n by omega, show 260 + (n - 285) = n - 25 by omega] at this
  · have := chk14 (n - 305) (by omega)
    rwa [show 305 + (n - 305) = n by omega, show 280 + (n - 305) = n - 25 by omega] at this
  · have := chk15 (n - 325) (by omega)
    rwa [show 325 + (n - 325) = n by omega, show 300 + (n - 325) = n - 25 by omega] at this
  · have := chk16 (n - 345) (by omega)
    rwa [show 345 + (n - 345) = n by omega, show 320 + (n - 345) = n - 25 by omega] at this
  · have := chk17 (n - 365) (by omega)
    rwa [show 365 + (n - 365) = n by omega, show 340 + (n - 365) = n - 25 by omega] at this
  · have := chk18 (n - 385) (by omega)
    rwa [show 385 + (n - 385) = n by omega, show 360 + (n - 385) = n - 25 by omega] at this
  · have := chk19 (n - 405) (by omega)
    rwa [show 405 + (n - 405) = n by omega, show 380 + (n - 405) = n - 25 by omega] at this
  · have := chk20 (n - 425) (by omega)
    rwa [show 425 + (n - 425) = n by omega, show 400 + (n - 425) = n - 25 by omega] at this
  · have := chk21 (n - 445) (by omega)
    rwa [show 445 + (n - 445) = n by omega, show 420 + (n - 445) = n - 25 by omega] at this
  · have := chk22 (n - 465) (by omega)
    rwa [show 465 + (n - 465) = n by omega, show 440 + (n - 465) = n - 25 by omega] at this
  · have := chk23 (n - 485) (by omega)
    rwa [show 485 + (n - 485) = n by omega, show 460 + (n - 485) = n - 25 by omega] at this

end OMA.P_oeis_a235919_R1_H1

theorem OMA.solution : OMA.R_oeis_a235919_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a235919_R1_H1.chk_all n (by omega) h2
  generalize OMA.P_oeis_a235919_R1_H1.W.getD (n - 25) 0 = k at h
  simp only [OMA.P_oeis_a235919_R1_H1.chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk0, hkn⟩, hp0⟩, hp⟩, hb⟩, hp1⟩, hp2⟩, hp3⟩ := h
  have e1 := OMA.P_oeis_a235919_R1_H1.nth_PT (k - 1) (by omega)
  refine ⟨k, _, hk0, hkn, rfl, ?_, ?_, ?_⟩
  · rw [e1]
    exact OMA.P_oeis_a235919_R1_H1.tdb_prime _ (by omega) hp1
  · rw [e1, OMA.P_oeis_a235919_R1_H1.nth_PT _ (by omega)]
    have hb2 := OMA.P_oeis_a235919_R1_H1.PT_getD_lt
      (OMA.P_oeis_a235919_R1_H1.PT.getD (k - 1) 0 + (n - k).totient / 2 - 1)
    exact OMA.P_oeis_a235919_R1_H1.tdb_prime _ (by omega) hp2
  · rw [e1, OMA.P_oeis_a235919_R1_H1.nth_PT _ (by omega)]
    exact OMA.P_oeis_a235919_R1_H1.tdb_prime _ (by omega) hp3
