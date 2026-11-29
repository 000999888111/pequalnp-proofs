import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2191

theorem le_foldl_ite (c : Nat → Prop) [DecidablePred c] (g : Nat → Nat) (x : Nat) :
    ∀ (l : List Nat) (b : Nat),
      x ≤ l.foldl (fun best k => if c k then min best (g k) else best) b ↔
        (x ≤ b ∧ ∀ k ∈ l, c k → x ≤ g k)
  | [], b => by simp
  | a :: l, b => by
    rw [List.foldl_cons, le_foldl_ite c g x l]
    by_cases hc : c a
    · rw [ite_cond_eq_true _ _ (eq_true hc), le_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        intro k hk hck
        rcases List.mem_cons.1 hk with rfl | hk
        · exact h2
        · exact h3 k hk hck
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 a (List.mem_cons.2 (Or.inl rfl)) hc⟩,
          fun k hk hck => h3 k (List.mem_cons_of_mem a hk) hck⟩
    · rw [ite_cond_eq_false _ _ (eq_false hc)]
      constructor
      · rintro ⟨h1, h3⟩
        refine ⟨h1, ?_⟩
        intro k hk hck
        rcases List.mem_cons.1 hk with rfl | hk
        · exact absurd hck hc
        · exact h3 k hk hck
      · rintro ⟨h1, h3⟩
        exact ⟨h1, fun k hk hck => h3 k (List.mem_cons_of_mem a hk) hck⟩

theorem le_foldl_min (g : Nat → Nat) (x : Nat) :
    ∀ (l : List Nat) (b : Nat),
      x ≤ l.foldl (fun best k => min best (g k)) b ↔ (x ≤ b ∧ ∀ k ∈ l, x ≤ g k)
  | [], b => by simp
  | a :: l, b => by
    rw [List.foldl_cons, le_foldl_min g x l, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun k hk => ?_⟩
      rcases List.mem_cons.1 hk with rfl | hk
      · exact h2
      · exact h3 k hk
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3 a (List.mem_cons.2 (Or.inl rfl))⟩, fun k hk => h3 k (List.mem_cons_of_mem a hk)⟩

theorem divmod (h q b : Nat) (hh : 0 < h) (hb : b < h) : (q*h+b)/h = q ∧ (q*h+b)%h = b := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right b q hh, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem decomp (p h : Nat) (hh : 0 < h) : ∃ q r, p = q*h + r ∧ r < h ∧ p/h = q ∧ p%h = r :=
  ⟨p/h, p%h, by rw [Nat.mul_comm]; exact (Nat.div_add_mod p h).symm, Nat.mod_lt _ hh, rfl, rfl⟩

def Mf (K : Nat → Nat → Nat → Nat) (t s : Nat) : Nat :=
  (List.range (s+1)).foldl (fun best i => min best (i+2+K t (i+2) s)) (2+K t 2 s)

theorem le_Mf (K : Nat → Nat → Nat → Nat) (t s x : Nat) :
    x ≤ Mf K t s ↔ ∀ j, 2 ≤ j → j ≤ s+2 → x ≤ j + K t j s := by
  refine (le_foldl_min (fun i => i+2+K t (i+2) s) x (List.range (s+1)) (2+K t 2 s)).trans ?_
  constructor
  · rintro ⟨h1, h2⟩ j hj1 hj2
    have h3 := h2 (j-2) (List.mem_range.2 (by omega))
    have e : j - 2 + 2 = j := by omega
    rw [e] at h3
    exact h3
  · intro H
    exact ⟨H 2 (Nat.le_refl 2) (by omega),
      fun i hi => H (i+2) (by omega) (by have := List.mem_range.1 hi; omega)⟩

def DecAll : Type := ∀ P : Prop, Decidable P

variable (dec : DecAll)

def tm (prev : Nat → Nat → Nat) (h u p k : Nat) : Nat :=
  (k*(p/h)+(k+p % h-h)) + prev k (h+u+(k*(p/h)+(k+p % h-h))-(k+p))

def body (prev : Nat → Nat → Nat) (h u p : Nat) : Nat :=
  (List.range h).foldl (fun best k =>
    @ite _ (2 ≤ k ∧ h-p ≤ k) (dec _)
      (let T := k*(p/h)+(k+p % h-h)
      min best (T + prev k (h+u+T-(k+p))))
      best) (p+prev h u)

def step (prev : Nat → Nat → Nat) (h u : Nat) : Nat :=
  (@Finset.filter _ (fun p => p-p/h+1 ≤ h+u) (fun _ => dec _) (Finset.range (h+2*u+1))).sup (body dec prev h u)

theorem le_body (prev : Nat → Nat → Nat) (h u p x : Nat) :
    x ≤ body dec prev h u p ↔
      (x ≤ p + prev h u ∧ ∀ k, k < h → 2 ≤ k → h - p ≤ k → x ≤ tm prev h u p k) := by
  refine (@le_foldl_ite (fun k => 2 ≤ k ∧ h - p ≤ k) (fun k => dec _) (fun k => tm prev h u p k) x
    (List.range h) (p + prev h u)).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hk h2k hpk => h2 k (List.mem_range.2 hk) ⟨h2k, hpk⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hk hc => h2 k (List.mem_range.1 hk) hc.1 hc.2⟩

theorem body_le_p (prev : Nat → Nat → Nat) (h u p : Nat) : body dec prev h u p ≤ p + prev h u :=
  ((le_body dec prev h u p _).1 (Nat.le_refl _)).1

theorem body_le_tm (prev : Nat → Nat → Nat) (h u p k : Nat) (hk : k < h) (h2 : 2 ≤ k)
    (hp : h - p ≤ k) : body dec prev h u p ≤ tm prev h u p k :=
  ((le_body dec prev h u p _).1 (Nat.le_refl _)).2 k hk h2 hp

theorem le_step (prev : Nat → Nat → Nat) (h u p : Nat) (hp1 : p < h+2*u+1)
    (hp2 : p - p/h+1 ≤ h+u) : body dec prev h u p ≤ step dec prev h u :=
  Finset.le_sup (f := body dec prev h u) ((@Finset.mem_filter _ (fun p => p-p/h+1 ≤ h+u) (fun _ => dec _) _ _).2 ⟨Finset.mem_range.2 hp1, hp2⟩)

theorem step_le (prev : Nat → Nat → Nat) (h u y : Nat)
    (H : ∀ p, p < h+2*u+1 → p - p/h+1 ≤ h+u → body dec prev h u p ≤ y) : step dec prev h u ≤ y :=
  Finset.sup_le (fun p hp => by
    rcases (@Finset.mem_filter _ (fun p => p-p/h+1 ≤ h+u) (fun _ => dec _) _ _).1 hp with ⟨h1, h2⟩
    exact H p (Finset.mem_range.1 h1) h2)

theorem monoU (E : Nat) (K : Nat → Nat → Nat → Nat) (h0 : ∀ h u, K 0 h u = u/(h-1)+1-E)
    (hs : ∀ t h u, K (t+1) h u = step dec (K t) h u) :
    ∀ t h u u', u ≤ u' → K t h u ≤ K t h u' := by
  intro t
  induction t with
  | zero =>
    intro h u u' huu
    rw [h0, h0]
    have : u/(h-1) ≤ u'/(h-1) := Nat.div_le_div_right huu
    omega
  | succ t ih =>
    intro h u u' huu
    rw [hs, hs]
    apply step_le
    intro p hp1 hp2
    refine Nat.le_trans ?_ (le_step dec _ h u' p (by omega) (by omega))
    apply (le_body dec _ _ _ _ _).2
    refine ⟨Nat.le_trans (body_le_p dec _ h u p) (Nat.add_le_add_left (ih h u u' huu) p), ?_⟩
    intro k hk h2k hpk
    refine Nat.le_trans (body_le_tm dec _ h u p k hk h2k hpk) ?_
    unfold tm
    exact Nat.add_le_add_left (ih k _ _ (by omega)) _

theorem monoH (E : Nat) (K : Nat → Nat → Nat → Nat) (h0 : ∀ h u, K 0 h u = u/(h-1)+1-E)
    (hs : ∀ t h u, K (t+1) h u = step dec (K t) h u)
    (mU : ∀ t h u u', u ≤ u' → K t h u ≤ K t h u') :
    ∀ t h u, 2 ≤ h → K t (h+1) u ≤ K t h u := by
  intro t
  induction t with
  | zero =>
    intro h u hh
    rw [h0, h0, Nat.add_sub_cancel]
    have : u/h ≤ u/(h-1) :=
      (Nat.le_div_iff_mul_le (by omega)).2
        (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : h-1 ≤ h)) (Nat.div_mul_le_self u h))
    omega
  | succ t ih =>
    intro h u hh
    rw [hs, hs]
    apply step_le
    intro p hp1 hp2
    obtain ⟨q, r, hp, hr, hdq, hdr⟩ := decomp p (h+1) (by omega)
    have hd' := divmod h q (r-1) (by omega) (by omega)
    have hqh : q*(h+1) = q*h + q := Nat.mul_succ q h
    have hAq : (q = 0 ∧ q*h = 0) ∨ 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h1 | h1
      · left; exact ⟨h1, by rw [h1, Nat.zero_mul]⟩
      · right; exact h1
    rw [hdq] at hp2
    have hq1 : q*1 ≤ q*h := Nat.mul_le_mul_left q (by omega)
    have v1 : q*h + (r-1) < h + 2*u + 1 := by omega
    have v2 : q*h + (r-1) - (q*h + (r-1))/h + 1 ≤ h + u := by rw [hd'.1]; omega
    refine Nat.le_trans ?_ (le_step dec _ h u (q*h + (r-1)) v1 v2)
    apply (le_body dec _ _ _ _ _).2
    constructor
    · by_cases hp0 : p = 0
      · have e1 := body_le_p dec (K t) (h+1) u p
        have e2 := ih h u hh
        omega
      · have e1 := body_le_tm dec (K t) (h+1) u p h (by omega) hh (by omega)
        unfold tm at e1
        rw [hdq, hdr] at e1
        refine Nat.le_trans e1 ?_
        have hT : h*q + (h + r - (h+1)) = q*h + (r-1) := by rw [Nat.mul_comm]; omega
        rw [hT]
        exact Nat.add_le_add_left (mU t h _ u (by omega)) _
    · intro k hk h2k hpk
      have hp0 : p ≠ 0 := by omega
      have e1 := body_le_tm dec (K t) (h+1) u p k (by omega) h2k (by omega)
      unfold tm at e1 ⊢
      rw [hdq, hdr] at e1
      rw [hd'.1, hd'.2]
      have hT : k + (r-1) - h = k + r - (h+1) := by omega
      rw [hT]
      refine Nat.le_trans e1 (Nat.add_le_add_left (mU t k _ _ (by omega)) _)

theorem stepB (E : Nat) (K : Nat → Nat → Nat → Nat)
    (hs : ∀ t h u, K (t+1) h u = step dec (K t) h u)
    (mU : ∀ t h u u', u ≤ u' → K t h u ≤ K t h u')
    (mH : ∀ t j h u, 2 ≤ j → j ≤ h → K t h u ≤ K t j u) (t : Nat)
    (A : ∀ h s, s+2 ≤ h → K t h s = K t (s+2) s) (h s : Nat) (hh : s+2 ≤ h) :
    K (t+1) h s = Mf K t s := by
  have hMj : ∀ j, 2 ≤ j → j ≤ s+2 → Mf K t s ≤ j + K t j s := (le_Mf K t s _).1 (Nat.le_refl _)
  have low : ∀ j, 2 ≤ j → Mf K t s ≤ j + K t j s := by
    intro j hj
    by_cases hjs : j ≤ s+2
    · exact hMj j hj hjs
    · have e1 := hMj (s+2) (by omega) (Nat.le_refl _)
      rw [A j s (by omega)]
      omega
  apply Nat.le_antisymm
  · apply (le_Mf K t s _).2
    intro j hj1 hj2
    rw [hs]
    apply step_le
    intro p hp1 hp2
    obtain ⟨q, r, hp, hr, hdq, hdr⟩ := decomp p h (by omega)
    rw [hdq] at hp2
    rcases (show q = 0 ∨ q = 1 ∨ 2 ≤ q by omega) with hq | hq | hq
    · rw [hq, Nat.zero_mul, Nat.zero_add] at hp
      by_cases hpj : p ≤ j
      · have e1 := body_le_p dec (K t) h s p
        have e2 := mH t j h s hj1 (by omega)
        omega
      · have e1 := body_le_tm dec (K t) h s p (h-p+j) (by omega) (by omega) (by omega)
        unfold tm at e1
        rw [hdq, hdr] at e1
        have hT : (h-p+j)*q + ((h-p+j)+r-h) = j := by rw [hq, Nat.mul_zero]; omega
        rw [hT] at e1
        have e3 : h+s+j-((h-p+j)+p) = s := by omega
        rw [e3] at e1
        have e2 := mH t j (h-p+j) s hj1 (by omega)
        omega
    · rw [hq, Nat.one_mul] at hp
      by_cases hjr : j + r ≤ s + 2
      · by_cases hjh : j < h
        · have e1 := body_le_tm dec (K t) h s p j hjh hj1 (by omega)
          unfold tm at e1
          rw [hdq, hdr] at e1
          have hT : j*q + (j+r-h) = j := by rw [hq, Nat.mul_one]; omega
          rw [hT] at e1
          have e3 : h+s+j-(j+p) = s - r := by omega
          rw [e3] at e1
          have e2 := mU t j (s-r) s (by omega)
          omega
        · obtain rfl : j = h := by omega
          have e1 := body_le_p dec (K t) j s p
          omega
      · have e1 := body_le_tm dec (K t) h s p (s-r+2) (by omega) (by omega) (by omega)
        unfold tm at e1
        rw [hdq, hdr] at e1
        have hT : (s-r+2)*q + ((s-r+2)+r-h) = s-r+2 := by rw [hq, Nat.mul_one]; omega
        rw [hT] at e1
        have e3 : h+s+(s-r+2)-((s-r+2)+p) = s - r := by omega
        rw [e3] at e1
        have e2 := A j (s-r) (by omega)
        have e4 := mU t j (s-r) s (by omega)
        omega
    · exfalso
      obtain ⟨q2, rfl⟩ : ∃ q2, q = q2 + 2 := ⟨q-2, by omega⟩
      have hq1 : q2*1 ≤ q2*h := Nat.mul_le_mul_left q2 (by omega)
      rw [Nat.add_mul] at hp
      omega
  · rw [hs]
    refine Nat.le_trans ?_ (le_step dec _ h s h (by omega) (by rw [Nat.div_self (by omega)]; omega))
    apply (le_body dec _ _ _ _ _).2
    refine ⟨low h (by omega), ?_⟩
    intro k hk h2k _
    unfold tm
    rw [Nat.div_self (by omega), Nat.mod_self]
    have e : k*1 + (k+0-h) = k := by omega
    rw [e]
    have e2 : h+s+k-(k+h) = s := by omega
    rw [e2]
    exact low k h2k

theorem core (E : Nat) (K : Nat → Nat → Nat → Nat) (h0 : ∀ h u, K 0 h u = u/(h-1)+1-E)
    (hs : ∀ t h u, K (t+1) h u = step dec (K t) h u) :
    ∀ t h s : Nat, 2 ≤ h →
      K t h s = K t (min h (s+2)) s ∧ (s+2 ≤ h → K (t+1) h s = Mf K t s) := by
  have mU := monoU dec E K h0 hs
  have mH1 := monoH dec E K h0 hs mU
  have mH : ∀ t j h u, 2 ≤ j → j ≤ h → K t h u ≤ K t j u := by
    intro t j h u hj hjh
    induction hjh with
    | refl => exact Nat.le_refl _
    | step hle ih => exact Nat.le_trans (mH1 t _ u (Nat.le_trans hj hle)) ih
  have A : ∀ t h s, s+2 ≤ h → K t h s = K t (s+2) s := by
    intro t
    induction t with
    | zero =>
      intro h s hh
      rw [h0, h0, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    | succ t ih =>
      intro h s hh
      rw [stepB dec E K hs mU mH t ih h s hh, stepB dec E K hs mU mH t ih (s+2) s (Nat.le_refl _)]
  intro t h s hh
  refine ⟨?_, fun hsh => stepB dec E K hs mU mH t (A t) h s hsh⟩
  rcases Nat.le_total h (s+2) with hle | hle
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hle]
    exact A t h s hle

end PEqualNP.Outside.L_lib_2191

theorem PEqualNP.Outside.L_lib_2191 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ E : Nat,
let K : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun h u => u/(h-1)+1-E)
    (fun _ prev h u =>
      ((Finset.range (h+2*u+1)).filter (fun p => p-p/h+1 ≤ h+u)).sup (fun p =>
        (List.range h).foldl (fun best k =>
          if 2 ≤ k ∧ h-p ≤ k then
            let T := k*(p/h)+(k+p % h-h)
            min best (T + prev k (h+u+T-(k+p)))
          else best) (p+prev h u)))
∀ t h s : Nat, 2 ≤ h →
  K t h s = K t (min h (s+2)) s ∧
  (s+2 ≤ h → K (t+1) h s =
    (List.range (s+1)).foldl (fun best i =>
      min best (i+2+K t (i+2) s)) (2+K t 2 s)) :=
by
  intro E K
  exact PEqualNP.Outside.L_lib_2191.core Classical.propDecidable E K (fun _ _ => rfl) (fun _ _ _ => rfl)
