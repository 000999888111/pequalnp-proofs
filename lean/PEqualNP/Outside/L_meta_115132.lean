import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115132

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def scr (_ _ _ : Nat) (_ _ : List Nat) : Bool := false
theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat} (_ : RunD dm y s zs) : scr dm y s pool zs = false := rfl

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def mixWord (w : Nat) : Nat :=
  let p := ((w ^^^ (w >>> 30)) * 13787848793156543929) &&& 18446744073709551615
  let q := ((p ^^^ (p >>> 27)) * 10723151780598845931) &&& 18446744073709551615
  q ^^^ (q >>> 31)

def hw256 (seed w : Nat) : Nat :=
  let lo := mixWord ((w &&& 18446744073709551615) ^^^ seed)
  let hi := mixWord ((w >>> 64) ^^^ lo)
  (hi ^^^ (hi >>> 32)) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat :=
  let k := seed >>> 32
  let m := if k == 0 then 4294967295 else (2 ^ k - 1)
  hz (seed &&& 4294967295) zs &&& m

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

abbrev SliceFact := Nat × List Nat × Nat × Nat

def cutAt (facts : List SliceFact) (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match facts[hint &&& 255]? with
  | none => false
  | some (d, stock, _, bound) => checkCutEntry d stock bound s ws hint

theorem cutAt_sound {d T : Nat} {facts : List SliceFact}
    (sound : ∀ e ∈ facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& d = e.1 ∧
      T &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
      Lower e.1 e.2.1 e.2.2.1 e.2.2.2)
    {s : Nat} {ws : List Nat} {hint : Nat} (hit : cutAt facts s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  unfold cutAt at hit
  cases he : facts[hint &&& 255]? with
  | none => simp [he] at hit
  | some e =>
    obtain ⟨hd, hs, ht, hc, lower⟩ := sound e (List.mem_of_getElem? he)
    rcases e with ⟨dm, ws', goal', lower'⟩
    rw [he] at hit
    exact checkCutEntry_sound hd hs ht hc lower hint hit

theorem certifiedLower {d T L : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hnc : isConstB d T = false)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    (hnd : (roots.map (· &&& d)).Nodup)
    (proper : ∀ zs ∈ (roots.map (· &&& d)).sublists, zs ≠ roots.map (· &&& d) →
      unorientedCov pairs zs = false)
    (excluded : ∀ s < L, ¬ RunD d (T &&& d) s (roots.map (· &&& d))) :
    Lower d roots T L := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  obtain ⟨zs, hsub, hpz⟩ : ∃ zs, zs.Sublist (roots.map (· &&& d)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& d)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& d)
  · subst zs
    exact excluded s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    rw [proper zs (List.mem_sublists.2 hsub) heq] at hcov
    contradiction

def readState {α : Type} (dict : Nat → α) (width : Nat) : Nat → Nat → List α
  | 0, _ => []
  | n + 1, code => dict (fld code width 0) :: readState dict width n (code >>> width)

theorem readState_map {α β : Type} (dict : Nat → α) (f : α → β) (width : Nat) (n code : Nat) :
    readState (fun i => f (dict i)) width n code = (readState dict width n code).map f := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp [readState, ih]

def rootCheck (pairs : List (Nat × Nat)) (f : Nat → List Nat → Bool)
    (ws : List Nat) (s : Nat) : Bool :=
  !coversP pairs s ws || f s ws

theorem lower_weaken {d T L L' : Nat} {roots : List Nat} (h : L' ≤ L)
    (prior : Lower d roots T L) : Lower d roots T L' :=
  fun p bank reaches available => h.trans (prior p bank reaches available)

def smallExcludes (d T : Nat) (pairs : List (Nat × Nat)) : Nat → List Nat → Bool
  | 0, ws => ws != [T &&& d]
  | s + 1, ws =>
    !coversP pairs (s + 1) ws ||
      !(nextD d (s + 2 - ws.length) ws (fun zs => !smallExcludes d T pairs s zs))

theorem smallExcludes_sound {d T : Nat} {pairs : List (Nat × Nat)}
    (hd : d &&& mask256 = d)
    (hp : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 &&
      !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true) :
    ∀ {s ws}, smallExcludes d T pairs s ws = true → ¬ RunD d (T &&& d) s ws := by
  intro s
  induction s with
  | zero =>
    intro ws hc hr
    have e := zero_done hr rfl
    simp [smallExcludes, e] at hc
  | succ s ih =>
    intro ws hc hr
    have cov := coversP_ok hd pairs hp hr
    have child := nextD_complete hr s rfl ws (List.Perm.refl ws)
      (fun zs => !smallExcludes d T pairs s zs) (by
        intro zs h
        cases he : smallExcludes d T pairs s zs with
        | false => rfl
        | true => exact (ih he h).elim)
    simp only [smallExcludes, cov, child, Bool.not_true, Bool.or_self] at hc
    contradiction

structure ExclusionData where
  dom : Nat
  goal : Nat
  roots : List Nat
  pairs : List (Nat × Nat)
  wireCount : Nat
  wireBits : Nat
  wordBits : Nat
  stateBits : Nat → Nat
  hintBits : Nat
  hashBits : Nat
  seed : Nat
  words : Nat → Nat
  firstTags : Nat → Nat
  secondTags : Nat → Nat
  stateCodes : Nat → Nat → Nat
  stateCounts : Nat → Nat
  stateHashes : Nat → Nat → Nat
  cutCounts : Nat → Nat
  cutHashes : Nat → Nat → Nat
  cutHints : Nat → Nat → Nat
  facts : List SliceFact
  symmetries : List (List (Nat × Nat))
  checkZeroCuts : Bool

def ExclusionData.stock (c : ExclusionData) : List Nat := c.roots.map (· &&& c.dom)
def ExclusionData.target (c : ExclusionData) : Nat := c.goal &&& c.dom
def ExclusionData.aRows (c : ExclusionData) : List Nat := c.pairs.map Prod.fst
def ExclusionData.bRows (c : ExclusionData) : List Nat := c.pairs.map Prod.snd
def ExclusionData.word (c : ExclusionData) (i : Nat) : Nat :=
  if i < c.wireCount then fld (c.words (i / 8)) c.wordBits (i % 8) else 0
def ExclusionData.tagA (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.firstTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagB (c : ExclusionData) (i : Nat) : Nat :=
  fld (c.secondTags (i / 4)) c.pairs.length (i % 4)
def ExclusionData.tagsOK (c : ExclusionData) (i : Nat) : Bool :=
  (c.tagA i == projBit c.aRows (c.word i)) && (c.tagB i == projBit c.bRows (c.word i))
def ExclusionData.tagged (c : ExclusionData) (i : Nat) : Nat × Nat × Nat :=
  if i < c.wireCount then (c.word i, c.tagA i, c.tagB i) else (0, 0, 0)

private theorem projectZero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
    rw [ih]
    rfl

theorem ExclusionData.tagged_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (i : Nat) :
    c.tagged i = (c.word i, projBit c.aRows (c.word i), projBit c.bRows (c.word i)) := by
  by_cases hi : i < c.wireCount
  · have h := ht i hi
    simp only [ExclusionData.tagsOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [ExclusionData.tagged, hi, h.1, h.2]
  · simp [ExclusionData.tagged, ExclusionData.word, hi, projectZero]

def ExclusionData.code (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateCodes s (i / 32)) (c.stateBits s) (i % 32)
def ExclusionData.state (c : ExclusionData) (s i : Nat) : List Nat :=
  let code := c.code s i
  readState c.word c.wireBits (code &&& 15) (code >>> 4)
def ExclusionData.decorated (c : ExclusionData) (s i : Nat) : List (Nat × Nat × Nat) :=
  let code := c.code s i
  readState c.tagged c.wireBits (code &&& 15) (code >>> 4)
theorem ExclusionData.decorated_eq (c : ExclusionData)
    (ht : ∀ i < c.wireCount, c.tagsOK i = true) (s i : Nat) :
    c.decorated s i = (c.state s i).map (fun w => (w, projBit c.aRows w, projBit c.bRows w)) := by
  unfold ExclusionData.decorated ExclusionData.state
  rw [show c.tagged = _ from funext (c.tagged_eq ht)]
  exact readState_map c.word (fun w => (w, projBit c.aRows w, projBit c.bRows w)) _ _ _

def ExclusionData.stateHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.stateHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.cutHash (c : ExclusionData) (s i : Nat) : Nat :=
  fld (c.cutHashes s (i / 64)) c.hashBits (i % 64)
def ExclusionData.stateIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.stateHash s) h 20 0 (c.stateCounts s)
def ExclusionData.cutIndex (c : ExclusionData) (s h : Nat) : Nat :=
  bsr (c.cutHash s) h 20 0 (c.cutCounts s)
def ExclusionData.loggedCut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  let i := c.cutIndex s h
  decide (i < c.cutCounts s) && (c.cutHash s i == h) &&
     cutAt c.facts s ws (fld (c.cutHints s (i / 64)) c.hintBits (i % 64))

def ExclusionData.zeroCut (c : ExclusionData) (s : Nat) (ws : List Nat) : Bool :=
  c.facts.any (fun e => checkCutEntry e.1 e.2.1 e.2.2.2 s ws 0)

def ExclusionData.cut (c : ExclusionData) (s h : Nat) (ws : List Nat) : Bool :=
  c.loggedCut s h ws || (c.checkZeroCuts && c.zeroCut s ws)

def ExclusionData.SlicesValid (c : ExclusionData) : Prop :=
  ∀ e ∈ c.facts, e.1 &&& mask256 = e.1 ∧ e.1 &&& c.dom = e.1 ∧
    c.goal &&& e.1 = e.2.2.1 &&& e.1 ∧ isConstB e.1 e.2.2.1 = false ∧
    Lower e.1 e.2.1 e.2.2.1 e.2.2.2

theorem ExclusionData.cut_sound (c : ExclusionData) (hf : c.SlicesValid)
    {s ws} (hit : c.cut s (hk c.seed ws) ws = true) :
    ¬ RunD c.dom c.target s ws := by
  simp only [ExclusionData.cut, Bool.or_eq_true, Bool.and_eq_true] at hit
  rcases hit with hlog | ⟨_, hz⟩
  · simp only [ExclusionData.loggedCut, Bool.and_eq_true] at hlog
    exact cutAt_sound hf hlog.2
  · obtain ⟨e, he, hcheck⟩ := List.any_eq_true.1 hz
    obtain ⟨hd, hs, ht, hc, lower⟩ := hf e he
    exact checkCutEntry_sound hd hs ht hc lower 0 hcheck

def ExclusionData.permute (c : ExclusionData) (ws : List Nat) : List Nat :=
  pickMin 0 ws c.symmetries ws (hk 0 ws)
def ExclusionData.symmetriesOK (c : ExclusionData) : Bool :=
  c.symmetries.all (fun ms => ms.all moveOK256 &&
    (applyMoves ms c.dom == c.dom) && (applyMoves ms c.target == c.target))

theorem ExclusionData.permute_ok (c : ExclusionData) (hsyms : c.symmetriesOK = true)
    {s ws} (h : RunD c.dom c.target s ws) : RunD c.dom c.target s (c.permute ws) :=
  pickMin_runD 0 ws h c.symmetries ws (hk 0 ws) hsyms h

def ExclusionData.check (c : ExclusionData) (s i : Nat) : Bool :=
  bar c.dom c.target c.pairs c.aRows c.bRows (maskP c.pairs.length)
    c.decorated c.state c.stateCounts c.stateHash c.stateIndex c.permute c.seed [] c.cut s i

def ExclusionData.root (c : ExclusionData) (s : Nat) : Bool :=
  rootCheck c.pairs (fun n ws =>
    let ws := c.permute ws
    c.cut n (hk c.seed ws) ws ||
      foundH c.state c.stateCounts c.stateHash c.stateIndex n (hk c.seed ws) ws) c.stock s

theorem ExclusionData.lower (c : ExclusionData) (L : Nat)
    (hd : c.dom &&& mask256 = c.dom)
    (hnc : isConstB c.dom c.goal = false)
    (hp : c.pairs.all (fun p => c.dom.testBit p.1 && c.dom.testBit p.2 &&
      !c.target.testBit p.1 && c.target.testBit p.2) = true)
    (hnd : c.stock.Nodup)
    (proper : ∀ zs ∈ c.stock.sublists, zs ≠ c.stock → unorientedCov c.pairs zs = false)
    (hsyms : c.symmetriesOK = true)
    (hf : c.SlicesValid)
    (tags : ∀ i < c.wireCount, c.tagsOK i = true)
    (checked : ∀ s ≤ L - 1, ∀ i < c.stateCounts s, c.check s i = true)
    (rootChecked : ∀ s, c.stock.length - 1 ≤ s → s < L → c.root s = true) :
    Lower c.dom c.roots c.goal L := by
  apply certifiedLower hd hnc hp hnd proper
  intro s hs h
  change RunD c.dom c.target s c.stock at h
  have hlen := run_len h
  have hcov := coversP_ok hd c.pairs hp h
  have hr := rootChecked s (by omega) hs
  simp only [ExclusionData.root, rootCheck, hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hfound
  · exact c.cut_sound hf hcut (c.permute_ok hsyms h)
  · simp only [foundH, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hfound
    exact bar_all hd rfl rfl rfl (c.decorated_eq tags) hp (c.permute_ok hsyms) (c.cut_sound hf)
      checked s (by omega) _ hfound.1.1 (Run.perm hfound.2 (c.permute_ok hsyms h))
namespace Restriction0
def dom : Nat := 0xff00000000000000000000000000
def goal : Nat := 0xe800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (105, 107), (105, 109), (106, 107), (106, 110), (108, 109), (108, 110), (104, 107), (104, 109), (104, 110), (105, 111), (106, 111), (108, 111),
  (104, 111)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction0
namespace Restriction1
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xe8e0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 99, 107)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xf000f000f000f000000000000000000
def goal : Nat := 0xe0008000a0008000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xaaaa00000000
def goal : Nat := 0xa88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (35, 39), (35, 43), (37, 39), (37, 45), (41, 43), (41, 45), (33, 39), (33, 43), (33, 45), (35, 47), (37, 47), (41, 47),
  (33, 47)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_2 : ∀ i, 2 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 2 2 = true)
private theorem rootChecked : ∀ i, 2 ≤ i → i < 4 → rootAt i = true := rootChecked_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 3 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction3
namespace Restriction4
def dom : Nat := 0xaaaa000000000000aaaa00000000
def goal : Nat := 0xa8a0000000000000a88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909461935190179840, 37, 101)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xea00e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xf000f00000000000000000000000000
def goal : Nat := 0xe000800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f0, 12)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction0.lower
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xee00e800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(319019586766684685897815441807591342080, 105, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000000000000000
def goal : Nat := 0xe8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xee00e800ea00e8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (73, 75), (73, 77), (73, 89), (74, 75), (74, 78), (76, 77), (76, 78), (88, 89), (90, 91), (90, 94), (90, 122), (92, 93),
  (92, 94), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (120, 121), (120, 122), (124, 125),
  (124, 126), (72, 75), (72, 77), (72, 78), (72, 89), (72, 91), (72, 93), (72, 94), (72, 107), (72, 109), (72, 110), (72, 121),
  (72, 122), (72, 125), (72, 126), (73, 127), (74, 127), (76, 127), (88, 127), (90, 127), (92, 127), (105, 127), (106, 127), (108, 127),
  (120, 127), (124, 127), (72, 127)]
def dictW : Nat → Nat
  | 0 => 0xf800f800f800f8000000000000000000f000f000f000f0000000000000000000ee00ee00ee00ee000000000000000000cc00cc00cc00cc000000000000000000aa00aa00aa00aa000000000000000000880088008800880000000000000000005500550055005500000000000000000033003300330033000000000000000000
  | 1 => 0xff00ff00000000000000000000000000ff008800ff0088000000000000000000ff000000ff0000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x41000001c00e0000000000003efbfffff8ffc7b6fffff8f8e7
  | 1 => 0x52400033030c0a48000660618034c00003f38f8490000070718
  | 2 => 0xf800007ff80018e0000f00fc031c0001e01f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfff56ed53d35fffe0488048424002a44ab0b280002a54a8c8a6
  | 1 => 0xfffcfdf36f6f7fff9b366969cbfffffffffffffffd5ab573759
  | 2 => 0x1ffffc07ff9003fffcf9f2dfc6ffff8f1e49f84
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa8754
  | 4, 0 => 0xa86525a87435a96435
  | 5, 0 => 0xa864326a8643160a863050a86415a865436a864306
  | 6, 0 => 0xa86435
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0x8d8f9550
  | 4, 0 => 0x50104fe93796fe5316761f42
  | 5, 0 => 0xfa17b8ec8323adeb6ee996b931bd52b12c6b076a19852b9e
  | 6, 0 => 0xda70804e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xf95025adeff606e2dceb2896da70804ed52d4ad7b4ab7094b0fb1e91
  | 5, 0 => 0xffaa6530f58b573ef17ed3e7e40706afda70804ec5fe1f0dc0b307d7ba6e8424b90274ffaea59207a8ff02879f7b0849953252fd8c79cf59810786fd7ce398bd7862e5e27292be4d6eaf3c396d94bad55bae0349493a845031a8ae2e186eb8400d49bcb20bfd190105f834cf0541910b030d63eb00438d93
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1c29
  | 5, 0 => 0xd010f150f765100
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 5), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 128, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff00000000
def goal : Nat := 0xe8c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(187647121162240, 42, 43)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff0000000000
def goal : Nat := 0xe80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xe8e0000000000000e8c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 101), (41, 43), (41, 45), (42, 43), (42, 46), (44, 45),
  (44, 46), (97, 101), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (105, 107), (105, 109), (106, 107), (106, 110), (108, 109),
  (108, 110), (32, 38), (32, 39), (32, 43), (32, 45), (32, 46), (32, 101), (32, 102), (32, 103), (32, 107), (32, 109), (32, 110),
  (34, 111), (35, 111), (36, 111), (37, 111), (41, 111), (42, 111), (44, 111), (97, 111), (98, 111), (99, 111), (100, 111), (105, 111),
  (106, 111), (108, 111), (32, 111)]
def dictW : Nat → Nat
  | 0 => 0xfc00000000000000fc0000000000f0f0000000000000f0f000000000cccc000000000000cccc00000000c0c0000000000000c0c000000000aaaa000000000000aaaa00000000a8a8000000000000a8a80000000033330000000000003333000000000f0f0000000000000f0f00000000
  | 1 => 0xffff000000000000000000000000ff00000000000000ff0000000000fcfc000000000000fcfc00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x15340003343ec08280000601db66e7ffcf1cfc5bb3ffe79e787
  | 1 => 0x60c0003c03c0091300061861e099180030e3038000000000000
  | 2 => 0xfe00007ff8001c38000fc0fc0376f001e7de7f
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfffeeb97757edfffdd72eeafd80002284914b00000208290284
  | 1 => 0xffffc73f23f49ffff7df5bf5effffdd7b6eb4fffff9a744d41b
  | 2 => 0x1fffff07ff8103ffff1cfc8fd27ffffffffffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa9424
  | 4, 0 => 0xa96525a76535a98435
  | 5, 0 => 0xa9653060a96315a9865360a95305a965436a965316
  | 6, 0 => 0xa96535
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xb259c6a0
  | 4, 0 => 0xb59cb83fad5c75598378d70a
  | 5, 0 => 0xd63c30c2bc240d9c86bbc8a98696e2f13b3ae32926fe6cc3
  | 6, 0 => 0x83fe27d0
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xef833dd3b84fe13cb3082ad183fe27d070bb082c50c65e202497811d
  | 5, 0 => 0xfdd50970fb0574e2fa01e9bff3c50d6df2cf6d4eea01748cd94860fad6c05e1ad0b0b48dcc2abe0db679876eb65c827aa737e3b29c5e223b83fe27d07fc15a0574c38ae763d8824560eff6035bd06c394daedf9146ed4d713f8b05f72b9cbaf7262300e623dc17831e2665290bc654b9094c6c0409466efb
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x261c
  | 5, 0 => 0x7d607813474c40
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 30
  | _ => 0
def facts : List SliceFact := [(Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 11, 4, 112, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 0 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 11 → dat.tagsOK i = true := tagChecked_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 6 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → dat.check 5 i = true := z5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction12
namespace Restriction13
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xe8e00000e8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeee00000eac000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (81, 89), (82, 86), (83, 87), (83, 91), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (90, 91), (90, 94), (90, 122),
  (92, 93), (92, 94), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (120, 121), (120, 122),
  (124, 125), (124, 126), (80, 86), (80, 87), (80, 89), (80, 91), (80, 93), (80, 94), (80, 117), (80, 118), (80, 119), (80, 121),
  (80, 122), (80, 123), (80, 125), (80, 126), (81, 127), (82, 127), (83, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127),
  (113, 127), (114, 127), (115, 127), (116, 127), (120, 127), (124, 127), (80, 127)]
def dictW : Nat → Nat
  | 0 => 0xaa000000aa0000000000000000000000a0a00000a0a0000000000000000000008888000088880000000000000000000055550000555500000000000000000000333300003333000000000000000000000f0f00000f0f0000000000000000000000ff000000ff0000000000000000000000000000ffff00000000000000000000
  | 1 => 0xcccc0000000000000000000000000000ccc00000ccc000000000000000000000cc000000cc0000000000000000000000c0c00000c0c000000000000000000000aaaa0000aaaa00000000000000000000aaaa0000aa0000000000000000000000aaaa0000000000000000000000000000aaa00000aaa000000000000000000000
  | 2 => 0xeeee0000aaaa00000000000000000000eeee0000000000000000000000000000eecc0000eecc00000000000000000000ee000000ee0000000000000000000000eaea0000eaea00000000000000000000e0e00000e0e000000000000000000000cccc0000cccc00000000000000000000cccc0000c0c000000000000000000000
  | 3 => 0xfafa0000fafa00000000000000000000faf00000faf000000000000000000000f0f00000f0f000000000000000000000f0f00000c0c000000000000000000000f0f00000000000000000000000000000f0000000f00000000000000000000000eeee0000eeee00000000000000000000eeee0000cccc00000000000000000000
  | 4 => 0xffc00000ffc000000000000000000000ffaa0000ffaa00000000000000000000ffaa0000000000000000000000000000ff000000ff0000000000000000000000ff000000aa0000000000000000000000ff000000000000000000000000000000fcfc0000fcfc00000000000000000000fcfc0000000000000000000000000000
  | 5 => 0xffff0000aa0000000000000000000000ffff0000888800000000000000000000ffff0000000000000000000000000000fff00000fff000000000000000000000fff00000ff0000000000000000000000fff00000f0f000000000000000000000fff00000000000000000000000000000ffcc0000ffcc00000000000000000000
  | 6 => 0xffff0000ff0000000000000000000000ffff0000f0f000000000000000000000ffff0000f00000000000000000000000ffff0000cccc00000000000000000000ffff0000c0c000000000000000000000ffff0000aaaa00000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xf373ffffe1e3e35d9ffff33f3c3e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x40000000038020200000600067aeafffff33f12
  | 2 => 0xa2a00001981da140000003300002800000066000001000000000e0
  | 3 => 0xc0000001e000001000000003800020000000070000000000000000
  | 4 => 0xa2a00001981da004000000003803230000078707060000000f0000
  | 5 => 0xe2a00001f81da1c0000003f0000323000007870700400000000e00
  | 6 => 0x500000066000008200000c00c0003ab800007e777874600000fce0e
  | 7 => 0x5b3a000679e1faa260000cc0c3c144c000198187828000003300000
  | 8 => 0x60000007800000c000000f00000176f00019f9f7f2e0000033f0000
  | 9 => 0x61c00007807e00d7d4000f33ffb5a800001e6600030e00003c03f00
  | 10 => 0x71c00007e07e00e260000fc0c3c1c000001f8000036e60003cf3f0e
  | 11 => 0x7e000007ff8000fc10000fff0031f800001ffe00038f80003f03ff0
  | 12 => 0x7f000007ffe000fd18000fff3839f800001ffe0003f150003ffc0ed
  | 13 => 0x1ff00001ffff803f980003fff0f0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x92a2a1a3820000e0c32a2c2400003861aa05b000000fc00377f
  | 1 => 0xfffed0e2912693fffd1524514393fff921406011600009286a32c12
  | 2 => 0xfffedaf2b9a7dbfffdb5c5734f27fffb680ae60407fff6d795cd3ed
  | 3 => 0xffff6c055e1001fffedababcb8fbfffd8514517047fff868e252436
  | 4 => 0xffffdffefbefffffff1f3cd5d3dbfffdb5757971f7fffb68eaf2c36
  | 5 => 0xfffffef7ffb7dbfffffc0fff2203fffff7ff7dfbffffff8f3cabf49
  | 6 => 0xffff8e066a8101ffff030c00d103fffffffffffffffffffafffeebe
  | 7 => 0xffffdffefbefffffffbffdf7dffffffe3e79aba7b7fffc78f3564b6
  | 8 => 0xfffff0e7953693ffffe00f2a2003ffffbf7dfbf7f7ffff703bf4880
  | 9 => 0xfffffdffdf7efffffff7ef7bffb7ffffe81ef64407ffff8f3cabf49
  | 10 => 0xffffffe7ffff93ffffff3ffff3dbfffff81ffe4407ffffeffefbf7f
  | 11 => 0xfffffee7ffb793fffffcafff2ab3fffff81ffe4407fffffffffffff
  | 12 => 0xffffff87fff981fffffebfffbafbfffffc7fff65b7fffff7bffdbed
  | 13 => 0x3ffffff9ffffe4ffffffcffffcf6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x8dd60eb40b3a9128e47173
  | 3, 0 => 0x91b40b4d2b44b4c247584ba47594d6a44b492030b4cec44b491c3cb489d44a4ca4757495d44748dd4494
  | 4, 0 => 0xb64753456d91d38b5ce47512d6d75444b5b647502d6481d44b5b647512d6da1d34b5ca474f2d6591d44b5b677512d7589d44b5b647d1196d91d6455b6484c2d6d99d4475be47512d6d91d54b5b6a9112d6d91d5d15b647112d6d91d4485c24751257491b44b5b637512d6d91d44a5ba47512d6d91e44b5c647512d6475644b5b6b7512d6db1a44b5
  | 4, 1 => 0x2d91d60b5a647512d6d91244b5
  | 5, 0 => 0x247512c05b647512c56b647512c76b6691d44b6b647512c3602d9112c25b647512c1602d7512c1502d91d44b5b6c91d44b6b6485d44b6b647513cb6b6891d44b6b647dd44b6cad91d44b602d91d4445b647512c96b647512c66b6475b44b6c2d91d44b6b6475a44b602d91d2c35b6475134b6b6475944b6d6d91d44b6b6475130b6b647512c06b6489d44b6b647512c46d2d91d44b6b647512c26
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x7706b1416ca8599c64816db3025c74cc
  | 3, 0 => 0xdb2d1a42c1605fecb4ce4769a36117c693124d19867c5a7b7b6faf9360a8b02f4dd091c6421e7d630f3d5214015a6c3f
  | 4, 0 => 0xfbd3cea2fa41b21efa11d6daf90a99a6e5b5fe85dc1ddabed7a9ede6cb37e96ac945397ec2246752c190205ca06ab8c686e2de7685fe66617c61712c735f6511710dec736f4782236d96277d63fe8369623013ca5a12c63a4ff4d2464afeee3d41d6832b3f2202672fe5209229f0ee5f264948e522153851149c88340d1477860bdace26071f1fcf03e95496
  | 5, 0 => 0xf9450aa9efc20cfee75e4c34e53bb3dfe53821f3d06db443c85a96c0c35c9348c2246752b5465148b2106126ae410da9aa566c03999ce5e98ac0f6d488ea8e1c862789a0829a65ef75a3e07567b8848764977fc1637d74306016cce65d0c625654da284b4fe847bb4dfd414b4361ea4d20cbfbe81fefefba1f3fc5ec
  | 6, 0 => 0xc2246752
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 4
  | 3 => 12
  | 4 => 35
  | 5 => 31
  | 6 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 54, 6, 128, widthAt, 1, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  exact (List.not_mem_nil he).elim
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 54 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 54 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 4 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 4 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 31 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 7 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → dat.check 6 i = true := z6_0
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 7 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 7 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 7 :=
  dat.lower 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction14
namespace Restriction15
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaaa0a8a000000000aa80a88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226851449749386619102795026356114554880, 41, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaaa0a8a0aa80a8800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def goal : Nat := 0xe0008000a0008000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(19938724177560138851430884188524380160, 67, 75)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xaaaaaaaa0000000000000000
def goal : Nat := 0xaa80a8800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction4.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xeac0e8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(52818774997211729013222932480, 74, 75)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xf0f0f0f000000000000000000000000
def goal : Nat := 0xe000800000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(19938724172917792868613465112974458880, 99, 107)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeee0e8e0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(320265757027492047952103783377152245760, 97, 101)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0x22222222000000002222222200000000
def goal : Nat := 0x22202020000000002200200000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (37, 45), (37, 101), (41, 45), (41, 57), (49, 57), (53, 61), (53, 117), (97, 101), (105, 109), (105, 121), (113, 117), (113, 121),
  (33, 45), (33, 57), (33, 61), (33, 101), (33, 109), (33, 117), (33, 121), (37, 125), (41, 125), (49, 125), (53, 125), (97, 125),
  (105, 125), (113, 125), (33, 125)]
def rootAt (s : Nat) : Bool := smallExcludes dom goal pairs s xs
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 4 → rootAt i = true :=
  span_ok (by decide +kernel : span (rootAt) 1 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 4 → rootAt i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 4 := by
  apply certifiedLower (pairs := pairs) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro s hs hr
  have hlen := run_len hr
  change 4 ≤ s + 1 at hlen
  exact smallExcludes_sound (by decide +kernel) (by decide +kernel)
    (rootChecked s (by omega) hs) hr
end Restriction22
namespace Restriction23
def dom : Nat := 0x33333333000000003333333300000000
def goal : Nat := 0x22202020000000002200200000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982245561373462340935187685179392, 44, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0x33333333333333330000000000000000
def goal : Nat := 0x22202020220020000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction23.lower
end Restriction24
namespace Restriction25
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeee0e8e0eac0e8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 75), (68, 70), (69, 71), (69, 77), (69, 101), (73, 75), (73, 77), (73, 89), (74, 75), (74, 78),
  (76, 77), (76, 78), (81, 89), (82, 86), (83, 87), (83, 91), (84, 86), (85, 87), (85, 93), (85, 117), (88, 89), (90, 91),
  (90, 94), (90, 122), (92, 93), (92, 94), (97, 101), (98, 102), (99, 103), (99, 107), (100, 101), (100, 102), (105, 107), (105, 109),
  (105, 121), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123),
  (116, 117), (116, 118), (120, 121), (120, 122), (124, 125), (124, 126), (64, 70), (64, 71), (64, 75), (64, 77), (64, 78), (64, 86),
  (64, 87), (64, 89), (64, 91), (64, 93), (64, 94), (64, 101), (64, 102), (64, 103), (64, 107), (64, 109), (64, 110), (64, 117),
  (64, 118), (64, 119), (64, 121), (64, 122), (64, 123), (64, 125), (64, 126), (66, 127), (67, 127), (68, 127), (69, 127), (73, 127),
  (74, 127), (76, 127), (81, 127), (82, 127), (83, 127), (84, 127), (85, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127),
  (99, 127), (100, 127), (105, 127), (106, 127), (108, 127), (113, 127), (114, 127), (115, 127), (116, 127), (120, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0xff00ff33ff33ff000000000000000000ff00ff0fff0fff000000000000000000ff00ff00ff00ff000000000000000000330033333333330000000000000000000f0f0f000f0f0f0000000000000000000f000f0f0f0f0f00000000000000000000ffff0000ffff000000000000000000000000ffffffff0000000000000000
  | 1 => 0x30f030f030f030f000000000000000003030303333333330000000000000000030303030f0f0f0f000000000000000003030303030303030000000000000000030003000300030000000000000000000202020202020202000000000000000000ff0fff00ff0fff000000000000000000ff00ff55ff55ff0000000000000000
  | 2 => 0xa0a0a0a0a0a0a0a00000000000000000a000a000a000a0000000000000000000707070707070707000000000000000005ff05ff05ff05ff0000000000000000050f050f050f050f0000000000000000050505050f0f0f0f000000000000000003ff03ff03ff03ff000000000000000003330333033303330000000000000000
  | 3 => 0xf0f0f0f0c0c0c0c00000000000000000f0f0f0f0a0a0a0a00000000000000000f0f0f0f0000000000000000000000000f0f00000f0f000000000000000000000f000f000f000f0000000000000000000f0000000f00000000000000000000000e0e0e0e0e0e0e0e00000000000000000c0c0c0c0c0c0c0c0000000000000000
  | 4 => 0x22aa22aa22aa22aa000000000000000022222222222222220000000000000000220022002200220000000000000000001313131313131313000000000000000011ff11ff11ff11ff000000000000000011331133113311330000000000000000111111113333333300000000000000000f0f0f0f0f0f0f0f0000000000000000
  | 5 => 0x33ff33ff33ff33ff000000000000000033333333333333330000000000000000333333333030303000000000000000003333333322222222000000000000000033333333000000000000000000000000330033003300330000000000000000003232323232323232000000000000000030303030303030300000000000000000
  | 6 => 0x77777070777770700000000000000000770077007700770000000000000000005757575757575757000000000000000055ff55ff55ff55ff000000000000000055ff55ff00000000000000000000000055555555777777770000000000000000555555555f5f5f5f000000000000000055555555555555550000000000000000
  | 7 => 0xa888a888a888a8880000000000000000a800a800a800a8000000000000000000a2a2a2a2a2a2a2a20000000000000000a0a0a0a0a0a0a0a00000000000000000a000a000a000a0000000000000000000888888888888888800000000000000008800880088008800000000000000000077777777777777770000000000000000
  | 8 => 0xaa00aa00a000a0000000000000000000aa00aa00880088000000000000000000aa00aa00000000000000000000000000aa00a000aa00a0000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a8a8a0a0a0a00000000000000000a8a8a8a8888888880000000000000000a8a0a8a0a8a0a8a00000000000000000
  | 9 => 0xaaaaaaaa000000000000000000000000aaaaa8a8aaaaa8a80000000000000000aaa8a8a8aaa8a8a80000000000000000aaa0aaa0aa00aa000000000000000000aaa0aaa0a0a0a0a00000000000000000aaa0a0a0aaa0a0a00000000000000000aa88aa88888888880000000000000000aa00aa00aa00aa000000000000000000
  | 10 => 0xc8c8c8c8c8c8c8c80000000000000000c3c3c3c3c3c3c3c30000000000000000c0ffc0ffc0ffc0ff0000000000000000c0c0c0c0c0c0c0c00000000000000000bbbbbbbbbbbbbbbb0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaa888888880000000000000000
  | 11 => 0xcccccccc000000000000000000000000cccc0000cccc00000000000000000000ccc8c8c8ccc8c8c80000000000000000ccc0ccc0c8c0c8c00000000000000000ccc0c0c0ccc0c0c00000000000000000cc00cc00cc00cc000000000000000000cc00cc00880088000000000000000000cc00c000cc00c0000000000000000000
  | 12 => 0xdd55dd55dd55dd550000000000000000dd00dd00dd00dd000000000000000000d5d5d5d5d5d5d5d50000000000000000cfcccfcccfcccfcc0000000000000000cececececececece0000000000000000cccccccccccccccc0000000000000000ccccccccc0c0c0c00000000000000000cccccccc888888880000000000000000
  | 13 => 0xeaeaeaeaeaeaeaea0000000000000000eaeaeaeac0c0c0c00000000000000000eac0eac0eac0eac00000000000000000e0e0e0e0e0e0e0e00000000000000000e000e000e000e0000000000000000000ddffddffddffddff0000000000000000dddddddddddddddd0000000000000000dddddddd555555550000000000000000
  | 14 => 0xee00e000ee00e0000000000000000000ee000000ee0000000000000000000000ecececececececec0000000000000000ececececa0a0a0a00000000000000000ecececec000000000000000000000000eccceccceccceccc0000000000000000eca0eca0eca0eca00000000000000000ec00ec00ec00ec000000000000000000
  | 15 => 0xeecce0c0eecce0c00000000000000000eecc0000eecc00000000000000000000eeaaeeaaeeaaeeaa0000000000000000eeaaeeaacc00cc000000000000000000eeaaeeaa000000000000000000000000ee00ee00ee00ee000000000000000000ee00ee00cc00cc000000000000000000ee00ee00000000000000000000000000
  | 16 => 0xeeeee0e0000000000000000000000000eeeeaaaacccc00000000000000000000eeee0000eeee00000000000000000000eee0eee0eee0eee00000000000000000eee0e0e0eee0e0e00000000000000000eecceecceecceecc0000000000000000eecceeccaa00aa000000000000000000eecceccceecceccc0000000000000000
  | 17 => 0xeeeeeeeee0e0e0e00000000000000000eeeeeeeee000e0000000000000000000eeeeeeeecccccccc0000000000000000eeeeeeeec0c0c0c00000000000000000eeeeeeee000000000000000000000000eeeee8e8eeeee8e80000000000000000eeeee8e8888888880000000000000000eeeee0e0eeeee0e00000000000000000
  | 18 => 0xf0fff0ff00ff00ff0000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0000000000000000000000000f0f00000f0f000000000000000000000f000f000f000f0000000000000000000f000f000a000a0000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeeeeeeecececec0000000000000000
  | 19 => 0xf5f5f5f5555555550000000000000000f5f5f5f5000000000000000000000000f555f555f555f5550000000000000000f500f500f500f5000000000000000000f3f3f3f3f3f3f3f30000000000000000f3f0f3f0f3f0f3f00000000000000000f300f300f300f3000000000000000000f2f2f2f2f2f2f2f20000000000000000
  | 20 => 0xfa00fa00f000f0000000000000000000f8f8f8f8f8f8f8f80000000000000000f8f8f8f8888888880000000000000000f8f0f8f0f8f0f8f00000000000000000f888f888f888f8880000000000000000f800f800f800f8000000000000000000f5fff5fff5fff5ff0000000000000000f5f5f5f5f5f5f5f50000000000000000
  | 21 => 0xfafafafaf8f8f8f80000000000000000fafafafaf0f0f0f00000000000000000fafafafac8c8c8c80000000000000000faf0faf0faf0faf00000000000000000faf0faf0aa00aa000000000000000000fac8fac8fac8fac80000000000000000faaafaaaf000f0000000000000000000fa00fa00fa00fa000000000000000000
  | 22 => 0xfcf0fcf0000000000000000000000000fcccfcccfcccfccc0000000000000000fcccfcccf000f0000000000000000000fca8fca8fca8fca80000000000000000fc00fc00fc00fc000000000000000000fc00fc00f000f0000000000000000000fc00fc00cc00cc000000000000000000fafafafafafafafa0000000000000000
  | 23 => 0xfcfcfcfcf0f0f0f00000000000000000fcfcfcfccccccccc0000000000000000fcfcfcfca8a8a8a80000000000000000fcfcfcfca800a8000000000000000000fcfcfcfc888888880000000000000000fcfcfcfc000000000000000000000000fcf0fcf0fcf0fcf00000000000000000fcf0fcf0cc00cc000000000000000000
  | 24 => 0xfef0fef0000000000000000000000000fef0f0f0fef0f0f00000000000000000feeefeeef000f0000000000000000000feccfeccfeccfecc0000000000000000fe00fe00fe00fe000000000000000000fdfdfdfdfdfdfdfd0000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf8f8f8f80000000000000000
  | 25 => 0xfefefefefefefefe0000000000000000fefefefefcfcfcfc0000000000000000fefefefe000000000000000000000000fefe0000fefe00000000000000000000fefcfefcfefcfefc0000000000000000fefcfefcaa00aa000000000000000000fef0fef0fef0fef00000000000000000fef0fef0ee00ee000000000000000000
  | 26 => 0xff00f800ff00f8000000000000000000ff00f000ff00f0000000000000000000ff00f000aa00a0000000000000000000ff00f000000000000000000000000000ff00a800ff00a8000000000000000000ff008800ff0088000000000000000000ff000000ff0000000000000000000000ff000000aa0000000000000000000000
  | 27 => 0xff888888ff8888880000000000000000ff55ff55555555550000000000000000ff00ff00ff00ff000000000000000000ff00ff00f000f0000000000000000000ff00ff00cc00cc000000000000000000ff00ff00aa00aa000000000000000000ff00ff00000000000000000000000000ff00fc00ff00fc000000000000000000
  | 28 => 0xffaaf0a0aa00a0000000000000000000ffa8a8a8ffa8a8a80000000000000000ffa0ffa0a0a0a0a00000000000000000ffa0a0a0ffa0a0a00000000000000000ffa0a0a0aa00a0000000000000000000ffa0a0a0000000000000000000000000ff88ff88888888880000000000000000ff88f888ff88f8880000000000000000
  | 29 => 0xffc8c8c8ffc8c8c80000000000000000ffc0ffc0eac0eac00000000000000000ffc0ffc0c0c0c0c00000000000000000ffc0c0c0ffc0c0c00000000000000000ffaaffaaffaaffaa0000000000000000ffaaffaa000000000000000000000000ffaafaaaffaafaaa0000000000000000ffaafaaa000000000000000000000000
  | 30 => 0xfff0f0f0000000000000000000000000fff00000faf000000000000000000000ffccffccffccffcc0000000000000000ffccffccfcccfccc0000000000000000ffccffcceecceecc0000000000000000ffccffcccccccccc0000000000000000ffccfcccffccfccc0000000000000000ffcc0000eecc00000000000000000000
  | 31 => 0xfff0faf0fa00fa000000000000000000fff0faf0aa00aa000000000000000000fff0f0f0fff0f0f00000000000000000fff0f0f0ff0000000000000000000000fff0f0f0faf0f0f00000000000000000fff0f0f0aaa0a0a00000000000000000fff0f0f0aa00a0000000000000000000fff0f0f0aa0000000000000000000000
  | 32 => 0xfffafafafffafafa0000000000000000fffafafa000000000000000000000000fff8f8f8fff8f8f80000000000000000fff0fff0fff0fff00000000000000000fff0fff0fcf0fcf00000000000000000fff0fff0faf0faf00000000000000000fff0fff0f0f0f0f00000000000000000fff0fff0aa00aa000000000000000000
  | 33 => 0xffffa8a8ffffa8a80000000000000000ffff8888ffff88880000000000000000ffff00ffffff55ff0000000000000000ffff0000ffff00000000000000000000ffff0000aa0000000000000000000000fffcfffcfcfcfcfc0000000000000000fffcfcfcfffcfcfc0000000000000000fffcfcfc000000000000000000000000
  | 34 => 0xfffff8f0fffff8f00000000000000000fffff0f0fffff0f00000000000000000fffff0f0aaaaa0a00000000000000000fffff0f0aa00a0000000000000000000fffff000fffff0000000000000000000fffff000ffffa0000000000000000000ffffccccffffcccc0000000000000000ffffc0c0ffffc0c00000000000000000
  | 35 => 0xffffffff330033000000000000000000ffffffff0a0a0a0a0000000000000000ffffffff030303030000000000000000ffffffff000f0f0f0000000000000000ffffffff000000000000000000000000ffffff00ffffaa000000000000000000fffffcfcfffffcfc0000000000000000fffff8f8fffff8f80000000000000000
  | 36 => 0xffffffffaaaaaaaa0000000000000000ffffffffaa00aa000000000000000000ffffffffaa00a0000000000000000000ffffffffa000a0000000000000000000ffffffff888888880000000000000000ffffffff880088000000000000000000ffffffff555555550000000000000000ffffffff333333330000000000000000
  | 37 => 0xfffffffffa00fa000000000000000000fffffffff0f0f0f00000000000000000fffffffff000f0000000000000000000ffffffffee00ee000000000000000000ffffffffe000e0000000000000000000ffffffffcccccccc0000000000000000ffffffffcc00cc000000000000000000ffffffffc0c0c0c00000000000000000
  | 38 => 0xfffffffffff0f0f00000000000000000ffffffffff00f0000000000000000000fffffffffcfcfcfc0000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8edc1d9ffffffc0fcfcf003cf878e1d9d9ffffffc0fc00f3c3cf8781fc03fffffffc003fff0003fff8003fffffffffc000000fffffff
  | 1 => 0x9e3efefffffffc3fc03fc7ff3ff9e3dfdfffffffc3fc03f3ffcfff9e3c7c7ffffffc3fc03f03fc07f9226e6e7fffffc30c031c7c73f8
  | 2 => 0x20408080000000c001c004003800244048000000000c1c100043809efc7dfffffffc3fcfff03fcfff9e3fff7ffffffc3fc03fffffc7f
  | 3 => 0xae5c9c9ffffffccfc1cf043c387a246e6e7fffffcc0c1c1c7c73f8a2459d9ffffffcc0c1c13c3cf87a2448487fffffcc0c1c10404380
  | 4 => 0xae9d9d1ffffffccfce0f3c3cc07a4899d9ffffffcc30e023c3cf87be7cfcfffffffcffc1ff07fc3ffb264e4e7fffffcf0c1f107c43f8
  | 5 => 0xa5414900000000cc1cd0034386004000800000000001c00000380a6cd8d8ffffffcc3cfc33c0cf81bebdfd7ffffffcffce3f3ffcc7f
  | 6 => 0x20c18180000000c00fc03c00f8020018000000000c000003c000000edd1d980000000fcfcf383cf870c9919180000000f0e0e3838c07
  | 7 => 0x2edd1918000000cfcfcf3838c072edc1490000000cfcfcf00343862edc0000000000cfcfcf00000002e019c00000000cfc0003c3c000
  | 8 => 0xff3efe7ffffffffff03fc7ff07ff326e667fffffff0f031c7c7078f122e6e7fffffff03030c7c73f8aedd9d9ffffffccfcfcf3c3cf87
  | 9 => 0xa5454d00000000cc1cd03b43f6024444c000000000c1c103843f0004000800000000001c00000380f366a6a7fffffff0f1f1c447388
  | 10 => 0x73640000000003f0f1f1000000061428280000003c031c0c403380536666e000000330f1f1c3c73f851226260000003303030c3c3078
  | 11 => 0xff7efefffffffffff1ffc7ff3fff366e6e7fffffff0f1f1c7c73f873666260000003f0f1f1c3c3078736444c0000003f0f1f103843f0
  | 12 => 0x7fbc0000000003fffe3f0000000f5abefeffffffff33e32ffcfff9f5abbfbffffffff33e32fc7ff8ff5abab2ffffffff33e32fc4bc09
  | 13 => 0x7723ee60000003f3f030ffcf07861c38380000003c03fc0fc03f80f7efafaffffffff3fff3fc4ff89ffbfff7ffffffffffe3fffffc7f
  | 14 => 0x81010100000000c000c0030006000000000000000000000000000f7efefeffffffff3fff3ffcfff9
  | 15 => 0x81010100000000c000c0030006000000000000000000000000000024444c000000000c1c103843f0000040400000000000000380070
  | 16 => 0x81050500000000c000c03b0076081040400000000c000c0380070081010100000000c000c0030006000040400000000000000380070
  | 17 => 0x4000000000000001c00000000004000000000000001c00000000004000000000000001c00000000000000000000000000000000000
  | 18 => 0x4040400000000001c00380070000040400000000000000380070085010100000000c01cc0030006004000800000000001c00000380
  | 19 => 0xa5400000000000cc1cd00000000a1054500000000cc00c03b4076081050500000000c000c03b0076004000800000000001c00000380
  | 20 => 0xfb76f6f7fffffffcf1fdc7f73fe0a5454d00000000cc1cd03b43f60a5440400000000cc1cd03800700a5410100000000cc1cd0030006
  | 21 => 0x81010100000000c000c0030006a2448487fffffcc0c1c104043809e3c7c7ffffffc3fc03f03fc07f000000000000000000000000000
  | 22 => 0x10000000000000000380000000810100000000000e003800c0000800000000000000e000000000000100000000000000003800000
  | 23 => 0xc9800000000000f0e0e00000000c0118000000000f00003838000081110100000000c000c383000600800000000000000e000000000
  | 24 => 0xedd1d980000000fcfcf383cf870c9919180000000f0e0e3838c070c9800000000000f0e0e00000000c9810100000000f0e0e0030006
  | 25 => 0xf5abab2ffffffff33e32fc4bc0961838300000003c03e00fc03c00f5abab2ffffffff33e32fc4bc092cd99998000000cf0fce3c38f87
  | 26 => 0xffbfff7ffffffffffe3fffffc7ffdbbbb3fffffffff3e3efc7bc0ffdbbab2fffffffff3e3efc4bc09
  | 27 => 0xa5454d00000000cc1cd03b43f60a5400000000000cc1cd0000000004000800000000001c00000380000040400000000000000380070
  | 28 => 0xc9800000000000f0e0e00000000c9919180000000f0e0e3838c0700814140000000000e003b80c7000810100000000000e003800c00
  | 29 => 0x1000000000000000038000000001000000000000000038000000c9959580000000f0e0e3bb8c770c9840400000000f0e0e0380070
  | 30 => 0xad400000000000ccfcd000000000c10180000000000fc03800f8000c10100000000000fc03800c0000c00000000000000fc00000000
  | 31 => 0xc0118000000000f000038380000c0118000000000f000038380000ad555d00000000ccfcd3bb4ff60ad501000000000ccfcd3800c00
  | 32 => 0x140400000000000003b800700cd919980000000f0fce3838f870cd800800000000f0fce00003800c9919180000000f0e0e3838c07
  | 33 => 0xe0000000000000fc00000000000e5518000000000fc1cd38380000e015c000000000fc0003bbc00000c141c0000000000fc03b80ff0
  | 34 => 0xedc00000000000fcfcf00000000e115c500000000fc00c3bbc0760e1010100000000fc00c00300060e015c400000000fc0003bbc070
  | 35 => 0xedc40400000000fcfcf03800700edc00000000000fcfcf00000000edd19180000000fcfcf3838c070edc00000000000fcfcf0000000
  | 36 => 0x41020200000003003000c0030004100000000000300300000000000edd5dd80000000fcfcf3bbcff70edd59580000000fcfcf3bb8c77
  | 37 => 0xdf3c7c7fffffff3ff03f03fc07f51226260000003303030c3c307851200000000003303030000000050026000000003300000c3c0000
  | 38 => 0xf366e6e7fffffff0f1f1c7c73f87162e2e0000003f031f0c7c33f861428280000003c031c0c403380536666e000000330f1f1c3c73f8
  | 39 => 0xf5abab2ffffffff33e32fc4bc0975a80000000003f33e320000000f5abab2ffffffff33e32fc4bc0961838300000003c03e00fc03c00
  | 40 => 0x491212100000030c300cc03300641020200000003003000c003000ffbfff7ffffffffffe3fffffc7ff5abeb6ffffffff33e32ffcbc79
  | 41 => 0x414202000000030031c0c003000593272700000033c303cc3f307e593010100000033c303c003000651226260000003303030c3c3078
  | 42 => 0x516000800000033031f00000380495212900000030c31ccc0333864b5602000000030cf1cdc003000414202800000030031c0c003380
  | 43 => 0x5b7672700000033cf1fdc3f307e5b7662600000033cf1fdc3c30785b7410100000033cf1fd0030006516262e00000033031f0c3c33f8
  | 44 => 0x41830300000003003e00f803c0041820200000003003e00c00300041810100000003003e003800c005b7676f00000033cf1fdc3f73fe
  | 45 => 0x51a00000000003303e3000000004d9b1b180000030f3e0ef83bc074d9a02000000030f3e0ec003000499353500000030c3e0cfbb3c76
  | 46 => 0x5db810100000033f3e3e00300065db800000000033f3e3e000000051a36360000003303e30fbc3c7851a10100000003303e303800c00
  | 47 => 0x5dba62600000033f3e3ec3c30785db919180000033f3e3e3838c075db850500000033f3e3e03b00765db800000000033f3e3e0000000
  | 48 => 0x41c30380000003003fc0f803f80fdbbfb7fffffffff3e3efffbc7f5dbb7b780000033f3e3efbfbc7f5dba72700000033f3e3ec3f307e
  | 49 => 0x51e00000000003303ff0000000051236260000003303030fbc30784fde02000000030fffcfc0030004ddb1b980000030f3fcef83bf87
  | 50 => 0x5dfb7bf80000033f3ffefbfbfff5df800800000033f3ffe000038051e363e0000003303ff0fbc3ff851e10180000003303ff03800f80
  | 51 => 0x5fff7ff80000033ffffffbfffff5fff7b780000033ffffffbfbc7f5ffc00000000033fffff00000005e037c000000033fc000fbfc000
  | 52 => 0x60038000000003c00000fc0000060038000000003c00000fc0000060038000000003c00000fc0000060000000000003c000000000000
  | 53 => 0x61038200000003c03000fc0300061038200000003c03000fc0300061000000000003c03000000000061000000000003c030000000000
  | 54 => 0x61c10100000003c03fc03800c0061c00080000003c03fc0000038061c00000000003c03fc0000000061838300000003c03e00fc03c00
  | 55 => 0x68139010000003cc000cfc30006f5ebab2ffffffff33ff2fc4bc0961c38380000003c03fc0fc03f8061c20200000003c03fc0c003000
  | 56 => 0x60000000000003c00000000000060000000000003c00000000000069d01010000003cc3fcc003000669139210000003cc300cfc33006
  | 57 => 0x6b000000000003ccf00000000006813d050000003cc000cffb007661c04040000003c03fc003800706003c040000003c00000ff80070
  | 58 => 0x6bd7d7d0000003ccffcdffb7ff66bd40000000003ccffcd00000006b57d6d0000003ccf1cdffb73f66b540000000003ccf1cd0000000
  | 59 => 0x68139010000003cc000cfc3000661c00080000003c03fc0000038061c00000000003c03fc0000000060038000000003c00000fc00000
  | 60 => 0x6dd91998000003cf3fce3838f876dd91918000003cf3fce3838c076d9b9b18000003cf3e0efc3bc076c011800000003cf00003838000
  | 61 => 0x71200000000003f03030000000070026000000003f00000c3c00006ddb9b98000003cf3fcefc3bf876ddb1b18000003cf3fcef83bc07
  | 62 => 0x71226260000003f03030c3c307871204040000003f03030038007071200000000003f03030000000071200000000003f030300000000
  | 63 => 0x71620280000003f031f0c00338071600080000003f031f000003807123e260000003f03030ffc307871238000000003f03030fc00000
  | 64 => 0x71e36360000003f03ff0fbc3c7871e262e0000003f03ff0c3c33f871e26260000003f03ff0c3c307871e00080000003f03ff00000380
  | 65 => 0x7b77f6f0000003fcf1fdfff73fe7b740000000003fcf1fd00000007933f270000003fc303cfff307e71e3e3e0000003f03ff0ffc3ff8
  | 66 => 0x7e000000000003ffc00000000007dfb7b78000003ff3ffefbfbc7f7dbbfb78000003ff3e3efffbc7f7db80000000003ff3e3e0000000
  | 67 => 0x7e13fc50000003ffc00cfffc0767e13fc10000003ffc00cfffc006fe3fff7fffffffffc03fffffc7f7e03fc00000003ffc000fffc000
  | 68 => 0x7f03fe00000003fff000ffff0007f03fc00000003fff000fffc0007e9bfd18000003ffce0efffcc077e03fc00000003ffc000fffc000
  | 69 => 0x7f23fe60000003fff030ffff0787f23fe60000003fff030ffff0787f205440000003fff03003b40707f200000000003fff0300000000
  | 70 => 0x7ffc0000000003ffffff00000007fc3fc80000003ffffc0fffc3807fbbff78000003fffe3effffc7f7f33fe70000003fff03cffff07e
  | 71 => 0x7ffe8280000003ffffffc4033807ffc1490000003ffffff0034386fffc8487ffffffffffff0404380fffc1d9fffffffffffff003cf87
  | 72 => 0x7ffc1010000003ffffff00300067ffc0000000003ffffff0000000ffffab2ffffffffffffffc4bc09fffee6e7ffffffffffffc7c73f8
  | 73 => 0x7ffc54d0000003ffffff03b43f67ffc0080000003ffffff00003807ffc0000000003ffffff00000007ffc0000000003ffffff0000000
  | 74 => 0x7ffc0000000003ffffff00000007ffd1918000003ffffff3838c077ffd0100000003ffffff3800c007ffc0000000003ffffff0000000
  | 75 => 0x7ffe0280000003ffffffc0033807ffe6260000003ffffffc3c30787ffe0200000003ffffffc0030007ffd0180000003ffffff3800f80
  | 76 => 0x7fffe260000003ffffffffc30787fff8200000003fffffffc030007fff7b78000003fffffffbfbc7f
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x100100002480000484000000000006100000000c246840000000007e07c0036ff0003dff00000000001ffc000000ddfffbf
  | 1 => 0x38ebac35403747dd37b0000000038e79c3540370efc6df0000000038e18c35403702d805b00000000082a201040114705360
  | 2 => 0x40020040810004042000000000040020040810004042000000000039e19c35427f02d84df0000000038f1cc35403792da85b
  | 3 => 0x400200408100040420000000000400a204081004505320000000004006104081000c24684000000004002004081000404200
  | 4 => 0x8000008208002000000000000008006108208002c246840000000078e38c75c13706dc25b0000000048220050c1110604240
  | 5 => 0x14106104883480c24684000000014106104883480c2468400000000c00200c28900240420000000000b8e18cb7483722d805b
  | 6 => 0x1c10610ca8b482c2468400000001c00600ca89002c2420000000001c10610ca8b482c24684000000018104108a0a482820484
  | 7 => 0x1c10410ca8b48282048400000001c10610ca8b482c2468400000001c10000ca8b48200000000000001c00600ca89002c24200
  | 8 => 0x38e18c35403702d805b00000000082000104011020004000000000000a20000000450532000000001c10610ca8b482c24684
  | 9 => 0x26aab2954d1954795372000000024a2a2150d191470536000000002420a214091804505320000000004002004081000404200
  | 10 => 0x24a200150d191020004000000002420a214091804505320000000024a2a2150d1914705360000000020a28211050914301160
  | 11 => 0x27aebad75d1b747dd37b000000024a2a2150d1914705360000000024a282150d1914301160000000024a2a2150d1914705360
  | 12 => 0x4bce002b76c37220004000000004945ae6a32c22f54fb29000000049456d6a32c22bc6ee8d000000049450c6a32c22b04a809
  | 13 => 0x6de7ae7f3fdb3f74fb6900000006c61a63c2bd80f507b2000000004d452c6e3ad22b44ea0900000004bcf1ceb76c37b2da85b
  | 14 => 0xfffffffa0208210010804101120fffffff92185180c024c08b0496fffffff9010410080248082048400000006de7ae7f3fdb3f74fb69
  | 15 => 0xfffffffb238d390c12cc49b15b6fffffffb030c310812c849215a4fffffffa6aab2954d1954795372fffffffa2aa9291450954391172
  | 16 => 0xfffffffb2bad391c52dd4bb15f6fffffffb2ba9291c52dd4391172fffffffb2ba5191c52dd0ab04d6fffffffb2bad391c52dd4bb15f6
  | 17 => 0xfffffffb4308214893c84101120fffffffb4304114893c80820484fffffffb4300014893c80000000fffffffb420e214891804d25320
  | 18 => 0xfffffffb6ba9295cd3dd4391172fffffffb6aaf295cd1954fb5372fffffffb6385194c93cc08b0496fffffffb430e314893c84d257a4
  | 19 => 0xfffffffb6ba0015cd3dd0200040fffffffb6baf395cd3dd4fb57f6fffffffb6baf395cd3dd4fb57f6fffffffb6bae315cd3dd4f257e4
  | 20 => 0xfffffffb6baf395cd3dd4fb57f6fffffffb6baf395cd3dd4fb57f6fffffffb6ba9295cd3dd4391172fffffffb6ba5195cd3dd0ab04d6
  | 21 => 0xfffffffd35d5de2d266e98fac9ffffffffc74d3ce65a52694dea1bfffffffc3cf1ce35643792da85bfffffffc34d1ce25242690da81b
  | 22 => 0xfffffffdb4d5ceaf2c26b8fa81bfffffffd8514528a2e48b822c84fffffffd8504128a2e482820484fffffffd8414428a2c00b822800
  | 23 => 0xfffffffdb5c002af2e6e2000000fffffffdb01582af0800b8f8000fffffffdb5d5deaf2e6eb8fac9ffffffffdb5d5deaf2e6eb8fac9f
  | 24 => 0xfffffffdf5d7deefaf6ebcfee9ffffffffdb5d5deaf2e6eb8fac9ffffffffdb5d1ceaf2e6eb0da81bfffffffdb5c51aaf2e6e28b0496
  | 25 => 0xfffffffd9554d6ab2e6ab86ac8dfffffffd8514528a2e48b822c84fffffffcb4d1cea72c26b0da81bfffffffdf5d7deefaf6ebcfee9f
  | 26 => 0xfffffffe061863003480d103920fffffffdbdf5debf6e7fbafacdffffffffdb5d5deaf2e6eb8fac9ffffffffdb5d0c6af2e6eb04a809
  | 27 => 0xffffffff7fffff7df7ffdffffffffffffff7ff1cf7df7ff92da85bffffffff77dfff6db7eeddfffbffffffffe3ef9ef3574b7d3db97b
  | 28 => 0xffffffffbfe003bf7eff2200040ffffffffb7ddffaf3eeef9fbdbfffffffffafbd7b9e7eddfbb3df6ffffffff871c738a3ec8f923da4
  | 29 => 0xffffffffc61e63cabd80fd27b20ffffffffc01e03ca8900fd24200ffffffffbffdffbf7efffbfbdffffffffffbfe92bbf7eff6391172
  | 30 => 0xffffffffefa003deffdd2200040ffffffffc71e73cabfc8fd27fa4ffffffffc71453cabfc8b822c84ffffffffc70003cabfc82000000
  | 31 => 0xfffffffff6dfefefbda6fdffb3bfffffffff01f83ef8900fdfc200ffffffffefbf7bdeffddffb7ff6ffffffffefb453deffddba22cc4
  | 32 => 0xfffffffffeffeffffdb7ffffb7bfffffffff7dfffefbfeefdfffbffffffffff7ce33efbfee6d257a4fffffffff7dfffefbfeefdfffbf
  | 33 => 0xfffffffffee003fffdb72200040fffffffffbb583ffdbddbaf8040fffffffff81f83ffc900fffc200fffffffffffffffffffffffffff
  | 34 => 0xffffffffffe003ffffff2200040fffffffffffffffffffffffffffffffffffffe51bffffff2ab04d6fffffffffeffeffffdb7ffffb7b
  | 35 => 0xfffffffffff9effffffff3db97bfffffffffff863fffffff303960fffffffffff5dfffffffbafacdffffffffffff1cfffffffb2da85b
  | 36 => 0xfffffffe061863003480d103920fffffffe0608230034804101120ffffffffffffffffffffffffffffffffffffffdfffffffffbfbdff
  | 37 => 0xfffffffe3ee18f3574b702d805bfffffffe3ef9ef3574b7d3db97bfffffffe3ee0033574b70200040fffffffe381983354000d3d8000
  | 38 => 0xfffffffe7efbef75f5b7d7dfb7bfffffffe7efbef75f5b7d7dfb7bfffffffe461a6340b580d507b20fffffffe7efbef75f5b7d7dfb7b
  | 39 => 0xfffffffebef0c7b77cb7b24a849fffffffebee003b77cb72200040fffffffe9658e7a33ca2f14b929fffffffe861863823c80f103920
  | 40 => 0xffffffff279d7b0c36ccd9b3db6ffffffff071c730836c8d923da4fffffffebef9efb77cb7f3db97bfffffffebef9efb77cb7f3db97b
  | 41 => 0xffffffff47186348b7c8d103920ffffffff3ffdff3d76ffdbfbdffffffffff3fe51b3d76ff0ab04d6ffffffff3ffdff3d76ffdbfbdff
  | 42 => 0xffffffff7fee337df7ff4f257e4ffffffff77dfff6db7eeddfffbfffffffff6fb8635cf7ddd303960ffffffff471e7348b7c8dd27fa4
  | 43 => 0xffffffff7ffdff7df7ffdbfbdffffffffff7ff9ef7df7ffd3db97bffffffff7ff5df7df7ff9afacdfffffffff7fffff7df7ffdffffff
  | 44 => 0xffffffff871c738a3ec8f923da4ffffffff8718638a3ec8f103920ffffffff8714538a3ec8b822c84ffffffff7fffff7df7ffdffffff
  | 45 => 0xffffffffbfe003bf7eff2200040ffffffffb7ddffaf3eeef9fbdbfffffffffb7d863af3eeef103920ffffffffafbd7b9e7eddfbb3df6
  | 46 => 0xffffffffbfe51bbf7eff2ab04d6ffffffffbfe003bf7eff2200040ffffffffbffdffbf7efffbfbdffffffffffbff453bf7effba22cc4
  | 47 => 0xffffffffbff9efbf7efff3db97bffffffffbff5dfbf7effbafacdfffffffffbfed3bbf7eff6bb15f6ffffffffbfec33bf7eff6b215e4
  | 48 => 0xffffffffc71e73cabfc8fd27fa4ffffffffbffdffbf7efffbfbdffffffffffbffdffbf7efffbfbdffffffffffbffdffbf7efffbfbdff
  | 49 => 0xffffffffffe003ffffff2200040fffffffffeffeffffdb7ffffb7bfffffffffff863fffffff303960fffffffff7dfffefbfeefdfffbf
  | 50 => 0xfffffffffffffffffffffffffffffffffffffee33ffffff6f257e4ffffffffffffffffffffffffffffffffffffffe73ffffffff27fe4
  | 51 => 0xffffffffffffffffffffffffffffffffffffffdfffffffffbfbdffffffffffffe003ffffff2200040fffffffff81f83ffc900fffc200
  | 52 => 0xffffffffc31e33ca9bc8fd257a4ffffffffc11e13ca8b48fd24684ffffffffc01e03ca8900fd24200ffffffffc00e03ca89006d24200
  | 53 => 0xffffffffc71e73cabfc8fd27fa4ffffffffc61e63cabd80fd27b20ffffffffc60e23cabd806d25320ffffffffc60003cabd802000000
  | 54 => 0xffffffffc71453cabfc8b822c84ffffffffc70e33cabfc86d257a4ffffffffc70003cabfc82000000ffffffffc71e73cabfc8fd27fa4
  | 55 => 0xffffffffe19f1bce8b4cfdb4696ffffffffd750c7ebbfeab04a809ffffffffc71e73cabfc8fd27fa4ffffffffc71863cabfc8f103920
  | 56 => 0xffffffffeaae23ded9956f25360ffffffffeaa003ded9952200040ffffffffe7851bcebfcc28b0496ffffffffe79f7bcebfccfdb7fb6
  | 57 => 0xffffffffeeae23defd956f25360ffffffffebbf3bdedbddffb57f6ffffffffefa92bdeffdd6391172ffffffffeabf2bded995ffb5372
  | 58 => 0xffffffffefbf7bdeffddffb7ff6ffffffffefa003deffdd2200040ffffffffefbf7bdeffddffb7ff6ffffffffefa003deffdd2200040
  | 59 => 0xfffffffff5dfdfefaf6efdfee9ffffffffff7dfffefbfeefdfffbffffffffff7d1cfefbfeeb0da81bfffffffff4dfcfefad26fdfea1b
  | 60 => 0xfffffffff7dfffefbfeefdfffbffffffffff7d5dfefbfeeb8fac9ffffffffff7dfffefbfeefdfffbffffffffff01f83ef8900fdfc200
  | 61 => 0xfffffffffee003fffdb72200040fffffffff81f83ffc900fffc200fffffffff7dfffefbfeefdfffbffffffffff7ddffefbfeef9fbdbf
  | 62 => 0xfffffffffeffeffffdb7ffffb7bfffffffffeef2bfffdb76fb5372fffffffffeee23fffdb76f25360fffffffffeee03fffdb76f24240
  | 63 => 0xfffffffffffe73ffffffff27fe4ffffffffffee33ffffff6f257e4fffffffffeffeffffdb7ffffb7bfffffffffefe03fffdb7ff24240
  | 64 => 0xfffffffffffdfffffffffbfbdffffffffffffffffffffffffffffffffffffffff9effffffff3db97bffffffffffee33ffffff6f257e4
  | 65 => 0xfffffffffffffffffffffffffffffffffffffe003ffffff2200040ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 66 => 0xfffffffff80e03ffc9006f24200fffffffffffdfffffffffbfbdfffffffffffffffffffffffffffffffffffffffe003ffffff2200040
  | 67 => 0xfffffffffbbfbbffdbddfffd7f6fffffffff99f9bffcb4cfffc696fffffffff8ffcfffc937fffea5bfffffffff81f83ffc900fffc200
  | 68 => 0xfffffffffe1fe3fffd80ffffb20fffffffffe1fa3fffd80fffd320fffffffffddfdfffef6efffee9ffffffffffcdfcfffed26fffea1b
  | 69 => 0xffffffffffffffffffffffffffffffffffffeffeffffdb7ffffb7bfffffffffeef2bfffdb76fb5372fffffffffeee23fffdb76f25360
  | 70 => 0xffffffffffe003ffffff2200040ffffffffff1fb3ffffc8fffd7a4ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 71 => 0xffffffffffea23ffffff6705360ffffffffffe613ffffff2e246c4ffffffffffe203ffffff2604240ffffffffffe013ffffff22004c4
  | 72 => 0xffffffffffe51bffffff2ab04d6ffffffffffe413ffffff2a204c4fffffffffff0c7ffffffb24a849ffffffffffea23ffffff6705360
  | 73 => 0xffffffffffef3bffffff6fb57f6ffffffffffee33ffffff6f257e4ffffffffffee23ffffff6f25360ffffffffffe823ffffff6301160
  | 74 => 0xfffffffffff863fffffff303960fffffffffff5dfffffffbafacdffffffffffff453ffffffba22cc4fffffffffff1cfffffffb2da85b
  | 75 => 0xfffffffffffe73ffffffff27fe4fffffffffff9effffffff3db97bfffffffffff863fffffff303960fffffffffffe73ffffffff27fe4
  | 76 => 0xffffffffffffefffffffffffb7bfffffffffffe63ffffffff27b60fffffffffffdfffffffffbfbdff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x3ecc44c3
  | 3, 0 => 0x91b5d2c91488b692c86473a58c4484863a9587247f258c44a481354c44f48dc31686d46ea59128848dc3146844863a9826d4863a9488248dc315471471a58c448491b752c8a47cab0c4524803ecc45247fbf4c452469ae8a8524
  | 4, 0 => 0x91b752c881d2c41b4963113d64cd152188a4b1b6eb30a8435863617454292bd9b4963113d618fb6d1889eb1b81358c45258db752c831d2b69aa963113d646df6ea5922b126d258c44f58d3412c6227ac6e18eb561c95faf76e9bcc4b1b6eab11062589b692c6227aba1ac963112164cfd56188a4b0c6d258b84f58da590662242c6dfa6d31149636d1561c8a4b166d250c44f58db5d4862292c51baac311496370c8228d22ada4b1889e1c57e3692c62292c6e18c32a10d629044b188a4b266b2b0c4525
  | 4, 1 => 0x8dc31d6a4412b4574b32a149636e64b18890ad64b22cc44858db45826d292c31b4c12a13d5f6da4b1889eb1681368c44f597bf55062292bedeeda3114965cfc3114890b1b6ea58ba4a5973f4c44f242c6dba962d935400fb6d1889e91b863d5607157f3f52c62292b91c496311215f2963114890b1b68a9104525863757854292bedbada3113d618f34b1649eb2672258c448586b692c6227ac6e187a2a10d5ba964421c74af74b188944858dbf55062252c99a26c311215f0da4b188a4afb6d254c4525
  | 4, 2 => 0x11475a58c448587b757454292bf5b4963113d650fd3114890b1b7ea88c45257db69a06227ac6e18b936949636963f968a4af76ea58c44d588b692c5e27abf5eea831149636dd4295086b238c3752c9158db594862292bc1b4963113d5eedd5818894ada6b258c44f5863692c86312bf52c8b311216370c75b04dab236eb492c9158db595891312c31dc963113d61902491889eb2668ab0c43c58db915862242c31b49637189618dd5d1509cb1b81354c4525
  | 5, 0 => 0x8dc31ba96488fd9eedd4b188a44a6934312c822d1499faf74b188a44869545a02dd31149a370c6ea91045268dc30d8622d121a36d34b188a4436863759ac12a149a4f0c6ea58dc626863cdb4963113da550c6ea58e852600369a0963113d646d14b188a448668ae92c6229121a18da4b1889e2068dc31babd2a149a4cd14b188a43960046dfadd379896370c6eab0c44367ebddba622a149a370c6eac0c4406863692c622d13da5cd14a988a448684bddba9631149a370c6eab0ea626863692c62278b9a590c4b1e0c45268db45486229121a36fd6eac0c44a600431b46227881636d155a58c4526
  | 5, 1 => 0x72389ba9631149a370c62258b45268dc15ba9631149a18d14b22cc44868dbb12c6229121a18dd5f258c05268dc31baa34b245a18da4b248c44f6973f5eedd31149a470c6ea58ea52695c312c7a31149a36d64b244c448693b75ac963113da370c61b04a85268637574962b9498012e7e374c45258dc312c7a39149a18dd60a2ca85268db452c6224099a370c5caa0c45268dc316c963d149a371681374c45268dbe9ba9631149a370c61a58c4436863758a9631149a4cd14b188903c68db69aa9631149a38fd6ea58c4526863752c8e31149a18dd4aa3cc45268dbf5ba9631135801146ea58c4525
  | 5, 2 => 0x863757496488e99bad64b22cc45268630d749631149a470c6ea992c91691b7dba9631149a36fb6eb68c452697b45509631149a36fd4b244c448693bf5ba963113da5b0c4b1e8c4526863712c6227921a4d0c6eab0c43c68dc31e6962c949a36df4b188a448697431ba95488e9a36fd31150a448691c6e1cdd4b245a5cd14b1889e4868dbf5ba962e949a5cfd6e988a44f6004312c622782164add6b258c4526933452c6229115a18dd56a58be526913452c6229121a18dd5d2cca8526863697c9631149a370c6c9b0c44868db452c82290e5a370c6eb04da52686409b4963113da370c5c950a4486
  | 5, 3 => 0x3452c8b31121636d64b1889e4868db452c7229121a36dd69259223a69746dfa6229121a470e863752c9166d3452c9531149a36d14b188a43e68dc31a26c311218011b7db68c45258db59589631149a550c6e9b0be526923452c6229121a28dd4b188a4486944312c7a31149a36d156188903c68dbf5ba9b31149a18da4b24cc44f68db752c88310e9a4cd64b188a44868dc312c8d2d121a36dd6b259005268dc31bab038989a18da4b1889e0168da58f47731149a18da68a58c44f68dbc5ba962c149a4d0c6ea58e45260046dacac31149636dd6b259223a693bf1ba9631149a36e66ea58c4526
  | 5, 4 => 0x933f52c6229121a36db6b258c4526004a1fadd31149636e96ea58c44468dc312c7a3110da36fd4b188944868dbf5baae31149a36fd6e988c25267ebddbab031149a370c6ea44a84368dbf5ba96488e9a36d14b234c44868db452c70311499fadd4b22cc4526863692c6227821a2d0c6d258c44f68dc31bac12b149a36dd4b188a43768b3752c8b31121a64f76ea58c45268dc31b4c12a1498010c6d2589e2e58dbedb49631149a36d659a58c45268dbc5ac962d149a36d65ca58c45268dc5a04da31149a18dd5da58c45268dc59ba9a31149a18da4b188b24f68dc312c7a31141a18c74b1e8c4526
  | 5, 5 => 0x8dbf5669631149a37176ea90c4526003692c6227805637166eab1226268dc312c6d2d149800da68a58c44f58dc31baac39149a18dd5cadca85268dc25ba962d949a36fc4b188a448691b75a296488e9a230c6d258c44f68dc31dc9631149a4cd14b244c44868dc32049231149a18963d988b448695375ac962f949a36fd4b1889e4868db595096311499a29631148903368dc31926b31149a370c64a4cc4526954312c7a2f949a18dd65258c452686375789631149a36dd4b220c44868dc31baa54b245a36d160acca85268dc31827a2a149a36d64b188a43968dbf5baa631149a18dd5d150a4436
  | 5, 6 => 0x93431bac12a149a18da4b188a84f691c59ba96488e9a36fd6e988ae52686369a0963113d9a2ba59a58c45268db592c7a31149a36d14b188a04868db5d4c9631149a18ba4b1e8c45268d431b4963113da370c72a58c44868636982963113da36d14b188a2486863752c912f941a5d0c4a9e8c45260046dfaa831149637166ea90c45260048e1cdd4b245650d14b188a44868db454496311498011b689b0c4485863652c6228121a36da6b258c45268b375b4963113da36dd4b1fcc45268dba5ac9631121a10fd6ea58c4526863752c8c31149a36d656188a4486863692c943113da36fd6eafcc4526
  | 5, 7 => 0x93459baac31149a46dd69258c45268da59047e2d149a370c64258c45268db45825429121a36d156188a43b68dbf5b49631149a18da4b188bc4f68dc32049331149a36c64b1e8c45268dbf55862291219b4d04b254c45268db452c622410da370c59a59045268625916622d121a370c5ca5904526934312c622906da0cfd6ea58c45268db81ba9631149a36ef6ea58c45268dc31ba9648905a36d14b1d4c44868dc312c7c311218011b72258c4485953f5ba962f949a36dd4b20cc452691b75ac96311499bad65d258c45268dbf5509631149a36dd6aa58c452600459b4963113d636d14b1b4c4526
  | 5, 8 => 0x8dc1dba9631129a4f0c6eb04a84f698b75a89631149a36dd4b1dcc45266eb69a0963113da46fd6ea58c45267eb75749631149a18dd4b234c25268dc3166ac31149a36e44b188a44866ea59108731149a36fd4b1e8c452693431ba6c31121a370c4b1c4c44868dc5a026229121a4cd14b1889e48695431bab02f8f1a370c6ea59044368cc31baba2a149a5b0c6ea59223a68ec31bac12a149a4d0c6ea90c45268db7dba96488e9a37164b208b452693345589631149a610c6eae8a8526953452c5f291219d0dd6b258c45266eb4582ba2a149a370c6eb3ca84360046dba96440e96370c79a58b4526
  | 5, 9 => 0x2370c6d258b8526
  | 6, 0 => 0x8dc312c7a3114840f1b863754c96488e9e370c6ea992c62293c6e18dd56188903c78dc31b2963112078f1b6fb752c62290e9e370c6ead52c622938024edd4b1889e0160046da2964898890c0093b75a2963113da18dd5d258c45a293c6da2c14b188a44878db452c622912000f1b6eb452c6230149e36dd68a812c62293c6dbad64b188a42e78dc31ba963a188a4f1b86375389631149e370c6eb04a85227bc6e18963d188b45278dc31baa63114878f0c6eae92c62290b9c00dd31148401c00346e18dd4b188a40e70046dbad63114840d2a6eb452c622f949e370c6caa12c6229380236dd290b8400168dc31bcdd4b188a4e008db75a252170818012386374c45210300218dd5d188a4206
  | 6, 1 => 0x86375b896311489ef1b6eb592c6229025c011b8b258a42e02b4aa370c6ea59223a78ec31bac14b188a4f1b8b3752c9131121e4f1b6eb592c62293c6e18dd67b04a85278dc31ba963914890e0096c31ba96290b98011b86258602e02b46e18dd58258c443786375b4964a988a4f1b68a58c45429121e370f6ea58c45221b80236d14b188903068dc31bab0310f000f23863752c6229081c010c6ea59165217346e18dd4b188a43e798431baba4b188a4f1b863752c6229109dbad160ae92c62293c6e18dd4b1a0c452792431ba963114890f2e6eb452c622913dc011b86258c45211b0025d1b7eb74c45268dc31c2dd4b188a4f2d863752c62290e9e370c6eb3d2c6221bc6e2cdd4b188a4267
  | 6, 2 => 0x8dc31ba9646968a4f1b7eb752c622900dc011b8b374a42e10346e18dd60a58ae5278dc31ba963114818e008db592c622d149a370c813692c62293802370c6e8c05c20693c31bac14b1889ef2a8637560962f949e370c6eaa52c62293c6e18dd4d258c45278dc31ba9633188a4f0c6eb0574622a149e36fd6ea58c452183c6e18dd60a59045278dc31ba9637188a4f2e8dbf5ba9631149e18dd4b1d4e662293c6da2964a988a44878dc31ba96311480cf2685b752c6229121e370c76b752c62293c6dbad14b1a4c45278dc31b49649188a4f1b863752c6229021e370c6ea9d2c62293c6e18dd50188a852700431ba964598890c008dc312c6f31015a36fd6ea5922622938023f0c6ea58a42e6
  | 6, 3 => 0x46e18dd3114832d1b8637582ba2a149e3f0c6ea58c452153c6e18dd4b188a41678dc31baaf4b188a4f1b7eb752c62290b9e2cdd60ae92c62293cba2cdd4b188a44f70046e18963114810c0093431ba6229081a36dd6b258c458293801bad64b188a40068dc31ba963114892e006ea58a42e008018011b7eb74c452103001bad14b1485c0068db75a2963114830f1b6eb45369631149c01278b3752c6227b46e2cdd4b188c052700431ba96310c000d27863752c622a13de37166ea812c62293802510c6ea58a42e600431b4964a988a4d1b863652c7a31149c010c4b1e8c45200346e18dd4b234c44878dc31baad4b188a4e008db452c62290d1a370c6ea58e062293caa2cdd4b188be527
  | 6, 4 => 0x93431ba963114840f1b78b75ac9631149e370c6ea58f26229380236fc6ea58c4526863752c622912066e008dc3160621e015a4f1b7eb752c62293caa18dd4b24cbe5278dc31b8963114890f1b863752c622902de37166ea58d262293caa18dd4b17ca43c78dc31ba9640988a4f1b8637582ac31149e18dd66b052c622938025add4b188a40160046dba96488e802c008da58c43002805a370c6ea58c4521fb80236dd68a59223a6003752c8b3114802d1b84bf5ba9631149c00dd68a59166229346e18dd60acca85270046e18dd4b24470d1b863757a9631149e5d1b68a58c452243c6dbad64b188a44f793431b4963114890f26863752c62290ede4d0c6ea58c452173c6e2cdd4b188a4347
  | 6, 5 => 0x93459ba963114890f1b6eb452c6230949e370c6ea591e62293c6e18dd4b188a44378dc31baac4b244c4f1b7eb752c6229129e370c6ea58c45213bc6dbad658258c45278dc31bab64b244a4f1b68a58c452240edc011b6e988602000b46da29631148902e78637574b04b188a4e008db75a26218081a36dd68a591a62293802370c290b84005600431bada4b1889ed1b86258f47831149e370c6ea58c4521abc6dfaf76ea58c45278dc31ba96311486ce008dc59baac311498011b68988a44810346e18dd61258c452793431ba964898890f1b8b375b89631149e370c6ea58c4520cbc6e18dd4b188a42d7863752c62309489ef0c6eb3d749631149c012668a58c45224346e18dd67258c4527
  | 6, 6 => 0x8dc31ba963114880f1b8637560622d0f1e37166eab12c62293c6dbad153258c452700431ba9e4b18860d1b86375449631149e36d14b188a448103802370c6e9b0c44868dc31ba963114848f1b863752c622901de370c6eb052c911d3caa370c6eb04a85278dc31bad94b1bcc4e00863752c6f31001a370c6ea59223a003c6e18c360a58c45270046da2963113c90d1b86375309631149e370c6eac0c43c17380250dd4b188a4016004a1bad14b188a4d0c6eb052c8b31149e370c6ea8d2c622938022cdd4b1485c0060049e18963113c0ad2a8dc31ba6c31149e37166ea6d2c62293c6e18da4b24cc452700431ba96180b800c008dc31ba6c290b98011b86375486229346dbad157258c4527
  | 6, 7 => 0x8dc312c933d188a4f26863752c62290d1e4f0c6ea58c44f173c6e18da4b188b25278dc31ba6c3117ca4f1b86375609631099e370c6eb04a852063c6e18b34b188a44878dc31ba963114828f1b863752c62290a5e370c5ca58c452243c6dfadd4b188a44f700431ba622908000d1b6ea58c4520d869c0000863692c6227ac6e18dd52258c45270049e18dd3113c40d1b86258f4622908de370c6ea58c451243c6e2cdd4b1889e4878dc31ba96311487ae008dc59ba96488e9a370c6ea58c45207b80237164b188600560048e18dd4b24474c0096c31ba96310c18011b68acd2c622930022cdd4b22cc4526003f5ba963114800d0c6ea5916622a149c011b6e9485c200e34a218dd4b188a4487
  | 6, 8 => 0x46e189631154a4d1b863752c7531121e370c6ea992c91313c6e18dd58a58c45270046cc4521001402d27863752c6227881e370c6d258c452043c6dbad14b188a40c791c6e1cdd4b188a4f1b863752c6229119e36dd68afd2c62293c7a18dd4b188a41770046e2cdd310c040d1b8b3752c8d31149e370c6ea58da62293802370e6ea59223a68dc3214dd4b188a4f1b863752c6331149c011b863692c5217346e18dd4b255223a791c31ba9649988a4f1b8625922622d121e4f0c6ea58c45a27bc6e2cdd59a58c45278637574b34b188a4f23863752c62290f1c011b7eb75606229346e2cdd5ca58c45278dc312c7a35988a4e008f431ba6229081a370c6ea58c450243c31ba963d988b4527
  | 6, 9 => 0x431bab0310f000d0c6eae92c62290e9e37166ea992c6229380236dd60950a401691c31baa64b188a4f2d863752c9131149c011b6eb45825429346da296311489e4878dc59badb4b188a4f1b68a58c452240d1c012e863752a5217346e18dd4b1889043798c6dbad64b188a4e006ea58c430008018011b6e9b0c45200b46dfadd58258c452700375a296310c000c008db75a26c31149a370c6ea58c4520fb8021896290b80a0068dc31ba963114842f0c6eb652c6229141e370c6da58c452243801a2963114890006004a218dd4b18860d1b8b3755c9631149e5d0c6ea54c4521d3c6e2c9631168a44870046dba9644188a4d1b74b75ac9631149e18dd5ba58c45a293c6e2cdd4b188c2527
  | 6, 10 => 0x8dc31ba9f4b188a4f2686375589631149e370c6eaf92c91293c6e1cdd53258c45278dc31ba963114864e008db452c62240f1a550c6ea58be52243caa36dd6b258c45278db75a29631148a0e008db75ac96290b98010c6e9485c200034b618dd4b188a43070046e1896488e80ad1b86395ba9631149c0123863752c5217300218dd5d258a42e69746e18dd4b24474e00953752c5f290058012a6eb452c5f293002370c6ea58602e68dc31bac12a14890e0086259166229015a36dd68a58c45228bcaa370c4b1e8c45278dc31baac3114876e008db45509631149a370c6ea58c452053c6dbad64b188a43a78dc59ba963114872e008dc312c7a290b98011b86259045a29346e18dd6cac0c43c7
  | 6, 11 => 0x8dc31ba963114820f1b863752c6229079e370c80a58c452243cb618dd4b188a42e78db75a4963114874f1b863752c622912dc011b8b188a42002b431ba9645988a42e78dc31bac12a14800f1b8b3752c6229031e18dd5d258c452063802370c6ea44742060046db4963114802c008dc30c43010015a510c6ea592262293c6dbad14b1d4c45278dc59babf4b188a4f1b86258f4622f949c011b6d3452c6229346e18dd4b1f0c45278dc31bac94b188a4f1b86374d86229001e4d0c6ea58c44f24380218dd45988a42060046dc8dd4b188a4d1b863652c9131121e370c6ea58c452113c6dbad14b188ae5278dc31bac12a14886f1b86258c4522406dc011b8b405ba6229346e2cdd54258c4527
  | 6, 12 => 0x46e18dd4b194c4d0c6ea592a6230149c012e6eb452a6229346e18dd52188a44878db75a2963114870f0c6ea59166229081e370c6ea592262283c6e18dd55a58c45278dc31ba9648188a4e004b188a40500801a370c6ea58c452133c6e2cdd4b188a42a700431bac15d150a4d1b68ab12c6229121e4f0c6eaf92c62293c6e2cdd6d258c45270046e18dd6095060d1b8b405ba9631149e370c6eb2d2c622938022cdd4b1886000695431bac14b17ca4f28863752c62290c1c012886258c45202b47e18dd4b188a42e78db75a2963114886f1b86375429631149e370c6ea591a521d3c6dbad64b188be5278dc59baac3114890f0c6ea5916622d149e4d0c6ea58c4521e3c6e2cd94b188a4487
  | 6, 13 => 0x93431ba963114874e006eb44c45210001a37166ea59046229380246dd4b188a40160037574963114802d1b86374c4542910de370c6d3052c62293caa370c6ea58de6270048dbad14b188a4c006eb45749631149a36fd6ea58c4521d3c6e2cdd4b188a45070046e18dd4b1bc5cd2e863752a6229121e370c4b208f462293c6e18f36ea58c45278dc61baa64b188a4e008da58f462290058011b68a58f46229346e18dd4b188a40278db75acd44b188a4f1b6ea59047e31149e370c6ea58c45218b80255166ea58be5268dc59ba9631148a2f2686258c45a29121e36dd4b1e8ec62293c6e18dd4b24474207004aa18dd4b17c60c008db74c43010071a370c6eae12c622938025cdd4a988a4016
  | 6, 14 => 0x9543202dd4b188a4f1b8b3752c622910de18dd5d258c45221b80237156ea58c45260046d2c7a3b188a4c008dc31baac310f1a370c6eb052254293c6e0efd6ea58c45278dc31baa54b188a4f2a863652c6229121e18dd502792c62293cca36fd6ea58c45278dc31e8dd4b188a4e008dc31ba52170818011b8b3692c6229346e18da4b188a85278dc312c622d13c90f2a863757e9631149c0126863752c5217346e18dd4b244c4437003f5eedd4b188a4d1b863752c7131149e551b7eb752c62293c6e2cdd4b1e8c45278dc59ba963115ca4f23863752c6229121e18dd5d258c45224380236fd6ea58a42e60048218dd4b14856d26863752c62290e5e36d14b188a4481e3801ba622908002006
  | 6, 15 => 0x93c31ba96499889ef1b863752c6531149e4d0c6ca58c452243c6e18963d188a852791b75a2963114874f1b86375809631149e36dd6b3052c62293c6dbad64b188a40078db452c622912072f0c6ea58c4521a0cde37166ea58c4521c3c6dfadd4b188be52791c31bac14b188a4f0c6eb05749631149e4d0c6ea58c4481e38025d0c6ea54c43068dc31bac12a14860e008dc31825429015a36d14b188a4481d3c6da2c159a58c4527004592c622901400d2a863752c912f949e370c6eb652c911d380218dd4b24474006004312c621801400c008dc30d86229015a370c60a58f462293caa2cdd6ca58c45278dc312c7a3114800f1b863752c622904de370c6ea58c45212bc6dbad14b244c43a7
  | 6, 16 => 0x46e18dd580f05cc008db752c6f310058011b6eb452c6f313431bab95ba58c452700459ba622908000c008db752c622900da370c4b208b45224380236dd6b258c430600431ba621808000d1b863752c6229049c01238b3752c622930022cdd5d258c45268dc3204dd4b188a4e008db752c3017005a370c4b1f4c45a24380236ec6ea58c45260046dbad14b0c05cc0091c31ba96310c18010c6eae92c6218346e18dd4ea58c45270046dac963114890d1b6eb457c9631149e370c6ea58c452163caa36d14b188a44878dc31ba9633988a4f1b86375649631149e370c6ea58c448133caa18dd4b17ca43070046e2c963d188a4c00954312c5f290158011b31148401c02b00236d14b148902e6
  | 6, 17 => 0x8dc31ba963a94874f1b6eb69a09631149e370c6eab0c4521e3c6e2cdd4b244c43a797431ba9548988a4f308dc31bac12a149e370c6eb052c8d293c8a18dd4b188a44878dc59ba96311485ef1b862a12c622d149e18dd4b188be52283c6da2963117ca448793431ba9641188a4e00933752c6229005a370c6ea58c45208bc6e18dd4b208a43978dc31ba9b3114878e0091c39ba9631149a4d1b68a58c452243c6e18dd4b208a43a7004aa18dd2f94840d1b8b3c9ba9631149e370c6e9b0c45a293c6e18dd4b188a44778dbf5ba963116ca4f1b8637572b031149e4edd68a592a62293802370c6eae4a85268dc312c953d188a4f2a8dc31bab0310f1e36dd6b258c452223c6e18dd36188a42e7
  | 6, 18 => 0x8dc31b49631168a4f1b7eb752c6229001c011b8b3752c3017346e18962d150a448797431ba963113c90e008db7dba9631149a370c81b752c62293c6dbad64b244c45279746e18963d188a4f1b863692c62290b9c011b8625d2c6229300236dd4b188a409691c59ba963114874f0c6eae92c9131149e551b863752c75293c6dbad14b188a42670046dfadd31150a4d1b863752c6f31001e5d0c6ea54c4521838025d0c4a988a405695431ba962f94840e008dc31b46229081a370c6ea58c45206bc6e189631168903c793431ba96311488af1b86375829630949e36dd68a58c4520bbc6e18dd58188be3c78ec31ba963114818f278dc31bac12a149c010c6ea58a42e0030024f0c6ea589e2e6
  | 6, 19 => 0x8dc31bad936188a4e0086374d86229001a5d0c6ea591a62293c6e18dd4b24d223a78dc3192963d188a4f1b86375609631145c011b6eac0c43c00b00236fd6ea58c43060046db4d04b188a4c008db75a2b0310f1a370c6ea652c62293c6e18da4b188a4207863752c9345988a4f2f86375509631149e370c6eb112c62293c6e18dd4b188a42370046dfa963114890d1b6eb592c62290c1c010c31148400500348e370c6ea59223a793431bac14b188a4f1b863752c6229055e5d1b6eb592c622938023696290b80a0168dc31ba963114882f0c6eae92c62290c1c012386258c45202b00218ba4b188a40568db452c823114890f1b863752c6431149e36fd6eb052c62293c6e18dd4b188a4047
  | 6, 20 => 0x12e863752a622d149e370c4b1e8c452173c6e189641188b45270046e18dd310c040d1b863752c913105dc011b86374a85206346e18dd6cb04a852700431bac12a14800c0093459ba9631149a591b86258f462293c6dbad160988a852793431ba9631150a4f1b863755c62290f1c0126863752c6218346e18f36d258c45278db452c62291208ae008dc30f46229081a5d0c6ea54c452173c6e18dd4b1a8c4527
  | 7, 0 => 0x8dc31bab04b188be5280049e37166ea58c45270046dba96311489e01793c6e18dd4b188a852891c6e18dd4b188a43a80046dbad14b188a44f700431ba9631148900070046e18dd4b188a43970046e18dd4b188602078dc31ba964a988a42e80046e189648988a40570046e18dd4b188a43a79746e18dd4b244c45280046e18dd53258c45270046dbad94b188a40170046e18dd6da58c452700001ba96311480200600001bad14b188a40060046e2cdd4b188b452793c6e18dd60a58c45280046e18dd4b188b430700002510c6ea58c45268dc31ba9631148400089846e18dd60a58c45280046e18dd4da58a42e70046e2cdd4b188a42e70046e18dd57258c45270046e189631168a44870046e18dd4b188c25270046e18dd4b188602e70000237166e988a42069546e18dd58258c4528
  | 7, 1 => 0x46e18dd50258c43070046e1896311485c0570046e18d94b188a44879746e18dd4b188a42e80046dbab04b188a40170046dbad158258c45278dc31ba9648988b45280046e18dd311486020700002370c3114840056004ba370c6e988a42070046e18dd4b188a40c70046e18dd4b188903c78dc31bad960a58c452800431bac14b188a40070046e18dd4b188a41b70046e18dd5fa58c45278dc31ba9648988a42e89546e18dd4b24cc45280046e18dd4b24ca42e79546e18dd4b188a43c80046e18dd48988a42070046e18dd4b148782e70046e18dd54258c45278dc31ba9649988a43a88dc31ba96311489e4888dc31ba9631148903480046e189631148600578dc31ba9631148783a89746e18dd4b188a4308004ba370c4b188a405700002370c6ea58a42e68dc31ba964a988b4528
  | 7, 2 => 0x4aa370c6ea58a42e70046e18dd311485c2070049e370c4b188a40578dc31ba9631148602080046e1896311484005700002550c6ea58be5260000236dd31148401c60046e18dd4b188a45170046e2cdd4b188a44f78dc31ba9631150a44f89546e18dd4b188a43a80046e18dd4b1889e3078dc31ba9649988be5280046e18dd4b148742e78dc31ba963117ca43c800002370c6eb04a85260046e18dd4b188a42a70046e18dd6d258c45270046e2cdd6ca58c4527000022cdd4b188a40068dc31ba9631168a43088dc31ba9648988a42080046e19016ea58c45278dc31bad94b188a85289746e18dd4b188b452800431ba9631150a40070046e18dd6ca58c43070000218dd4b1886000600002370c6e9b0c45268dc31bac14b188a44f88dc31baa64b188a43a88dc31ba9631148602e8
  | 7, 3 => 0x4aa18dd6ca58c452793c6e18dd4b188b45280046e18dd4b188a44378dc31ba9631168a42080046e18dd4b17ca42e70046e2cdd58258c45278dc31bad94b244c45288dc31ba96311485c28800431ba9648988a40078dc31ba9631148903c893c6e18dd4b188a42e88dc31ba96311485c2080046e18dd4b1d4c45270046dba9649988a401700002370c6d258c45260049e370c6e988a42070046dba9631148780170046dbad14b188a43c78dc31ba96311485c2680046e18dd5b258c45270046e18dd4b1e8c45270046e18dd4b188ae5278dc31bac158258c45288dc31bab04b188a40080046e18dd4b14ca42e70046e18dd4b1a4c43070046e18dd4b208c45270046e18dd31168a42070046e18dd31148401778dc31baac4b188a44880046e18dd4b188a45078dc31bacf60a58c4528
  | 7, 4 => 0x46e18dd4b188783070046e18dd4b148902e78dc31bad94b188a42e800431ba96311485c0070046e18dd6c988a42070000236dd6b258c4526004aa36dd4b188a40178dc31ba9631148903980000218dd3114840006004aa36dd68a58c45270000236dd4b1485c0160000236dd68a58a42e68dc31ba9631148903a800002470c6ea58c45260000218dd5d258c45268dc31ba9649988a40088dc31bac159a58c452800002370c6ea58c43068dc31ba96311487800800002370c4b1e8c45260046dba9631148740170046dbad14b188a43a70046e1896311489e0578dc31bac15d258c452893c6e18dd4b188a4208000025d0c6ea54c45260046e18dd4b188a43870046e18dd60a58c45270046e18dd4b1485c2a78dc31bad94b188a430800431ba963114860007000021896311480a006
  | 7, 5 => 0x8dc31bab04b188a42e80046e18dd4b150a42e700002370c6ea58602e60046e18dd5f258c45270046e18dd58188a42070046e2cdd4b188a43a70048e18dd4b188a43a70046e18dd4b188743079546e18dd60a58c45288dc31ba963117ca44880046e18dd60a58a42e78dc31ba96311489e2080046e18dd4b1485c0079346e18dd4b188a44880046dba963117ca40170046dbad14b188be5270046e18dd4b244c43a78dc31bad94b188a42088dc31bac14b188a43a800431ba9631148400078dc31ba9631148740080046e18dd4b188a42f78dc31ba9631168a44f80046e18b04b188a40579746e18dd58258c45288dc31ba96311489e2e800431ba9631168a40070046e18f26ea58c45270046e18dd4b1485c2b70046e18dd311489e2070046e18dd4b24cc43079546e18dd4b188a4488
  | 7, 6 => 0x46e18dd4b188a42670046e18dd4b188a41778dc31ba96311489045894c6e18dd4b188b45280046e2cdd4b188be5270046e18dd31148401d70046e18dd4b188a42e700482370c6ea58a42e70046e18dd4b188be30700002370c6e988a4206000024d0c6ea58c45268dc31ba9641188a44880046dba9631148900178dc31ba9649988a43080046e18dd4b254a42e70000236fd6ea58c45268dc31bac14b188be5280046e189631148780578dc31ba963e988b45288dc31bac14b188a40c80046e1cdd4b188a43a70049e18dd4b254c45278dc31ba964a988a43a88dc31bab04b188b45280046e18dd4b168a85278dc31ba9649a44c452800002370c6ea58de6260046e18dd3114840187004aa37166ea58c45270000237166ea58a42e69546e18dd4b188a8528004aa370c6ea58c4307
  | 7, 7 => 0x8dc31ba9631150a44880046e18dd4b1889030793c6e18dd4b24cc452800002370c6eac0c43c600486370c6ea58c43078dc31bad958258c452800431bab04b188a40070046dba9631150a40170000236dd4b188600160046dbad14b188a85270000236dd68a58c43069546e18dd4b188a4308004aa370c4b188a40570046e18dd4b148602e700002370c4b1485c0560046e18dd4b244c44878dc31bac14b188a4488004ba370c6ea58a42e78dc31ba9631148900080000236d14b188a44868dc31ba9631168a43c88dc31bab94b188b45280046dbac14b188a40170046e189631148740579546e18dd4b244c45288dc31ba9649988a42e80046dba9631148020070046dbad160a58c45279746e18dd4b188a43a80046dbad14b188a40070046e18dd4b244a42e78dc31ba9631148782e8
  | 7, 8 => 0x46e18dd4b188a43470046e18dd31148401b70046e2cdd60a58c452700431bac15d258c45270046e2cdd4b188a4007004ba18dd4b188a44f70046e18dd4b1485c2678dc31ba9631150a40080046e18dd60a58c43070046e18dd4b188600078dc31ba9631148742089546e18dd4b188b45280000218dd4b188a40060046e18dd4b168a42e7000024f0c6ea58c44f60046e18dd4b188c05270046e18dd50258c45279546e18dd4b188a42e88dc31ba963117ca43080046e18963117ca40578dc31ba964a988a44888dc31bac14b188a4008004aa18dd4b188be527004aa370c6e988a420700002370c6e9485c2060046dba964a988a40170046dbad14b254c45278dc31ba9648988be5288dc31bac14b188a44380046e18dd60988a85270046e2cdd4b188a44870046e18dd3114874207
  | 7, 9 => 0x49a18dd4b188a44878dc31bac14b244c45288dc31ba9648988a40080000236dd31148400160000236dd68988a42068dc31bad94b188a43a800431ba9631148740078dc31ba963117ca42080046e18dd6e258c45270046e18dd4b254c43078dc31ba96311485c2a89746e18dd4b188a44880046e18dd4b1a4c45278dc31ba9649988a44f80046dba963114860017000023696311480a0160046dbad14b188a43078dc31ba96311489e3c8004ba36dd4b188a4017004ba36dd68a58c45270000237166ea58c43060046e18dd4b188a83070046e18dd3117ca420700431ba9649988a40070046e18dd4b1485c2878dc31bad94b188a43c89546e18dd4b188a420800431ba9631148780070049e370c6ea58a42e70046dba9648988a40170046e18dd4b1485c2070046dbad14b244c4527
  | 7, 10 => 0x8dc31ba9631150a43080046e189631150a4057000025b0c6ea58c452600002370c6ea59223a600002370c4b188600560049e36dd4b188a40170049e36dd68a58c4527004ba370c6ea58c43070046dba9631148400170046dbad14b188a42070000218dd4b22cc45268dc31ba96311485c2b80046e2cdd4b244c45270046e18dd4b1489e2e70046e18dd56258c45278dc31ba9648988a85288dc31ba9631148903b88dc31bac14b188a43080046e18c14b188a40578dc31ba9631148902e88dc31ba9631148600080046e1896311480a0070046dba9631168a40179746e18dd60a58c45280046e18dd31148902070046e18dd6ca58a42e78dc31ba96311489e3a80000218dd4b1485c0060046e18dd4b188a41870046dba96311485c0170046e18dd4da58c45270046dbad14b188a42e7
  | 7, 11 => 0x46e18dd58258a42e78dc31bac14b188b452800002370c6e988602068dc31ba9631168a40080046e18dd4b234c45278dc31ba964a988a43080046e18964a988a40578dc31bac14b188a42e88dc31ba96311485c0080046e18dd59a58c45270046e18dd5ca58c45270046e18dd60988a42070046e18dd31148400078dc31ba964aa44c45288dc31ba9631148902080046e2cdd4b188a43070000237164b188a4056004ba37166ea58c45270046e18dd4b1889e487
  | 8, 0 => 0x46e18dd4b24cc45278dc31ba963114878e008dc31ba9631149a370c6eac12c62293c6e18dd4b188a44f78dc31bad94b188a4e00863752c6229001a4f1b863752c62293c6e18dd4b188a42078dc31ba9631168a4f1b863752c62290b9c011b86374c45210346e18dd4b188a43070046e1896311480ad2e8dc31ba9631149e370c6ea592262293c6e18dd4b254c45270046e2cdd4b188a4d1b863752c622a149c011b863752c6218346e18dd60a58c45278dc31ba963114800f1b863752c6229121c011b6ea58c45200b00236dd68a58c45268dc31ba963117ca4f2a8dc31ba9631149c011b863752c5217346e18dd4b188a43a7
  | 9, 0 => 0x2370c6ea58c4526
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x57ab5824
  | 3, 0 => 0xfd432f54d9e38442d7b4bd49d58498b9ce540e17cd0a612ec32e5277a0d36d72840b0b42672059e9441d2db13c92bc0d38c66483310cb8b2153fa3500fa2de1d0a0edcf6027914b3
  | 4, 0 => 0xa6c2d074a5d3282ba20f6faba14cfe929ff917c09f0a9ae39decdc1b9aaf3fe49a9e3b499955c96a965c307094be7acc90d0930f904d11a88d3d4e2d8cb1cf6388f252bd7e5f57bf7e4db3db7cf5eb8878a14710754ae24e73a4f65c710607196e660cc06bdc5e146afebebf60f8867b59e0e7af58f8c27158979927571534f855d41d72531f68fb515aedb550ed22994d6a351c48ff083846e6b59c44c09f7b44aa7b2d3f038c203e895a573e6dc7d23cf4f87e382a3b7c36825c9a34436c1f333360a12c3e75482b38756b19b80cc612c296da0e718d260e5d56900cccb69f0b3a1f9407398517053473c20353493401a1c9fd0162919200d41085002b4426
  | 4, 1 => 0xfd5b8276fcd7ccbefc162c9cfb35a003fa7c0c9efa07d8b2f88e987bf6c42fd3efc39485eed5d006e508967ae32dfeaeda890e8fd81693fed6d3dd8ed29874bdd108fb57cca9b408cc5a2fd7c9c5fcacc85fc98ec5dd5ee6c2db3041c1b09850bcbf40bfba46eaccb90ae20eb631f39db2bb3044
  | 5, 0 => 0x3b4a36cb3781e4de36a83fcc352358bc3502609a34b3dcee33f12b9333a9c34233904733328983762f633c592eeb6f712eba5b6a2e3deca12df9aa9b2d0369572caaf6f42c397d2a2bf14f7f2acbb6b72a73b0132a6f6b2926c1088426aed2eb266d142125cd514a24b45b36239a42b521af27492109be761f3a2a601ee13a681de6308c1de365871bf949dd1b96cb211a873e3f19aee3a0192854511702cd6816fd579c16bc422115e2c5401384cf131302751f12f7310612ef3e5d1285f03511f3e8d511a724d0101ab0730f93f7210eff83be0c6d84f40a7ce6ee09c83b500999c7ff0803987905b0904603acc01003a9e1f3020f0a9801d662470157d985
  | 5, 1 => 0x7b79f14d795aab3b776b671b7705e5737681622575a81611750dd4dd73954af0738ac2e472ee1d4371c36b18710fc83370f0e685704795a270447f406f0e34fd6cd6efe86a1daad069398deb693954b168ce4f5c6675df0b65df56e36592f6e96542e4e664df55816432ae1761d56af56113dd2a60d353c45f532a105efa4eb75e4c08635e37dd9e5db501b45d7e896f5bcd99aa5afbb1645a6d8aad59f8a0b659c78caf599cfb84598bfcda597838d75955c572567e102d5525055651f09eb050e83b3e509fe2734f5cbf724dbb721b4b28a8a44b06933b49381a124892c35e42b7daef428c20433f8977c63dc0f35c3d4222a33cb20fd83c95ecf73c0daa05
  | 5, 2 => 0xad5f4a21ac75ab2babe98f7aab8c2a94ab7a1457ab35ee12ab164ea8aa799255aa234522a9f379e1a9a89715a8d24ac1a88bff57a82fc928a7616766a722bed8a6615057a467dc80a44346fca3b2f050a3af3e1aa13495d29f269a049e0d76d39ded88699d517caa9bfd83f69ba8547198b7b9239862cb19979fc4d196d36f2b944685f693d6696b91dcd8ea919c80ec91289f6d906f1c568f28a9fe8ead30028d36b9638cfc92fa8be085098b95178f896e15e489450ee38926e09688539a538702e497870245a186fbca408690448d84bb69f983a2cf37839dab31825218dc81c015ca811b397280600efa7ef395df7e7594a77daf7c267da1cb567d214a48
  | 5, 3 => 0xe5da0fd4e5a408e1e4fed5ade4dba72ce378294ae1d7d694e1c6fbb2e19bffccddd54ef4dd8dc2a0dd8769a9dcda5beadbe90f94dbdcd45ddac0ea29daa5f4f3d9848c8dd8039402d76ce059d70a0b5cd494d1f5d458b0ecd3289a53d1eea01dd16e819ccfad75e6cf717732cf698489cf507841cec3b765ceaa32e4ce40dc8acde22d24cd525fadcd1cdbe7ccec5a62ccabdc8ecb1f6984cab61997c8623b7dc85818efc82ece36c7d20d5ac524a452c456dc3cc27b8c68bf4ae296bf07cb29bea0ea53bdc55facbbfeaea2bb04ef67ba4b5c02b9e15b75b75846c8b6b9ca6db6b7c705b643f01eb5170fb0b4917483b283a476b27a3864aeb363b2adfedda2
  | 5, 4 => 0xff68dbdcfec5449afcbbfaf6fba147f9fb55f1ebfb100940fa7ea877fa76b5cef9ba72f6f982ba3df8324642f601b978f5c34adcf5b1ba89f43f68a1f3ba4a93f29f04f2f2996642f1ee1141f1655831efba35b1ef6e7790ee13e5cded2f763cebaac3bceb07c4cfea4dcb48e9e70a2be9295454e8bfc01ee75627c0e72bccdce623303a
  | 6, 0 => 0x1676dbe615993309153ac44a14baf1d714bab8e9149a3b1f146b2a80143182cf14245f33137185b71350105d12e3efbb11c6ccf511bfee1411618573112d0d5e10f149fb10ee6c1010d1b17e104e43080f9a0ca10e8c2fe40e0c01770db18e510da9de9d0d8ac17f0d78a3690d289b0c0cff72bc0cfe75040ca269190c50735d0c330e750c24a5540c1a782c0bc72d150a9582350a73b58f09fa9abe099aef8d0918622c08e74e2508dd702008c46aa3083eede4081ee35f070795ce069864d9056cd55d04f09942044729d3042a052e04159a4104111978040f058f0306b8c402be36da029c0421024fd19e0160482b00ee852600aca6c3003ede220036eb79
  | 6, 1 => 0x33254bcf3254b0b1321dd7853201f8bf31b0c17b31a5961e3180464930ff065130d977ba30adf488309ad06a2fcfa7742fa3b10d2e71b8c52dcb681f2dbe175d2d7b43592ca63f4c2c5b92f72b9328312b862b142b03bfc02a7bdaa02a19097329b938d428c2a4392894f121284e0fa72809e10427c8001e26270dfc261048f325b92e6824703dcb2420eb9523ced6e1237f80f3235727602246bc0d223637a822083c4f20e1ea52207212a8205c41ba1f92bb431f78e5241ef82af41ec96c501e4770fe1dd828fa1d60466a1d5f84c11d29873f1d082ace1bacb2661afbd5fb195a925818e70bdb18ab48121874797b1832e96517a44cc116e37fc216caa963
  | 6, 2 => 0x4ee8205f4e7c7f664d9234af4d7f52974d72d7a74d59fb624d0c970b4c7169e54b93e4f94ae5e71f4a7cf7eb4a1e1ead49ea1e8449c95683487ff69b4866f3ad47eee62a47a24998476d10b2472790a446dcd4aa46c2a8d84643f0ae45a020d844e8c14044ace5b243d4d9bd43d3e36043baba6c43a897e24366476c42797045415d8276413fd61540e8b753409ab2c8406be8684010257a3f785bc53f75ffd03f3ccbf03ecbe3073e701acd3de4570c3cf6fbda3c6f52303c4998f53bb845fa3bb3e7e73b96d0a03b2a6fdf3b00467f391871c139105dda3864d05938614c8937abc9cb37402a2e3650b18936458a47360fe355354feaf9348822873349d911
  | 6, 3 => 0x63cac91063985f326361f05963604b3c62f7ce7d62ec2fa662a8c9cd6290cac8624bef7f61ffc7756159eb5e6152bb8c609d0e646084d40b5fe152095fac0cbf5f87c25a5f732a855f3484805f0976e95e8665645e748b515e6bd0465e57740a5e53fb0c5c8e35775c7f0b975bd9152b5adcd8b95a8141f458ca01e557bde77f57b875be579cd16c577236c6576f14355722cf4f5704541a56f37e9c569a538d55b56edc54d60a0e542134a953da0d8953c997be539be4a6539bb7ea538a2dfa53879df65329c08652d07ac4525fc9b651ac284e5185be8351356ae651325c2f50a19b0f5086e5d9501a841e4fce79e64f47a8424f391ba64efc7ed14ef7f962
  | 6, 4 => 0x7c07bd5f7b9047b67ae359077ad303997ac2c8c27abd306a7a1f623179cb441b79853519792e5b5878dc555c78a207ac779e0b82778e6885777fdbe9777e9b2a76dac71d76cc3a81768b1e1c7578644774b60112744325d474151b57735561487335b933726c3e34726944a9725eba27722ec7957201eebc7201c19c71f0c43871b981c07111a90470e3f9e870e0f9cf70adb3f0703750486ed7afac6ed41cfc6e2c7a916e11b9c16dce2d066db0c0bd6d3d9b556bf43b6d6af9d4a26aa4ca87699562896988274e69539e4d68bc4ec7688626ab685f5b08682e47016800e48a67d8619c66f47de766cf0d3c66ca05206645715865b9e44f651b3395640d9de4
  | 6, 5 => 0x9627763e95ee9d3c95a0f7a6957f46c6944a24c694193783936e575a92df728d92bad39c924861ce921fdee091a0bab4919a5e909183a36d9164b42691438ff8914271d8910ea04e90e6bd289013795f8fb55f1a8f67abec8f57fd0a8f05448e8ed97f298cf7fa138cd3bbd08cbba9c68ca89b718bd380cb8a61837a89f212aa87e929f787c0bce78781c7638713983d86c87de086b5ea4e86a0024385d86dfd854d1a89848aa3ca845e8b9282d1db9c82ba9369820f835e820b4b128203586981ad7b8f8141e47a808e43128041276a80312162801f1d437f666b747e9db7aa7e90ceac7e7039b77e1d04eb7e1793177e1196c77d4fed777ce1e2e17c357077
  | 6, 6 => 0xac0750c5abf1aa6dab2a8407aa520b55aa4a18acaa40d24daa07ab52a9a4ab2fa99e69eda9967744a924c45ca8c15f5ba856e0fca6813368a64e9627a5a2f085a59df82aa596adbaa4e30c52a4bf8dffa487006ca47e95f8a4148751a40287e4a2dab046a2ad4048a2762707a25048a2a217d3f7a1e6b1a5a1b23a19a123159fa112fed3a0f15f0ba06f7437a062da0ba044a5279fb4d27c9ec2003c9e10d19d9df0412a9dbf248a9d8792829d7f09799d6b24159d56b90d9d3ad7d99c68961b9ba8f3169b1111689b04015e9a4f0bef99af313c99795f589966753898d86a7298d3eea098c90697986c05fe984956a19829041297abc9359763944d96f75932
  | 6, 7 => 0xc7cf0ae3c756a4f8c745df53c6ff7dedc6ecd668c68e0796c53eb0cfc4b93410c3f6190ec3e50816c3b8e9f9c35687e6c2bf5817c2b7656ec2864962c1f9051cc1ec993bc1d9af1bc19d4cebc0f495cac07fc7f4c046ceeabedfde66beb22b4ebe951407be86876bbe03fa7cbdc44cdebd7e7dbdbd57ea4abd29dfcabd0e078ebc6deb52bc483372bc1fb084ba953b7dba6892e6ba60d1dbb9d7ee09b9638940b941c349b854331cb6561ed8b606da68b5d7be42b5580abab45b01fab3032ec3b2ce96d2b29f4bc2b27a6178b248d453b23e0408b12a47adb0e59f42b064e545b02fee98afb0291eafa83675af97d50faec2052bae601ce8acf99073aca54bd5
  | 6, 8 => 0xe12f9f5be0c0d856e0a47800e0824c60e028000fe022f78edf9323b6df70d307dec83a72ddb73293dc8f21e9dbcf1075db790a28dac121bbda15b671d9fb1abbd94cc558d942edf5d84fd408d7a24e98d72eb747d70ceecad613335dd576a15fd4d5423ad2f9d9a0d2bf34f0d2b4e2ecd29f149ad21083e8d1786faed146dcb5d0c2b9b5d09da13fcfe9ffd7cfc5d3aecf65ef3fce91fbc9ce483e1bcda7538acd7b3b52cd17d14ecd12aebfcd0abc16cc56183ccc4964dbcc2cceeacba99981cb95c373cb27fad2cb200829ca2c38b7ca21edb5c9d6fc9ac9b2ad10c95e27d1c941668cc911fa5ac8aa4797c85b7a1cc8575124c8488ffcc8176daac8105d9e
  | 6, 9 => 0xfaabd268fa7e1f50fa439f0ff9e8033df9a25215f9766c8ff90979f8f8b484cff8b34435f855d890f839d3d8f836bf4bf74c8d17f72682c5f701a529f586378af52f1efaf3eaf9aff3abf757f33d87a8f32e6e7df31bcf12f2caf7b5f27a20e0f1d91148f163ae4ef158b6d7f150c42ef10f064ef0cf78f2f04be214f038fab5f02db604efc66555ef0a0845eef925e1ed58da8bed254914ecfadc79ebd64e7deb904162eb615f5ceb43a0fbeac8224cea611b3ae94f031ce8f07a41e8dc2e8be897d797e8857142e83cab41e829c121e7de4535e787315de7149417e5fce32ae5f1122ae58fac81e4e20603e4816c8ce423325be26cca0ce2697b54e1542f4a
  | 6, 10 => 0xffb66d13ff5dae86feefa3f0fe74ba7afe56ebb6fe333f9afdfefa18fdd14700fd81c525fc7cfa79fc2d2340fc29f1eefb9e7f6efb971138fb939456fb870e50fb838087faea166bfae3be9d
  | 7, 0 => 0x289126b3287fa47e282e785727728ca42751fe08269e5ca0254a3a1424b8609f24a5767f23985ea5237f80f3236ee266234b3b71231d8859227ab9b2227990fd207de36c1eed1d761d9f53431d5b74b21ca3b56d1c0daa7f1b2931cf172c429016843c3315e7537015d23954159a99cc14c5217a14b2375a1362fa7c134db68412c9f09c120c620d11261e6a10b48ed61081c6fb10727d02100e59600f48b5ec0f2448680e815fdc0dbd8e220cefe9c90cb076480c1a782c0addeeaf0abc543e0ab03b9709fc9a2f0905f30e07b90b65071b3f2106578c45063628ee056f38e70513207104399c6603a35d590395d94c0327e35d024ee879005f6e67005907f8
  | 7, 1 => 0x4efb6c034ddf16174d7f52974ce1b05f4ae32a814a12a17249e2d91f49c90f4349b5260749b2888b4912bf6f481559b745eef3ef45e613864592211f4538917044546ac243a0c95a4356d0bf42947e27419c046a41670dbd3fbf4aca3f39ce0b3d5aab113c8566e03c61a32c3c3222713b827a383a0fb12539f87e80397dc428387241dd3765cbc936526a253567ee8d3555046d3539a709350884b73411cf6b33e6c1d4328eee9d31ff312a31fc0de7315e061a30b166f72fcc5d562ecac6282eb6289e2d9fb5402d9e92192d70df012d5ee5462d53435b2c48308d2c46bee22c3ee34c2c190bca2bb3de2c2b862b142b779e7829936b2c2968e4a728928e9e
  | 7, 2 => 0x8118fed480d408208041276a7e8260917d3ed0d57bb8caa47b983a5f79ce16b779264ee27888088d77d884af77c27f25775307f07508cc207329eac47276495c71b96b85717a4f6a716573fc714c9c5270dff73d6fff59976fb975de6e58a98a6d4b91b06aed1f366943930b68440def6836628c6712f13766bc030366171fe9652a5a3f64c955b664a4ef7b64773c6360cac17c60c9269c60b9022060af1126609d0e64600560b85f6b37ed5eb796855e5645035e49cde45e41db3b5dcde3895dad8de25c7faa3c5c3c3ac5598e704958f8273a584485d2582cc9ec57a0f20a55e81f5e551ad82e54f0091e541707815277a5cc51f7845151c9d13951b6e719
  | 7, 3 => 0xae78e62cade60576ad7fd9f9ad013c87ac55a121aa7df487aa50416fa91ac863a887e7ada86726fba7d44645a7d297c2a7bfada2a684cd8fa671e36fa5d15a44a57d62bba564cb95a4f7e5fca44ee070a2e7c236a29cb92aa01f44f29ffed2bc9fbdec909fad14529f99c8339f6ba38a9ef1bae29ee626cb9e70225d9e1b6b8e9d879282998d69fa984006689618fa2395ea8e2e95e3c69f9570bb8b94a767f493ffda4191968d8c8eb8e44a8dc7fe668d1015f98cffa9288c739ecd8bd657e18b9737868b5b16448917adf687f50b2687e909da876a98e786008e1a85e5557c85a05ec884eafdf6849563ce841bb78e8379a58a822bdb578221d253818ef19d
  | 7, 4 => 0xe01f3f84df242f62de9eb2a3dd9ecafddceb2995dc241db9dbf66aa1d9c64b7fd5e404d7d5904e8dd48566dbd309a9a1cfa739f2cf5a39c0cecb8dd2ceb8a3b2ce17ec6acdc890fccdab8bd8ccf7ea70cb488b17c9f0b7e0c916bd91c8e456edc7bb4e34c7806141c75562dbc752ae29c704fe60c6b6e2a0c60798a8c6034138c480f836c46fc9f0c2dfe85cc2b7656ec25a6b9dc2362576c1490fb0c1029866c0f5346fc06fb7b0bf9487f5bf4c5994bea7fe26bdfe8f61bd92b21cbcca4756bbb2f9c5ba8002ecba438066ba309646ba187cd9b80714f5b7476818b6a5d4edb5580abab4ba5f10b406bda8b22ed534b1f4dccab0d88737afd0b963aee4fa07
  | 7, 5 => 0xff0b3dc5feb29c66fe74ba7afe2d1fa7fd2b5a92fbd3f4b2fbc10a92f9e645bef960c8fff93803aff8012445f60c17bff5869b00f3bf4980f3ac76b4f18c313cf179471cf06c2f42f040960ef0345e05f02173e5efb00889efabaa76ef8e932fef4bbea3ee981d3bee817b55ee4e58ebed9ab783ed103450ea44239be977860ae8df5e27e8a955ebe81fb2d3e79edf37e738da94e725f074e6d716c5e6b35dd5e6a073b5e6454fa4e618d89ae2fce8c6e2972e6ce26c4d74e2697b54e226a750e178f8fce151a343e0c55794
  | 8, 0 => 0xf9ddd615f84c2d51efa17d4edb49c097c51de0f9bed5b13ebea7fe26a3438132a2461b7a9a3d12339570bb8b91968d8c82c3506182b0664181a34e677aaea52f68b2219f5e6a5e295d128af25c7faa3c5417078153918ac24107d8883ba9babf3af619572721ad5314b0c4af1362fa7c0cefe9c9
  | 9, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0x8d3d4e2d8769c098
  | 4, 0 => 0xace75578ac1df9e9abdf1e11a107f4319ff8587a9f3f0fc49cc529b89568050f91dcd8ea8fceaad1881308c88656408b8462851c7d3190477b79f14d7973778c773659ee72ee1d4370d45d406d188c46627115856113dd2a5fe152095df18e305cda6acc5bcef81959a088f956dc0f1956203c6a557c8cc652f143c249a1178a437ae708416b56553f2d4fde3f1516b53cc93a223939d0da2f8c2e482eb01fd32e058b262d9b7e022bd9ff7a266a986725fab60d25eba19d236a6c0f2301ee062226dac9215182c4214b4d2b1cfd79721302751f125416b71205843f115dda63101ab0730e5300bc0e097b7d0c3cf3e70ac199ff0a8d84a50313d80802a6f556
  | 4, 1 => 0xfc8729f3f7d4cfccf4374d62f1f26375e1793e04dfb468badfb2d497d9949b0cd83d51ded4bbef90cf4ea8c9cef32748bea0ea53bd87e9c6bc14e06eb9e15b75b924f81fb380f452afa81b0faf0c6f93adacba9e
  | 5, 0 => 0x18e42fb71832e9651798934f1778af7217741bad16efa74116783a9e1636dd1515f02de11518b3eb141898e413e5bf4013b3ef171334574d1308006d12cfc27e1298f75812676bd212342734113fdd131125ab6d10b947ff10637de91014cc6f100959bd0f9e15260f19701a0f1348b10eff39590eba73f50de649600d6f73010d450e360d289b0c0c3404f00c1b677d0bc021010ba981bb0ba4bb800b26fc1a0ad2e25b0a40f5c109b2045b092e78a00918622c090b30e7088bb5a1087a400707d3f549079d41630788313c06cd93db0687192e0661b96d06578c4505b56de4057bfc93055bb5b20466a4ff02e8f0f3021906e101bbc50f0154a86a011898d4
  | 5, 1 => 0x319c911a319bdc7c316e190830bef3d02ffe24242fafe8a02ecac6282eafd74e2e79b70d2da3e6bd2d76c6df2d2635142ce07ee12c6310772b8629b32b779e782b3cb3d02a33e7ed2a11867129e1bc4729cc3bcc2929b2b6287f415928479c4926c665862688e593267a6e7026354d22259cb4f0253cf0e6252c6809251956a4250f297c2422ce6a241e96e823e4745723accaca2278b315222e042322240e1721fe52fa21de306e210c77ed20fe1afd20ca3e6120a2b296206ab3ef204519eb1f0e0f911e9de8c01e6bba341e392e931e28e5d51e097ef51db4b2141db43cec1cf57bfd1ba98d1d1ba19a741b6c1e2f1ab57bee198ba65819817930193964d0
  | 5, 2 => 0x45684dff45472a0244ee83564480bcbf43e10f77425f7622422dad6f41da0760417dc3c74174c1fa416d9a2d4145b6cd4109c79b40ce7566409cfdb140999fbc4083e97c401f7aae3ff752573fdb94553fb28c083f928ea13f806ed03e0c6fb13db2f7453d1c93ad3cc415f23cbc23493cb150923cada9a23bf807dc3bcff8f03a67af1f39c96eda39ab21e7396fac9439461b443942c6f038d03811386efd813864d059384ac0ac379364b9378e803c3731812436c5cc01365e569836596bc3362f0d9235bb705035993e6a3597207c3580e81b356e24fc354d022e35490fff3539a70934fb5edc3454ce6d3395203c32aa72a8325f0a95322adb7532016ccf
  | 5, 3 => 0x5d4e66e85c94791c5c4830165be342535bd9152b5b9db6795b57864a5b355ad95b24cdc9598e7049590d833c58a2f56057fd435d57590f2b57462cc456c1c899569a538d564305f45569e957551ad82e543ca0595416dbd653ea4c8153a867b4537268f653614b7052e22e0052aaed6f52a68d34527eb6af51ac284e518e04025085cd135020e89f4f6ab4914efc7ed14d349b214d1aa9a84cf9867c4ccc873b4cb989dd4c393e624c18a3834bc567ab4b97b88f4b8d69044ad55a834abaf64249ef4f0e4936171a4921714b4910a9d348d6f20147e2582c47c9517847a7d3b0475382b2474f38004736e07c46d871c246c2a8d8468a141f45a0ac5a4592211f
  | 5, 4 => 0x7a8b22da7a72c8d2795a1d4778f8a07277ced43f770c521076fbb84b76d667a976cc3a81763963f276085ef6753dc1d675206d2073fe7d3373e332147304fefe7240153e7238f4bd722511f270b3d53270abba67705f5edb705a90026f776a736e889b2f6d6b2f4d6c84bfdb6c7b3ffb6c2f0c386bf74e9f6aa9289a6a58be586a14561b69d234846918816d6908d8f568d84e486813818967c3d7e967a8c96c670f078f67025eef66cf0d3c669408d3663c058d656ff69064b9fb9f63dd0c1c6393bf806387856e61d20d1061ae9fa9618631cd6169517c6104a94760d7439560c9269c60acc72f5ed7f1f65e78e9645e49cde45e41db3b5e02f9355dce6e09
  | 5, 5 => 0x93438233931da1a192ebaf4590e4c0b490e0d72190d5712890a93b0790822b7b9078440b905a1ae08f7457228f1c3ccd8f00bf818ec311728eb8e44a8e0a77cd8d86b7d58d530a698d431ba58cedd7b28cc04bed8c7d1dc78c3987d58bec3c9a8bde06548bd657e18ae016648a61837a898625748967da5d892f2a748924fd4c88d8fefa8886704b88505e6c884bc97e8730d2c386e9b81986d6915f851c10e784c314f6849563ce848555ec8470585c835feb17825e34a6824efbc5824c36c882041ad081f6fb3c8008bdee7f54b8607e6f49ec7e361ed97dc87da87dc1ebac7daa57d97d8bbe177d7a58127d0e717a7ce1e2e17cde9a267afaf0157ae55a1c
  | 5, 6 => 0xaa1c17a2a99e69eda9967744a978380ba938ba6fa90b5321a86db02ca7ec01bba75ad831a7467cbda6ae7e74a67aebb1a6140da8a509a85aa4ed397aa49289c0a4590d98a44ee070a406e1a3a28c66d8a21f4336a1eeef96a1bd9772a18238c0a141c63da1384c07a136307ea0ce7541a0c51d5da0ad6724a04af31b9ff26f769f0b42eb9ebc53329d7316be9d6b24159d5c59839d4e55d19ce0a0e09c9f47c69abdcb719a511ada9a4aac7b9a2a1c369a17fc65993ecf769912531298d43a1c988219af983ff4bc97cc3e3a97caab31977196d09767b56f9753300497045ec096dadc629666e2f095a32fd9952830ea9466691094662a119364f96293441b0d
  | 5, 7 => 0xc2fdb90ec2be03f9c28e6114c247f6f5c1ecf5f3c1e61867c1c62719c1ab6315c144040fc0fa329cc0d3836ac0b0a1d1c0a8a101c06242e8be7e41b5be0a7adcbd92b21cbc84aca4bc438363bbff544dbb7598b6bb180ac4bad55b33ba6892e6b9fc343eb9d46704b97208ffb9073648b736c855b7197fe9b70965b7b6f8b3d3b66d0e9eb59e5f80b5829711b45b01fab4327f0cb4069cc6b3c6008db383b02ab2cc3f57b2c56e13b29d5047b2531edbb147ad43b1468a1cb0d0c90eb0452eb6aff02890af29efd5af1fe4ffae7b6ce3ae23a0faae04e8bfad3f92bbad013c87acfcc02bace59042acba82abac88f793ac847c73abcacee1ab32ce79aa492d9c
  | 5, 8 => 0xda729234d9c39df0d94d1b1dd93afb4cd8bf337dd8ab9e34d809f170d7fcc02dd7dff369d7d40ec2d7b592a9d7a12f23d79628d8d703b7ebd6eca395d6c321e4d5dd2065d5d890a1d5b7dbe4d58389bbd572f9e8d4d8c689d491bd82d3eecde7d3d5410bd2c54143d2311561d1f55e16d1953d29d1799437d0ee9c1ed091e0e3d027d455d013f83fcfe9ffd7cf300a96cf1e264ace23d4d2cd7fd53ccd12aebfcd0abc16cc7662d2cb988ef8cb2b4b6ccaffa0bbcaf45a89ca90e963ca54761aca2d8d89c88fd546c8617e4cc8575124c840ee07c7bd8f9cc7ac790bc7662cb7c712cfc9c69870e8c642817cc5f2f9dec5633468c40e3fe4c3c4d411c39eedcb
  | 5, 9 => 0xf0cf1fb9f04de4d0f0362173efb00889efabaa76efa17d4eef5b7dacef14a3c7ef058d2eee8256c9ee7248e7ed254914ed103450ec6b7e2deb9afedfeb872384ea5fdef4ea44a261ea0f58f4e9ed1a1be9bdf770e96af1e3e904184ae8c4de86e897d797e7facf28e7abb036e7961fdae63a8f86e59c06b5e4e89f0ce4d1d453e4cd1ab1e4a9881be4a864f4e402eeb7e3fb1b9ee3923d80e3776a04e3520368e339bb73e3315631e2857fd9e246e1f9e24254c7e23d500ce0547f64e04e4b42e025019adfcc82d6dfb8a7c8df749b42de8d07e4de362c37ddfdffa2ddb765dddcfac3ccdc795b26dbfc0d33dbc83f0ddb9f372fdafdcf1dda995020da86079f
  | 5, 10 => 0xffe08d98ff598934ff4de68eff42480dfe3bd0f0fe263805fda42010fd81c525fd7a3b24fd006774fce5abddfcd358a8fc5cde42fbd708c0fbb2934cfb99cabffb837d8bfb28128cfab51d75fa3c4254fa25bf82f9e35684f8c2bc2cf8b34435f8a5d745f8140511f80dc176f7cd4de2f6d5d716f697bbfaf66ae5e5f624afe6f61e415ff616b994f58d7ca2f52f1efaf4edd909f4376d57f401cc6af35e44a9f3092c35f2d144b1f2c77b65f2acf904f23584def1f1140bf19efbabf14fb2c1
  | 6, 0 => 0xa5ea0cb0a35dc860a25075a09fc9a2f09d5615e09861a1609849b900911dc9c0905667e08e562c908cb62d7089a5151086040e808564ad5085441ce08437135082031f507eedba107c9889b07b8f21a07af2210079fedb6071d8bc606fb40ad06f2d4f506da2e1a06a1116e06a0a8b20683aad40673099406578c4506501191064b678905fcac13059bf561059556ad0561b8830518c42f050164d804efa47304e6fc32043e946a04399c6604190c2103e6e12703a35d5903637dc20360f0e0034eb3280344dad50327e35d02c5f6c702a14e4902497a6d021cb8f401d9626201b9732901ad7204010ba58b0104bb0e010096ec00f40223007e9c74006c1047
  | 6, 1 => 0x121f7bb111ebd1c811e3df1f11cae0e511c5a9ce1176c6ba1167d789113fdd1311220378110efc5510e6796710b7754b10a8febb1093e50c108c3dbd1082ec4a1073920d106f48420fd5943f0fc28f8f0fbe4d3f0fa28baf0f928b5d0f7808a70f6d3dfe0f6c1ad70f6995bb0f52e3140f48b5ec0f3e738a0f023c480ef90d560ec8c9fe0e8bbc980e15b94b0e1447a00e10b41c0dc1cb5e0d90ee5b0d8b24590d8166ea0d6fa76b0d3105650d30742d0d17c8240d087d160d07c3780cfe4fee0cefe9c90c8fad9d0c64c3c50c55900c0c0931250bc5e6020b7dd60a0b64bb810b558fbd0b5391130b2a332b0b2506200b1c70720ac910b50abc543e0ab03b97
  | 6, 2 => 0x1b7e503b1b7c72a21b5c773a1b2931cf1b0e84ca1af41d2d1adbeb3a1a9445481a900ecb1a7309711a2402cd19ddf25419c60c2b19992de3198c49b219558cbe19306018192c30d818c7bcde182250d3181df2c017fe38e017f93a5d17e9457517e5ffaf17b736e1178768351737d91f17295bb516da1c7816b1998a169734e716621c9b165cf7071652fa55164b56121628730615ef509b15e083191583317e15827c9a15793bc61577cfae155a82ba153d2fcb14e8226914d39c7d14cadffc14c6550f14bf4fea14b0c4af1498a1f71475023e1405f3fe138355ed1373e32d136dc4c81362fa7c13187bc312f2d58512c2b1e112b537ef1232e25912269e84
  | 6, 3 => 0x24539060244e31f6244404ce2422ce6a23c4502723a95a6723a5f8c023a270e6238eda87237d57fd22fd266122faaea522f4046922df86fa227ab9b2227990fd2273a1112208dd1a21dab75d21c7cd3d21a542d921913a05218e9d5421564d602138a0e0211903fa20bab56320b8077c20b4c33420a2b296209ce8d12066ced5205edc2c205cd5fe1fa6b1fa1fa168121f66bbd71f46abd01f057ac01ee540d41eb6bffc1e997eb51e677cb71e5479491e209c5a1dda59551db67ce51db43cec1d850feb1d4950221d3f3b8b1d3f22fa1d3d6e001d24ba1a1cdd97ff1cc425911cbe20081c89ad701c1e8ee91c01d9f31be3d1da1bca1d621bab713a1b7ff30e
  | 6, 4 => 0x2cf8e0622ce768e22cb94dc72c79ab502c48308d2bd534e52bb5b7332bb061dd2b81cba02b779e782b73db8d2b7297ec2b66d3a62b4fcd662ac990da2a8b3d622a64a20b2a4794a92a1e0b64298e5492291666a728f6b2cc28e6193128a25385287775f1284a3822284245792825de5b281db99b27feae5427c160d6273b7efb273b1c932730388e272bda7b2722518d2721ad5326e3995a26c655a626c0a04d269a5216268a740c26867159265cb86a264e2d2f2635478c26225d6c25d4fb6625bf9bf8258c636b258514e625788b732553f33c254da7342533b65c24ff982724f23a5824b70ae824a5767f2490b5af24906455248aaba4248898ac24875444
  | 6, 5 => 0x356fbc12355900d335559b163537f3e835179f88350884b734d01e5734818d70347c6b083446c5d83445ef7a34224e7b3411cf6b33fdf1f433f7311c33f4cf8733c8c9a033c6318f33c50d0f33be3ee63333549732ddda8d32a99b1f32914f8f326d4fa33233d7a3320bd2d031bd0a8f3184f8ee317a79e731524084313a646831294358311f612830e95c3f30cfc63a308bf1db3075a1f0306799ae30583937301224d92ffd5a8c2ff034332fd86b8e2fd1b8d42f9dfa9d2f5c08512f30f8b32f2af44a2f112bb82f0ad3f42ecac6282ec9d48f2ebbea4a2eb6289e2e87175a2e3c07f72df7cabc2dedb7a12db64c442dab97a72d7e01d42d760f2b2d70df01
  | 6, 6 => 0x3ce4a6373ce351963c8fb8b03c61a32c3c51663b3c31598e3c272c663be245f93ba9babf3b9532173b8cd3003b5d5fb73b51cf553b3cd09f3b28b5873b04a4923af880cc3af619573aec8ae43aeb4be93ae32f383a9d6e1a3a9536e53a6047693a37aa813a202f0439f87e8039ced14f39a11e3739622fd23954792f39373e4a391aa72538f06e3f38ed809838ec148038e2b2b638b05d8238af2f3038a10141389ca32e383767b2382e9f873819a12637ff4b3237eaf72c37dcda1737a1b57c377601e63770b383373a34b5373a01fa3710c2fd36eb759336b8d9ea36b75ca43671ecc6366287393644fc5336012d0835f05b2135e37f7e35b3f73f3584735d
  | 6, 7 => 0x431175db42ce64bb42bbfcb942984a3a42947e27427da94142605dae425d95f7425ae82e42414604422d840a42138a02420dc38741a63192419c046a418d29db4187460841670dbd411663c34113fa71411205b041112cfa4107d88840c31b77405f51bd4017010a4001bd473fbb95a43fb28c083fad0a693f92d3bb3f7a54163f7774333f738c033f7243763f5f64b53f4d5fdf3f43526a3f37178d3f030da03ed83b4e3ebed30e3e90d9853e87f6893e821a323e8003e03e7dbc1f3e7af60d3e768f8a3e6861ff3e511e873e510a973e42cea53e3b30d83e04539d3df1a1d03def0a373db1acba3daf095e3d8b65603d785ef63d5de8d63d5b0d7b3d09de41
  | 6, 8 => 0x4bda12934bc96faa4bc312f14bbeb15c4b43c5ff4b27d8d04b2155074abd24564ab9ba2c4a9ee4464a9024974a66748f4a37f7ac4a2dfab149f2112d49f0b53449eefef14974ce89492126da48fd40b848d0a6aa48c60af348690c0c481fadd04803610847ff926647fef07647d4e02a472c69ad471a91b746d9ab2e46cfa1b446c1f8df46b5785d46b264bf469eb511469487e94672783946116fa446082ea845eef3ef45e7e5e345cc6db745b812a54598b6404592211f4580d51f4536b392452ebb5244ed9d7944e0db0f44bf566544a97e58448c9fb84488c10c447fc6e04474e55e4463e118440aeae943ff40f343d11ad043c7a0c4438eec9e4355c04e
  | 6, 9 => 0x54c2a3fb547a4e99545da11154315dc6542592bc541cce525417078153a015fd5398433653918ac253647905535d03ee5347d828533e6648531d697f53115bcc52f7ff1a529f391c5288138451c8eb5b51b6e7195194e50a510041c450ef882b50d5e53b50cea94f50bf94de507b9feb506120c1505817f750547df94ff2808f4fbeecfc4fbdc12e4f6d03d04f4884fd4f47d5b04ea8610c4e95ce0c4e807fcc4e74b2044e7053f14e597bbe4e3cd1224e3aaeee4e326de74e2dd50f4e00b3c74d9e16764d44f9ec4d0e90db4d0028c54cf0021b4c9b1a314c8aab794c84a4cb4c7972364c6a1b344c5f362e4c5957174c438ddb4c2798c84c1cb2944c1932a3
  | 6, 10 => 0x5e61b2975e49cde45e42f1575e41db3b5de3ddbc5dabef535d780a6b5d253cfa5d21162d5d1da5355d1cb81a5d128af25d11e9f45cdac1955c7faa3c5c6c07d35c4fb9535c21b93e5c1a99c25bfc5c655b0a8bd15acc7d0e5a9d51f55a4646195a18dba65a11c77959ee613e59989d715995b76a598e704958cd45a558c5df3a58baeaaf58b94e8858b0f5c858ae60ad589c0e4d587159a6586e5b35585b234a5852ebf7584485d2580234eb57f0e45457be701a57bb0aaa579d1dcd5792389f569d61115664a448562e462556155ef95610f047560c654455d6c21f5598aeb25579a3635548c8865540c07955299dee550d027b54fa364654f0091e54cf0090
  | 6, 11 => 0x6609bf9c660976af65eff8e365a9cc0565a71bb9654d85fc65269bde650d90cb64ef770264ee4ab164edc9ec6460b04f645fbf29644dc32a643547f563fb72c463f3801b63eef9d66347d15c633fdeb3633ab3c263369ddf632d5ca663284c5c6326cf51630c680c63049af162e1e1fc62e08d9a62ce5563628b6955626bf73c6247a86962446ca7623eb3b06239204c6226592f6219f55161fc3b5b61f448b261e0f83561d90a4d6143eca4613b883b611c149260eca3c860c9269c60a200136092162060885ae0601d967560106f9d5fcbcda85fca66f45fc5ab0d5f7ae09d5f6ddc175f6b37ed5f4015295ee43e085eb796855e8c73c15e78e9645e6a5e29
  | 6, 12 => 0x6e373f616e328c4f6e3169286e1401c26e0469696decbc216dcf55bb6d773b246d3a724c6d332c586d2d17996ce6ec666cdb079c6ccd19e46c7137b36c0473bc6c0226816bf63f036be3de6a6bcd10b46bc7c92c6bb9c6c56b93f2a26b790b236b2251fd6b057f636afe0f5a6acd16786acc859d6ac8278a6aa168806a9a9d5f6a8833196a4799b96a187d0069f4e19369e5ad266973d69f68fe7a0868dbf7e268d84e4868c2ca2368c14f6668b2219f68aefed168a13e3d688fd82468834ab6687e340268440def682cb1646811bab8680750ee67fd05de67dfa05c677385c56749e17b6744bfcd66ec8b3e66b53ad566ab9d1b667dcdd8664af62d6620d8a1
  | 6, 13 => 0x76958fca768a1e3d767584b67601675375ee7d3375df8419757cb16275206d2074ec073174d6f62674b2cc0b74b18e97747732b774689730745dd68a74350ca5741237a87411fa5573eb039973c899e973b428df73704d3c73554ead734f064c73454d6273329b7773122a0e7307da7572d521217296187d7271076271d618de71d2162b71b96b85716ab64c716658397137f53f711766ed70f05c8170e5eac670abba677063c58570623e60704a576b703da717703aef6470179b997010d59a700f641c6ffa12886fe551b86fa5724f6f9c625a6f73b8e76f2822876f1e3d786f18ec306ecae2136ec37e6f6ea3b76f6ea1a9c46e9b1c076e953b336e46e721
  | 6, 14 => 0x7f90a83b7f3b10b37f2e2efd7f1205697ec322287ebf8cb27ebdd8007e9ec96f7e8bdf4f7e8260917e62af9f7e2a9fc17e25e6c67e1518797dfe02007df106827df0c3d27dc54e187d9b80dd7d8143527d7ec7757d62109c7d5077d17d1251247cddf9b27c593f477c4b27f37c3012557c127c0d7bf473d87bc730c97bb8caa47ba6a0847b9aa50e7b983a5f7b7ba5c87b5c97007aaea52f7a7b182f7a6fad297a6127937a1c6bc57a1a77977a11a5e37a11995f7a0ac4a779ef832879e9121679c21b8779a122cf799314b7795cb23878f4514978de75ba78c034ed781d5c3177bbbee0779ccc96778ae48b77088c4776fd90bf76dcdcc476caf9ef76af4f20
  | 6, 15 => 0x86bc162e86b4238586a8152086a66b5e86a56435862ce8c18627c7f98624f82e856322ba854b370384fa690d84f1a21c84b83176849995258497a131849563ce847b4b0a8479bb1e8474bfdd8447e6c284147126840bb8b2840256de83ef19ca83d32e368384af0f8382fcca835915458351229c82e0d52182c9817882c3506182bef17c82b0664182963a94827da032822bdb5782119ea88203ee148200b89381f9c0ec81c5151981b1d9a281a34e678195d46a8174b8eb8174095981736998816940fd815b715180c4581b80c06388809dd639809978268091ea07808f4afe803207638030621c802fd51a7ff46b2d7ff2b38b7fd0c4d27fb350177fafb30d
  | 6, 16 => 0x8ff723b98fed28ab8fc981678fb994fc8fa9e4c08f98c2788f4df12d8ed1bc958eb8e44a8e8319d78e5c1a8d8e30d1408e0a77cd8dffdcc58de91a308dc195ce8d8f6fa38d72069a8d5ac9078d38fd478cf0cc8c8cf0a0738c668bb58c4b7d458c1ae9a28c00885b8bec3c9a8be773908bd657e18bb600a78b7ed1c68b67de5c8b152fa38b023af38adaa7608ad9da4b8acef01f8acc103c8abb7c248a93a57a8a88845c8a4708ae8a41d5fd8a3c47f3899367468989e411896f64e0894110a08924fd4c88755b6a88620ebe88123a0887f76fff87f2b8d187e909da87c4306187b63f3587931c5a87917655877bc86f874a17ac870fedd986d3abd786cf4c1f
  | 6, 17 => 0x96e4920e96d3074f96d1d21796c5d0a296abaf2096a6e04996a35814969bb2cf968bee5e96819824963883fd96188b419612b0a895e8797d95c20b40957ae8b39570bb8b9568291095604f8195231b6794c5f73894a946f0949258d894839629948107e4946a892a9464aa10946432c89417af2393d782a193b6e7c293ae00f09376d27d934d9e229348137e931f850f9313747992ec556492d7397792a240f69290077e92818bfc926b51c19267f92e925238879237c341922e4737921cce8692062e8091fa0cbe91ed566a91e923f291d9a65c91c38f8091a518c791968d8c914c349991439a8d9119eeea90ebafd990e870ac90d1e1c59022f2f490160b8b
  | 6, 18 => 0xa01444d39fe691bb9fc60e359fc1fdfb9fbf21b69f6ba38a9f1efa409f0b42eb9ef8ea839ee626cb9ebb27ae9e688ec99e5c57489e38fa119e1b65679e0bd0e69dd1fc989dd0dac19d9c29849d93a7039d7f707c9d2246349d20d4b69d0b83229d09be919ce0a0e09c566dbf9ba0cef89b812e3d9b793b949b4118e19acdf3c09aa10fdf9a5767fe9a50080c9a4b9d6e9a4a57c19a473f5b9a407f539a3d12339a2a05299a279f1c9a034254998d69fa998b2a4b9931cf0c98f53d1198f0091398e8ac1c98e84873986fef9198595d5e9855cb669854aaeb97e1eda197d940d4978fb28197842f2c977429b59747cbaf974559f5972541e097134d6596f87c59
  | 6, 19 => 0xa7d45f06a7d44645a7c0a3dca797f72da7864c82a772ad23a73e1758a73ac69ca732d3f3a6941b8ca691a1dfa67369c7a671e36fa6308f79a62969afa61f418ea5ffd31ba5d15a44a58b50e3a585e37aa56c2a84a4a33323a48842c9a456ca9aa455a773a4389ceda4169e29a406e1a3a40058e1a3f9d106a3ed2a15a3e0b635a39e315ea3982907a3520c6da3438132a3401146a314bf01a302000aa2ff45e7a2fb4044a2f337f9a2c5c88ba2c2a064a2b073a5a2aab4ada27f6901a259229da254a6b5a2461b7aa2321cd2a22837f9a2183d3ea20e1cdea1bcb35fa13b9cf2a134d3a6a0f9aeb4a0e15dd4a09d81efa0737121a0624910a05ab407a04aa110
  | 6, 20 => 0xb09eb758b08573ebb061e0f4b05e685cb056241db0452eb6b037a77cb01c515db00f4014afea2676af8be352af2d3541aedc232eaedbf317aebc2f10ae7721beae46a6ebae4334f1ae40550eae1ab203adc9c845adb1b06badacf839ad8f8cafad82dc70ad324c3bad29578bad1c7601ad1bdf8dad13ece4ad07ac18acd8d125acb7cdfcacae7fa0ac760208ac52a32aac26ca82ab0b9261aaf4cb83aaf00d41aad909f3aad62ed5aab657baaa9df7b8aa1ab030a9f22d42a9e7433ca9bd0b92a98c62f2a9822e93a97d67e2a94de9ffa9292844a924cb54a8a41cb8a8a0cf16a887e7ada86d0c6ea86081f2a85eca22a84c9c83a82d93eba8113b9da7fd7382
  | 6, 21 => 0xb8fc2a71b8dbe971b8cd07e5b8733a1ab8689672b85bf7ebb85319c4b83beef7b830fc8fb822bbdab7d6daf4b7b18d95b72b2c94b7109e8eb6f954ccb6f454ccb6d4f1a7b6a7689eb692f57eb684c659b5ab9e75b5a28c09b55d68c4b520b20bb5177875b4b7d4cab4b57d1db3f2c92cb3c82babb39c8dcdb398a9f8b383b02ab3829b06b3696a87b33dc639b326b90bb309206bb2e66096b2e4596fb2cce52bb2b2e167b29dc988b2704e0db25caba4b2371fa9b22fe2bfb22f81d6b21b29c8b213c830b1ff3fffb1f5ae33b1e62c9db1e61518b1cd097ab1c8ab67b1974596b178c1d5b15d5f02b159c7c7b14f5ccdb11f0225b0f3212ab0d88737b0bce50d
  | 6, 22 => 0xc0cc9741c0c75710c0ae9e33c0885cafc0711028c06b84f8bfb893d8bfb34ac9bf8dd017bf394c8abf24023cbf1d35f2bf1d1a3ebf16cd7ebed5b13ebea7fe26bea2c570be99718bbe66c617be5c767ebe0701a9bdf1a677bdc57005bdb0ef3dbd796f91bd6661bfbd3534ffbcfa0498bceb72a3bce83af0bcd84515bcd428c6bcca0a87bcbd5b30bc8ea691bc656c28bc446840bc3a86cfbc1593d3bc00f899bbd019babbbef870bbb2f9c5bb918d30bb53f5a0bb4d85a6bb461cbdbab12a4cbaa55e62ba879237ba474c21ba2ad100ba1ae409ba0b1c8cb9f99029b9b072c7b9ac14b4b9ab5719b9a94707b9a1e78cb9906261b9829b07b981cef5b9579f24
  | 6, 23 => 0xc9ba3ab6c9a1bb8cc988c552c97862f4c96f31aac96f2c50c8fa5120c8912337c8748d36c8285d58c80c3d22c78e962ec7662cb7c756dc3fc74f9a2dc74ccee2c7480a8bc7239df9c719e5c1c712cfc9c6dcc592c6ac33f4c69bd9b8c66c9d37c63d621fc639144fc62774b9c5c9ae28c5b404f0c56b547cc52c6c34c5280e21c51de0f9c4f5bed8c4803f25c4731048c464b72ac414f9b2c40e923bc3e3b909c3c4d411c3beaca8c39859b4c373463dc371f83ac369ee87c3590c44c34456fcc3244705c2dfe85cc2c1c99bc290b594c28c97fbc25a6b9dc2513949c24694bec239db58c231e8afc21215a1c1d09c1ac1702d2ac1451f93c12d3e2fc0f95a07
  | 6, 24 => 0xd0ea3e0bd0e8847fd0d42008d0c9f2e0d0bd8f1dd0a79cf9d09f4900d09ece23d057f683d04a24bbd0375542cfe9292fcfdbe628cfad3f19cfaabe61cfa739f2cfa0a7e5cf34d542cf19a73bcf102792cf0ce227cecc95b5ce8aaad3ce80c4c8ce8081b0ce6c1bc1ce3a3440ce17ec6acde4c8c7cd8e295ecd89f3e5cd865c86cd59d6a9cd4e5cf5cd1b14d5cd03003cccc2a69accb71c3ccc40eb46cbf044a3cbbadb88cbb2e8dfcba1cf94cb9ece44cb9e1629cb5af341cb488b17cb1c8f60cb105fc9cafa9e0fcae2410ccade67b9cabc4695ca93a47eca5e0f27ca5cded5ca55999aca4fa902ca3c966cca2fed42ca249fbdca0b1b06c9e893c2c9d7c83f
  | 6, 25 => 0xd95e584fd94d9a70d9360f9bd91631d7d8b87799d8b3f432d8a6a0c4d88b84eed888f108d8795f5dd85ecfedd856fd3bd84be5cdd7dfab8ad7b980eed7a9dd02d793f238d778ca4dd76735ddd75a7235d7527f8cd74fb7a6d73371f0d72539a5d6ddaf59d6d585f1d6c6755fd6bef6a5d68c59add67feecfd67d653dd661eddfd65af43dd6589e41d6495becd63a014bd5fbbf08d5f29012d5e404d7d5b7dbe4d5af0ae0d58bc035d57017ced55fcbbbd512671dd50839f5d4bc7666d4aaed5dd49c18a4d49a0465d49346f7d44fa7bcd3677577d2db2e6cd2b9a82dd2336c2bd1b456f4d1a2dea6d1949227d18d34b0d134d817d11b12e6d0f4fad1d0eb4235
  | 6, 26 => 0xe0b11bfae077b770e061bc1be05035d3e041f861e01f3f84e0047ba7dffc88fedfd53beedfaecba1df8d7722df885b29df7dc053df19a25cdf1613c5de946700de7c1911de34eb93de1c3ca4ddcbf7c6ddc1ca9eddbfd4e0ddbe0f3eddb5569ddda84081dd9ecafddd8af5f3dd738eebdd5b3cb8dd5297d4dd3cb31bdd161f0cdd0af9d6dd061873dceb2995dcd872c6dc05d3c3dbe77eecdbe5a3b0dbd3eff0dbb24489dba65e80db953b2ddb88c7ccdb584bd2db56afd9db49c097db491e0cdb31d550db2ad9ccdb240d9fdb1c69aadb08e546dae11e97dace3597da6a61bbda37c762da1ad529da0d8053d9d9caedd986db3dd9665b0dd9664af8d9626edf
  | 6, 27 => 0xe956f5c5e94def83e9346282e90aee01e8d0690ae8a955ebe895a9bbe8887b9ae86f8abfe86a03aae8301f50e82603a3e802d347e754ff16e74efb12e73a8477e7268ca8e6e78b0fe6e63d0ce6b50914e6af2b1de695b4eae691d86fe6394cc3e61ed214e608a5dee604fa66e5c88bdbe5c1bdc1e4a9881be49b982ae49b5044e479cfb3e3fbbb71e3d394ace3ab41b0e3a946f4e3a89315e36470dae35a0d49e30783c7e2cd70fae2af623ae2a0f3ede29f5ff6e29a6ff3e2731c26e268ddb6e260df00e23620c4e226a750e21a6657e2140423e20e179ce1d0bb50e1ca341ee1a77b6ee18d2006e17b467be151a343e1240f60e0f74839e0f2297ce0c55794
  | 6, 28 => 0xefd891bfefb00889efabaa76efa17d4eef8e932fef4e6d0fef37aec7ef379b94ef2fa8ebef1b4834ef125afbef058d2eeee29b72eedf47b6ee99a5adee6e8274ee5863feee5164fcee4de464ee46fc1aee33d1baedc9de6cedc2fdfaedadbea6ed9ab783ed95db0fed949f69ed7d8dc5ed7a7787ed62b8e7ed57e7d1ed4c0d11ed4b416ced390052ed22be7eed1a6178ed158b56ed103450ecfc45faecd681d6ecd4d59eeccbfec4ecb28b96ecb0435cecab776dec54addcec4e4abdec29cb9aeb7d653eeb6a31d7eb4c06d0eb34f684eb2954e7eb0c3b17eae60f57ead2948dea9b015cea8ec5c9ea7c3df9ea51983eea44a261ea0252cde982ea57e97469d6
  | 6, 29 => 0xf641796ef63379c2f62da5fcf62b3bb0f6234d6cf6234907f621bd93f5f609c9f5f2353ff5f11ac4f5ef5844f5cf343cf5cc7212f5bae453f5b7ec06f561ad69f55d4f56f554955df4f39763f4cadea5f4ae0c01f4a9adeef4a18e11f4693fa3f45458cbf3eeb661f3d80f8ff35e44a9f3335a80f32b67d7f32b0cbdf3092c35f2c1d930f2a91a14f2a8f1bef29435fff2234c8cf20e37c8f2067172f1ffcf8ef1f1b833f1e63de8f1dd428af1dbd10cf1c67f78f1b6f44cf1b5b124f1943f3cf18f169ff18def1ef18c313cf1730fd0f16fde15f16ba0f7f1442962f1326b96f125f64df0e7c719f0c2a1c7f07fff48f0510556f04b9efdf043ac54f03065a5
  | 6, 30 => 0xfe4fe69efe44f287fdd6368bfdb43bc6fda98652fda6081ffd97ff60fd903badfd849c55fd6ec888fd672136fd5d1e65fd3bef76fd2b5a92fd1c07ecfd0faedbfcfde5eafce34b13fccb11c7fcc67361fc9c6e78fc8a76a9fc587e5dfc42efaefc2e4db6fc0fe55ffbfa1798fbef4f68fb90ea0efafc3186faa8817efa9a1194fa73bbebfa673c13fa333b77fa2d2272fa20ce0efa10cb19f9ec6150f9ddd615f9c72886f9aef4fef9a70255f9476585f93803aff9342503f8d9085df8b4d212f8aaa4eaf85ab88cf8565a79f84c2d51f8341dddf8012445f7bcd9d2f77ad21ff779aef8f756a7faf72bb60af70381edf6eca9fbf6d97cb3f6915a70f646074b
  | 6, 31 => 0xfff1a167ffbfba54ffb1e0e2ff4db042ff4090f2ff3a1147ff086d62fec6ccf6fe928788fe831f6bfe6797c1fe5fa106
  | 7, 0 => 0x13eff2a213b11e11138de7e01360e4ee136034c813513b4f133e53aa12b537ef12a18ea912911c17129012fb11eded4111c9092c11a4ff49110efc55108d389f103c0c781021ae200fb7291e0e535d710e0ed9b10dd078420da7c2e70d7a0fcf0d1cbd9d0d06e8cd0cfe4fee0cb30aa00c86c5d00c6c3bb60bae98a50b9c72df0b48c5080b0842c60aa731dd0a61be480a2a4d4709fa095308b22685084a22e507c6a9f607ae1fd70798f6de07338ea606d1751806bba5ad05c3837705aa24fd0532d7d904f68395047dfe24046b1404041748b903bc08e1035dfc2a0324d97902f47b3702e1c92f028886180255415202082aad01b70e45010ac4f500938f6b
  | 7, 1 => 0x23e28a7423c4502723a270e62354241322faaea522f649eb22f24b1822c5beb222845b3c22501e5f20be759b206ae64420526c431f7b8d121f2f8be31e9cab2d1e5ffe461e28777b1e1771bf1dda59551db9ec4b1d9a5ab91d91f5001d6ca7a11d62988e1d3f22fa1d0875811c560ed91c5425831c319ac21bf7bff61b56bfcb1aa4be2d1a9aee7c1a928a1e1a91d40d1a62698f19d6179b19c9e83219aec82719992de31984bc331966636f19149f5c188120f01860fdf4184a17971813c598172b694e16da1c7816b52903163408721613cc49160ddf1e15ef509b15ae8bb315a8fff11596a03315598f471556ccb014db623014b0c4af1480e6e8146dfcc8
  | 7, 2 => 0x377841df3759a1663740a3d837182ba53715366e36bd029f36963e3e3676b51d3665544535a2394d358cc69835838daa356fbc12356232133545524b350117b93447ec9334314ee23403b20133eb7e0433693bf73333e92a32fb7fcd32b28bdd321e7fff3132d03430d5e2a53001f7392fcb9b9f2e7bce1e2e50a9132d5229572d4bfb262d0f51062cfbb4a62cd8dda72cd352332cb01bd12c9722672c6f002a2c1fb0cb2bfaa8ba2b767dfe2b2adfe32acf22902a4cbc692a1f67982a1bd2402977fb58290dee6d2880cba5286ac867281bb13327ddff6e272e52122721ad532712f5302680147a265e893b250f297c24fe2ef5244404ce243ab94f2400c93d
  | 7, 3 => 0x482c51374827ed8547c7b99347252b0c471e3efa46d9ab2e46d88ebc46b97d68469487e9462298c046143c894605dc0045b812a5453cfcda4532721e44e0515244af0f6d4474e55e447019ce4459b3f04403015543fd31f643c04f584387f8fa431d4bc242cececd426261c041927149413d2609412f39fe4111efac4107d88840905f014062abe9403a5e0d4013425340133439400c50703f7a54163f7774333ea8a84c3e738ef73e2e854a3dab42943d259e033d230cf93d108ec83ccba6203c272c663bd542c63ba9babf3b51cf553b24eefe3af619573a8d8f753a2789463a0e6a1239f22e5239c47b3a39aeb8e838927606382f77c737e6558f37b8a277
  | 7, 4 => 0x596f167a59432fa259150af958a27f90588f8e3a583fb40c578dbc7c571fb2125710d6cc56db778056b71f0a56896bf256663dab56421795560baea955e0e281550dad07545a64e853b38e7d53918ac253146d295307bb3f527c3eb851e8250851e49a3151dec7ec514beb6b50d7825750a9cf3f509a5ad5509347c5506594ad5050a1e4502b08da4fcc44234fc37eee4f95cbd64f93f59d4ed4ccd84e99a3f24e960cb74e6626c94e4911e44e077e694d6d05b64d0463f34ce237434cd0d6ee4cc3ba9f4cbcdbe84c84a4cb4c7972364c3208264c30f4b44bbeb15c4ba3b8a54b7e6b464b44314f4a80d81f4a274a224984cdaa48d79e6748bace3b48afe7be
  | 7, 5 => 0x6bb493446b24bb526abdfa626a9a9d5f6a40d81b697a20d2697146236968fb516960e11468b2219f68a6b6f0681b311e6814ce7e67e5d5f067b48462678fbd66674ee3b967150e2c66becfc06656e8786641bd6a65ca661c65bd3af56560822364b47ff6649392ed64631c6b64590dac643d7c716382d65862c90d0562c42fd262350c2562314f1c62108e6a61a8206b617dadb460830813602ffe39601561d65f7125c95f07c5e15eb01dbe5e6a5e295e5aa8e95e5360485df847df5da1bd675d253cfa5d128af25d046e5a5cff4ec55cc1b7845c5a13245c53f3345c2670d65bed38c45bc1fb725b96f7ca5a70db745a3ad8585a0d254059f9c10259c8ac61
  | 7, 6 => 0x80497a207faca8a77f00fd917e832c367e3f38e17d655db77c9cf3557c894fcb7c03d30c7bd9e3f57b9883d87b7a57477aaea52f7a6f5d927a60f76d7a3b16097a06db1479a122cf7969d9177969d0d578bfe4dd78a0d223781eaa34781d5c3177f7089a77d58648776947df76b6a92776aee7b175f3befc7553757e74fa532974ebba8073c899e973756e2a7368aa65732b2e6373122a0e7307da7572ee7a6672b265a07277b522724a020a723e75997227a3f7720b91177193ec2c71756e7e715cd1a2715c2b1170e5eac670df0049706c4b3a7012a60b6f802e8a6e6b93aa6e63c67f6db025176d43eb706d1e9e116d07571e6c57e2ae6c4685b86c378e47
  | 7, 7 => 0x8ed5edec8ecce2e08eaa978c8e7f77908dee5ec38ddc32168dc195ce8dc169008d93e2e28d6433778cecbf088c5c74918bfbee338bdfa72e8b9b6c9c8b6e00648b6a5a9c8b11bac78b06a4688acba3c58a8978528a4dfe6a8a09c3d889f8d1408967da5d893b6ee68939fb018921034788e695af88d61b7c88b0ce1d88a868648874f54188620b21880c66dd87c153d98782eb1a8754f347873ae1ea8720e18086d94c1c86a151df8644905d862d61ee85e656ce8584d33c84f1f28684ec8aff849995258425940683e0393983b7cccb8359553282c3506182b0664181f9c0ec81a34e67815f13d580f2b22f80e6ba2880c4ff17808f4afe806682f880604a0f
  | 7, 8 => 0x9eb06a309ead80509e1fcdcd9e18a21c9dddb7799d66c1889d0800399c88fbaf9c82837a9c50ee849bd2e6539b42bd1c9b4118e19b22606b9ae5cd519ab9bbc39aad10139aaab3ec9a6ebf039a6e643a9a49eb4b9a413d8f9a3d123399bac2d299b70a9599915d5d990b950698e848739854aaeb97fd11aa978b969d9748326c96d9200a96949104966b7272963883fd95e7c9d995c00f2a9542fd2f95359a839529b47695231b67951da83f94ee543494cb457c9492baf7945214e9942461d193b1546b9313747992a1507f921495bd91bf43e1914e67da912469e990d45b5990c8eb1b902d9b1d8fd9ea318fcd41c38f3fc07f8f2e36f88f1e4b378eebc47b
  | 7, 9 => 0xabee3135abe49c9bab51bbe5ab446848ab3598abab22ae8bab0b1887aaf0cb7daad909f3aab8cce1aa634ffdaa1596b1a91d1ed4a8f52612a8dc5b16a8cf3e23a85510e3a854fae3a849c164a84184aaa8113b9da7f7c05aa7827537a7441ef2a6b295c8a693548da691a1dfa66e5b36a646568ba61f418ea60383aaa5e981f8a59e925fa570a2f4a54a2ad5a5209103a4d15795a4796afaa450c82ca3f9d106a3438132a320f671a320ed79a2fcc8f3a2e9192aa2a4eb57a2639c6ba259229da2461b7aa23e2a67a20e1cdea181e5cda0f9aeb4a0a339fca074dcc4a03251a4a011bcdc9feeb7139fcc82039fc759889f94fe839f3b15ab9f3a29c09ee33400
  | 7, 10 => 0xbe4da12bbe2fff87bde303d5bdb0ca75bd6a5841bd2f07a4bc339c52bc24559cbc2138b1bbfad706bbd7346dbb6075b4bb60693ebb4453b7bb2fd193bb273ed2ba692e42ba08d5d6b9f7fe08b9e44ad1b9a1e78cb9237e6cb8df43dab8c22beeb884762cb83e0cd0b80f7b03b7f8aaa7b7e60588b78b7eaeb7843348b6c637d3b692f57eb6883fefb684c659b629597db612966bb53bf8dfb49b410eb3ef1385b3a49f9cb32eb265b328d914b2dbb0fcb2c23f2eb2bf2806b2983c36b256343db1cac194b1be7e3fb1a31a57b137e0deb0c62442b06d15abb0177bebb015ebc9af11787aaec82196aebc2f10ada3a8e3ac92327bac883682ac827441ac4ca8ce
  | 7, 11 => 0xce05024acd2fe4adcd27abd2ccf0eb90ccbfa9b5cca92c4bcca22f13cc97886fcc150069cbe3e707cbdb6bcdcbb5c97ccbb44919cba15ef9cb7fcadacb211e44cacf85d9cab863c4ca94471fca249fbdca2333a5ca1be471c9fa5e86c9e893c2c980b6d8c9120a05c86c584ec852c893c776cb1ac7345447c719fbe5c613a084c608f615c52e5041c51de0f9c4e75b56c487561ec459a306c414f9b2c40b25b7c3de4053c3d3b4b6c3a6019ec39f9de7c2f38be6c2c2864bc2bc1813c2af5a7dc286d46dc24c978fc1881525c15cbc5fc10f8ab3c0cf4e45c0b07d3ec091edadbffab0babfe7c69abfe5e82dbf686c20bf031b1fbedaaec0bed5b13ebe5336d1
  | 7, 12 => 0xdbd0ac32dbbe23a5db8c3314db800352db49c097dac3b137da878644d9dbd9ebd986db3dd9734eaad9360f9bd91fc104d8e94654d8e87eebd82f0806d79c2750d77b8703d77b027ad774728cd7689ce3d71f0508d70ee1d9d6f05407d6cdc5a0d65b8509d65b4071d6232f43d5d1b544d596e944d585dc22d57ffb6dd54c3885d51f57ded50839f5d47f6eb5d429ab9bd416c17bd3cbf8bed35fe8c0d344e2acd2c56f0fd2a81be4d2a7be3dd2994746d1f5a638d1bd4238d1a1afcad195620ad18277ead0e010e3d0c9f2e0d0756010cfb83b74cf9f8124cf66dbd1cf579669cf3b72c2cf338495cf0ceabacecdede5ceae07d6ce61ee99ce1bc55cce1a53de
  | 7, 13 => 0xeb615924eb371432ead66b5bea6ccf62ea2d285aea28f22dea0464cae93eae44e911bff6e90f23dce8f229cfe8735510e78cd21de747f988e71a4670e64ec42ee63c5f15e6298e52e5d49e08e594c036e5935bdbe591ae3ce586195ee54f2149e504d531e49b982ae47f5872e442cd34e3f4709ae3e4f89fe3d65841e3ce9eb3e3b74587e32e0aebe306ffeae2f10b05e2df9440e256bea3e187f9dce16ae4f7e141b924e12572cfe0fb6577e07ae18be0689f35e067f7e2e047c40fdf8d7722df7d7bd3df6ed6cfdf6a64bbdee67c22decd38b5deb12eedde7c1911de61b443de3a57ffde11d1e4ddc1ca9edd6931c6dd6364badd4d5431dc6cffa2dc0eb7a8
  | 7, 14 => 0xfb103719fab3f2b8fa6fb826fa3c4818f9ec6150f9ddd615f9cf8543f99fef4ff9342503f901bbaef8aaa4eaf8982d12f877b20cf84c2d51f7fbb7d4f7e4d156f79304e2f6fe521cf6d8e801f655e143f6282e2bf5cb2243f553222ef4f3f8bef4a9dc6cf49f80c6f4611808f45f6b81f44aba23f4356506f3eeb661f3b68dd8f3335a80f32b67d7f223c2edf21592dbf2067172f18def99f1221791f1182d23f0fcca32f05b3707efa17d4eef7c2e9bef5a6810ef582bd9ef145c0beef6b1dceef548d5eed02179eeb1ec26ee3d40c3ee185f5bee0058a2ed902943ed6d77eced50bcccec3479eaec22ce5febf8754deba36d6deb7d653eeb7cf65ceb72f88e
  | 7, 15 => 0xff8f7af5ff68884dff617a14ff079b30fee66449fedbd98dfdfdd231fddfcd75fd4a30c9fccb11c7fcbfcb7bfc9e10fefc6952f2fc0d1197fbdf5e7ffb7c647d
  | 8, 0 => 0xf553222ef49f80c6b9a1e78cb1be7e3f8b06a4688782eb1a815f13d5808f4afe715c2b116abdfa624e6626c94459b3f03e738ef7389276062cd8dda71813c598
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x28a64101b2080204
  | 4, 0 => 0xa29904070c300814000000132080204641004080040440292861035310120000190208004244019042102000c0101a2990406842008100064081d14c8203809824074c404806a0649010008010400190208c92048000000001800c0105a0192404c82108128a60101001081040000000d0c30081692601015210520164100409093248180060082d44c8201a4a1840d4132080e928610332080204a8980404004044000000000000c8103001922010130480e8a64101800c5103a4a1840d41410801904010200000001001902070130480e9286103510c920200190208c92048021260102c24c92066410040800000002928610300108101
  | 4, 1 => 0x3809824074532080c0064880424c920664100408411008080084080800c01050000000c0040440d0840102324812000018020b51300804006408180000002a29904074532080d9040102000c8104
  | 5, 0 => 0xa62024040000000c0000003000c91020021220a003204120a821008010c10684992401412108040000002000c810482a08400000000140000000801091060018020a00430414000000300000006649084010541080218601028000000442908402411008080086083000c810400100208c82108100000000800c510342908400004244040082082000c010100190206003244010240100524c0202001902094930080aa2601010000000300082200000000060a82101500852010000000200324400006008280041100001902060000001c0000002204802000018020a004244000000002801041040000000d51100806982090100109105
  | 5, 1 => 0x18020b511008080000003000c01050020220150214800000000253101201002122000032040e922010000000004a6082404000000000000002000000030000000e000000080000001c05002000020820800200410008088052440200a4a1840d0942080000848830000000600192200c9204800000000310440200000000000000000e9880901000c010500212207491008000000003d408520280a004000030041400860835444020200190208000000100080880001011000021220c0032040c0000001000c01050019020885210801924090000000005000000020040440c008208230041201429084020040440c00808818010c105
  | 5, 2 => 0x20820841100808006408180109106000000040000000800000020010c106001082080030041698809010010c1050018020b4c104806a0429000010110080180402004304180000001c00c0201000000000040440ea0429008000000700190208003004140080881d408520000100208004244140080880000c81030021220d51100800008488300108101001902060032040e9880901000c810300190206000000100062881a1484200002082080000001e8a64101c25082010021220a0040440c0086082d04842000000000a003004168a60101001011030000000a0032040c0060082c25082000019220000410412a260100c2508201
  | 5, 3 => 0xa2202400004304180000003000c51030018a206003244000060082b2481200001902080000000c0084882801041040018a207014008000060082800411000000000600000016982090100000004849924014c40480800000010010c1060021220c0000000800848830000000100000004c82008100064082000000000019020600000008000000100000007002082080000000a8a401005304120200212200003204100084881800801040000000e0040440000400820010910600100208003204119240900000000030018020ac8210810000000380101102a8980405054108080020880000000026490240151300808000000300000003
  | 5, 4 => 0x18020a000000140080881800000000018020a003244000000001000c81030019020740214804006408200000002000000080032040c0060082c0500200001902060031440e8a60101000c810300202201511008080080880000c81030021020800300416a220100000000078499240000320412a264101000000060000000b4532080c00600828010c105000000000030440c00000008000000720880400004204040040880800000010000000c003204100082082544802000021220d501048000084883000c81030000000d093248020280100b2080204000000040000001c0064081800000040000000c00000015024010000109105
  | 5, 5 => 0x80a00400411008040062881c05002020020220600320410008208254041201000000000031440c00640818010110080a004000042440c000000300000006000000000000001c00000018000000684992400004244140080881800000060010820800000006a02090000109105a4980404000000008220101000000020021820c0031440e8a6410180101100a819240000420406a02090000104103000000080000000c0000000801091060019220c003204100000001800c510300000007513008080084883000c010540900400004244190a421008010c1060000000000320410000000353440200000822010932480000860830010c105
  | 5, 6 => 0xa620240000430418008608280000007000000020000000000000028010c10600202200000000019240900000c1103001902080000001400640818000000100190206000000000000003000c810400000001481048000064081800000000000000f452008000084883544c020200000008411008000064881000c81040000000b4c404810000000380104104a8980403494308180000000000c8104a890040149100800006288180101103002082080000000a028010054085200a42024090030080400820820010c10600000004000000080000001800c0101a8908402000000180080880000000050000000000000010000000180000002
  | 5, 7 => 0x20880404000000100086083000801040021820b51300808000000353041201001922000030440c008208221080204002122075010480aa02090050504200000000074c4048040000002000c010200000008000000040000001000c8103a690040000300404000000180104104a60824020030041400000038000000400210202000000069820901000c51030018020a0032040c0000003800000020000000c0000001800000000000000100000007093008160280101000000060018020b4c1048080000002000c91000019220c0031440ea0429008000000300190208000000180084883320802040000000d50324802a260100d14c8203
  | 5, 8 => 0x21220a004104100000003d40852020000000305410804006408251480200000000020000000c0000001800c91006410040909324801804010080000003001902094c1048040000003515082010000000000324400006088180000002a498040400104400000000000000002000000020032040ea264100d44c0201a2990407094208080064081800000030000000c00404402a0011000010910600208208002004128a641019044020000190208004244159040102001011000000000f501048000062881800c510300202206000000180064082000000050000000a000000080064082000000070010020909324800000000353081201
  | 5, 9 => 0x80a004000030041400848830000000400000006000000000086083000000030000000a0000000e98209008004010100000006000000080064082104402020021820a000000169260101000000060000000a0000001e9880900800000000010820200320406a06490054484201a6202400000000040084082544842000000000c000000180084883000000000000000c004204119040102000c91060019020600430414000000300101100809824060042441400600815404120200190206852108029880900c04c9200001902080032041000640808000000600000009481048020264900000000000000000301400801904010200000003
  | 5, 10 => 0x80992400003004140064082001011000010020800000008000000180109106a89084014c104806902090000109106000000080000001000000018010c1060000000e0031440c008488300000003a8082400000000140084082000c81030021220600410412824210054440202a89804020000000c0000003504c82038618040b454008080000002000c91000018a2074d2108019240900000000040000000c004044000000001a14842020018020a000000000000000800c8104
  | 6, 0 => 0x6000000180000000800121000020220000000000008408000000004001902080000001c00200810000000400208202000000100000002800000000000000a00414408000000300000006002022000000000c006288180000004001922000000001000030810000000580a00404000000180000002000000070000000600000000008208000000006001002000021440000000020000000400190208003004040003081000000070000000e00000015924090000000003000000094530080800000030000210100208200000000040080880000c8103409004020000000c000000300000005000000060000000c0000002d24c0202
  | 6, 1 => 0xa0000001800000028000000200210208000000100000000800000060021220a000000100082082000000030000c20000000010008288100000000a898040200000014000108000109106000000060000000c0080880000000030000000c003244000064082000000070000000e00018408000000200000003000000080000001c0084880000841000000000000000008004088153041202000042000000001e0060100800000030001c2000000001c000000080000004000000060002840a0280100800c0105a8908402812008000000000800c9100a8908402000000100000002800000000000000600000018000000300012101
  | 6, 2 => 0x400000018000000300000006002104000020880000000070000000000000010000708000000006002122060000000c00000030000610200000000004244180000003800000042088040400000014004288100002100001922000000000c0000001425082000001c2000000000aa042901000000040000000a00000006824210100109105a610a4020000000c000000350484200a8082404004304180086082800c5103001902080031440c0000003000000050000000c00000018000000280000006000822000000001400000018000000000190208000184000000000000000060000000800000004000000200109101
  | 6, 3 => 0x241100808000000100000003000000080000001000000038000000600082200004144040082081000000000000000c0000001000000020000000500190206000000100084881801011000000000e0000000c00000008000000500212200000000140000003000061000000000800000010000000154440200a810a4000032040c0080880000000040000000e000000080020081000c9100429084020032040c00000030004110000082202000000080000002800000050021220a0000001c000508100000001000000060000001c0000000800c910000000004000084000086082800000060020220600000010002088000012102
  | 6, 4 => 0x9513208080000003800000040000000a00404400000000380041100000000060000000c0080880000000060000000c000000140064880001001000000000e0000000c00808800000000400000000000384000000002800000030000000551100802a0429000000000340900400000484080000001000c910000000006000000180000003800000060000000a00048408008288100000004a89804020000001000000008000000600000006000084040007080801091000000000e00300404004288000006102002002000031440c00000010001210000192200000000040005080000000010000000a0032040c006008080000004
  | 6, 5 => 0x6004304140042880801041010000000e0000001000090808000000542908402004304180060081000000030000000c0020440000648800000000542908402000000180001080000000050000000e000000100000000800851000000000c000000180009080000000050019220000000008000000200000003a408240200000000006408180000007000000094810480400000018000000500000006003244000064081800c910000004204000000180064081800000070019020600048400000000180000004000000088120080400030800000000000188204000000100001080000000010000000200000018000000280012102
  | 6, 6 => 0x19220000300408000000300041100002082000000000c0000001d4041201000000020040040000420800000000600000000000000180000002801091000000420400000000000000341504201000042000000001000000000000000282a084020042040000000030010c102000242040000000c00808800010410200190208000000180084883001091050000c202003004060280100544c8202208804040000000c00000025308120100004200000000180005080800000020000000a0032040c0000003000000040000000c0000000000000030010110300192200000000040080881d40412020000000c00000000000000200080104
  | 6, 7 => 0x20000000800648800000a10000000008003004140000002000401000000000c00300404004208000000004000000080000000c000000180000005000000020000000c008488000000007000000060000000000000000000000460100402004004080042880800000060000000000000018008488280000004000000060000000400000038000000680a0040200430414002008100000004000000008120080800000030010c10600000008004304148220100800c810400000006000000100042080800000050000000c000000000064880000000064090040000000018006208080006101000000000000000c006408200101100
  | 6, 8 => 0xa00310408000000380000000a6202402000000040000001801001000000000400000012988090080000003000000020000000c0080881801081010000000e0000000c0000000800841010000c2000000000c0000001800c81030000000600008408006288180000003002102000000000000000028001210200180202004044068242100000000030000000600018400000000200000004000000080031440c000000200000004002102020000000c0000002000000030000000c0000001400000028000000300000008002144000064081800000040000000a411008069286101000c81030018a20600404402a24210100085100
  | 6, 9 => 0xe00000000006288180002100000000080000001800000020000000600000008000000140062881800000030001420000000000006008100109100000000060031440c00000038004010200024200000084000000002800000040020220000000010000000180000001000000080000001c000000300085102000000060000840800090815448420200000000000084000000002405002000000000c411008000000001800000030000000600000002a04290080041102000000020031440c00000028000a1000000000c0000001800648800000000400000005511008000020880801051010000000c00000010002088000000007
  | 6, 10 => 0xc000000180001080000000050000000b0541080800000010000000200000008004304180000003800000040000000c002144000000001800000010000000a00000010000000000000005001922010942080400200800010910684a104020000000c0000001800000030021220a0000000c000000200000007a688040000404400000000300000006000000000000000000090800000210200190208001004000000003800c810300000002004244180000003000000020021820a004044040020880000021020020a20000000000006488000000003000000020000000c0080880000000040000000c0000001c0000003d1480200
  | 6, 11 => 0xc00000014000000100000000000242040000000400848808000000700082200000484040064081800000020000000800000018000000354440201a810a40200038406a220100d408520100000008000000100000002800c91000000000600000014000508000109101000000060000001400200810000000200218202000000180000002000000030000000400048404008488300109105000000040000000800640818000000500000004003244000000001000000050000000a000000180084880000000030000000c0000001a08649000000000400000008000184069820900801001000000c2014c104804000000200000001
  | 6, 12 => 0x18a2060000000c008488280000001a62024040010440800050800000000400000008004044000000001000000020000000a00000004000000180000005429084040000000c00000028008110100000006001004080062881800000030010a2000032440000000000000000400212200411008000000003000000020000c204000000180064081800000070000000800320410000308100000007000000000001840800600828000000400000006000000180080080800811010020820800000016a020900000000050000000a0031440c0000003000c510300100208000000140082082000000030000000a00204400000000380000005
  | 6, 13 => 0x202204001044080000000000021020001c2040000001800000038000000400004200003204080040080001011000000000d481048080000003000c01020000000f4c10480400030800000000400014200000000000000003000c0102001002040000000000000020000000300014202000000120a82101000000020000000c0000000ea264100800000070010a200000384000003080000000060020220000000000000000300000005000000060001840800000028000a10000014204000284000000000800000040000000e000000100000001a048020000190209501048040040080000000070020820200038404000108100000000
  | 6, 14 => 0xc0000001c00000028000000500202200000000140086083000021020001c204000000100000001c1504202000000000000001aa02090000000007001802020000001c00420820000a101002122040000001c00000038000000600000006000000140082081000000070000000c000000100000002000401020000000e000000100000003800c41010000000c0000000d0a4210000000001002122060000000000000008010410400024200000184000000001000000020000000c00000018000000300108101002022000000001c00000020000000342908404004244000000002000000060000000a0000000c000000300006101
  | 6, 15 => 0xa8880405502148080001080800000000000000c0002840400620808000000300192200000000180000003800000030018a20600000010008088180000003000000020000000c0000002800000020000000b0541080400000030000000500000006000284050a42100800000060000000a0030040400000018000000300212200000000000001080800000030000c204004304180000001d304120200000006000000100000002000000040000000a00000012a24210000000006208804040001840400640818000a1000021220041100800008488300000000000000060020041290209008000000300000006000000080000000c0500200
  | 6, 16 => 0x190206000000100086082801091010020a204000000180000002800000040000000d4c40480800030810000a1010000000c0040040400428800000000342908400000284080000000000000050000000c00104400006408200081100000000060000000800000030000000700000002000000180000002800c81030021220000000014000000280000005001902080043041800000018000000300000009412108040000003d2041200a09084020000001c0000003000c9100000000040000000c0062881800000070000000e000000180000003800411000008220101400802a264100800c8104000000080000000c006208080108104
  | 6, 17 => 0x19220000424400000308000000003000000060032440000600810000000100200200004044080000002000c410200192200002044000000002800000070000000e000000140000001800000040001c2040000001400000038000000000190209513008040000002d31012010000000a00200404008088000000003002022000000001800000010000000500000003511008080060082800000020000000c0000001800848830000000384a10404002004100080080000000060000000a000484080001080000c810300000006003244000000002000000040000c204000000100000002800000010018220600414400000000380012100
  | 6, 18 => 0x218202000484040000002000000050000000c00214400008088100000005000000040004840000000028000000700190207512108040000001c250820200000006004304140000003000000040000000c000484000009081000121000000000a00000000000000380000004002022075021480800000020000000500082204000000100082880001091000000000c0000001c0000002000000000000000c000484000000000000000040000000c000284000080880000851020000000800000008008008100000004000000060000000c0000001800c81040000000a00320410000000200006102a890840000000010000000000000003
  | 6, 19 => 0x84000000000800000070000c20400000008000000254440202a810a405481048000000001800401020000c2000000000c0000003000000030000000c0000000c0040080001091060000000a00000014000000200000006001922000031440c0000002000000060000000600000010000000200000003000000040000000c00000030000000300000006002144040000001000000050000420000048404000000380000001000000080000001e982090100000005000000080000001000848830010c1020010a20000000012a242100000000070000c202000000180042880001001000000000000320410008408080000004
  | 6, 20 => 0x80000001c00200808000000082a08400000000180000000000411000018020a001044000000003540412000018a20600000000000000280105100a608240200000010008488300104104000000020000001c000000280000003a6202405481048040003080000c0105a88804020041041000000020000e101001022000000000c0000000000c41020000000e00000004000000180000004000000060000000400000020000000400192201502148010a42100424c920000000008000000180000001800801000000000400300404000000180000006000042020000000a982090080000006000000080000001c000000100000004
  | 6, 21 => 0x8000000180000002801011000018020a004004080020880000000020000420000414404008488000000006a8980405501048000000002800000070000c20200324400000000180000003000000060042441400628818008010000000000000000100000000544c02010000000c0041440000828800000000200000006003204100084882801051020021820a0000001800000000000000140900402000000140000001d3101201000000080000001800648800000210200218204812008040000000000c910000024204004244008220100000000020000000c00000010008088080101101001902080000001c000000200000005
  | 6, 22 => 0x800000008008088021484202000000020000000d0a421000010810100192200000000180000001000c8104a010a402000000100000000000000050000000c0000000c0064082000c81030000000000100400000000300084104000000080000000e9020901000000050020a2000004840800000028000000500000000000000000000002520412000000000a004304180000003800c010200000006000284040000001800000030000c2000000001000000028010c10200000002003244000084883000000030000000a0042041000000030000000420880400003204100003080800000000000000800000008000000280002102
  | 6, 23 => 0x100200000000180060080800000050010a20000000004000000280000004a8908400000000180000002800000040000000a000000180000003d31012010000000c002044000000003800000050000000685210804000000180000003000000060000001a0a8210000000003000000034910080000000030000000300000006004304180000003000000050000c200000000128a80101000000040000000c0000001000000038010c10500190206000000100000001c050020100000000000000118020900c050020100000006000484080000003001091000000000c000000140080880000000040000000c00424414000000200100102
  | 6, 24 => 0x60000000000000038000000500024204002104040000001c1504200000000080010440a1284100000000070000000a0042441800000000000000300014202004104000060081000851020000000800018400000908100000003000000080000000c0064082000021000000000a0000001000000025048420200000000004304160a821008000000600000008000000180000001001091030000000e004104100000003000000060019020800028400000108100000005001002080000001000000030000610000000006004104040000002000000030021820a0000000c0000002214842000000000d44424808000000200000000
  | 6, 25 => 0xa810a4014121080400000018010c105000000060000000c00000018000000400000006000000100001081000411010001c2040000001c0000003544c02020000000c000084080060082800000060000000a0000001800800810008110200000009094208040000001800c81040000000800404400008488280000001000000060032440000000038000000100000006000000180000003000000060000000c00000018000708000000006000000060000000c000000000041100000000000000001c00000020000000600000008000000180000000001001000000000600000010000000280000006000000040000000c00420800010c102
  | 6, 26 => 0xe0032041000000038000a10100080204004044000000003d40852010000000e0042441800000008000e102000000080000000c006208100000000000000060000001000000021044020000000000004004000000000800000050000000c00028406a260100800000030000000c0040440000648800000000300000008000000140005080000000060000000c00424418006488000000006000000080000000c00000028004110100000008000000180000001d304120100000002002144000000002800c81010000000e0000000c00000000000000400180202000000100080880000c8104001922000000001ea22010000000001
  | 6, 27 => 0x20220600000000000000180000004000242020020440000000030000000100080200004244180042880800000030020a20400000004008208221484202002002040042441400628818000610200000006004304180000003000000050020a201094208020280101000c81010000000a00000018000000180084104001802020000001000000020010810200004200000000180042082504842000020220400000014000000280000006a89804040000000c00000010000000100000002002044000000002000000030000000a000000180062881800000000000000600200400006488000000007000000080000000c000000300006100
  | 6, 28 => 0x188204000000100000001800000000000420000320410004008254440200a810a400004104100000002000000050000c2000000000c00000010000a10200000002004204000000000000000000000000e0042441400200800010c105000142000021040690209000000000600000002004304180009080000c91000000000800300414000000280000003000000020000000e1284100800c810300000000000000140000003800000030001c201494108000086083000000050000000c0000000e9820901000000060000000a00018408000000000000007001922000032040c0020880000000030000000a00000010000000080108100
  | 6, 29 => 0x2004044100064081d4440201002122015021480400000028000000240900404000000140082880800000030000000e0000000c0009080544c8201208804020000000400000018000000600212200411008040003080800841040000000a000000100064880000000040000000c00000014008288000000006a8082402004244140000003000c010200080203501048040000002000000040000000a0032040c0003080000061020000c200003244000000003800000020000000600214400000108100000000000000060040440c00000038000000100082200852108000084882c25082000000000000000018000000280105100
  | 6, 30 => 0x6003004040000003000000030001c2040000001000000030008010400000004004004040000003800000030018a206000000140040880544c02010000c202000000100000001801001010021220400424414000000200000006001922000000000c006008080000003000000060000001c000000100000005002082040000000c0000002000c01010000000200430414000000200000000a020a4020040440ea042900000c81040010a2000000000c006008100000003000000060000001000000018000000300000008002144000000000800000060019220105410800000000100012101001802020000001c000000380002100
  | 6, 31 => 0x42020000001682421000000610100180203054108000000000000000030000000400000004000000180000005
  | 7, 0 => 0x200202000084000000002800000060000000a0002840400000028000000100080202004244000000001800401010000000c0000000c000000200006100000000000000000c000000200000005002002040000000c008608080012101000000000000000c00000020000a1000010a204001044080000001000411000000000a000000000000002000000040000000000000010000000200000005002182040000001c000908100000005000000060000001000000030000e100000000060000000000010808000e10100210200002044080084880800000000000000e0000001c0000002000000030000000c00000008000508000108101
  | 7, 1 => 0xa0000001000000030000a102000000000000000400000000000000500014200000000100000002000000010000000a00000004004208000002100002022000000000c0042880000000020000000c0000000000090800000000600014200000000040084880000000050000000a00000010000000380000004000000060000001c00000020000e1010020a20200000014000000080105101000000060042440400000010000610100000006000184040000002000000010000000e000000080000003800851000000000600000014000000180012100000000080000000c000000000000005000000020000001800010810000e102
  | 7, 2 => 0xa0000001000000020000000400190204000000180000002800061010000000600000000000000000000003000000060010040800000030000000600000008004044000005081000000030000000c0002840000000030000000400188202000000080003080000811010000000c0000001c000000180006101000000000000000c000508000000001002082020000000c0000003800000040020820200310408000000180000000002102000000001c00000010000000400014202000000140000002800c910000000000000000000003081000000050000000800008400000308000000000002022020000000800408810000a101
  | 7, 3 => 0x40000000c00000020000000500000008000000140080080800c01010000000600000008000000180000000000000080000000800000000000210000082200000000140000003800000010010a2020000000c0084880000000020000000000320408000000000040102001002040000001000000020000000000218202000484040080080000000030000000a0000001c000000200000006000000060000000400000028000a10000000008004144080000002000411000000000800018408000000080000000000000060000000000000038000a1010010220000000000000908000000002000000020000001c000000280000005
  | 7, 4 => 0x600048404004288080000000000242020000000c0003080000000050010020000000014008608080012101001022000000001800800800004010200000008000000100005080000000050000000a0000000c00000028010510200000000000000100000001000000050000000c00018408000000280000006000000080000000c000000000000000000242000041040800000018000000400190202000000000000000800000050000000200200404000000280000004000042000000000400000020000000200000008000000140000000001091000000000c000000000000003000000030000000a0000000c000000200000004
  | 7, 5 => 0x802000000000800000000000000200000006003004080000000000000050000000000000010000000200006101000000080000001800000028000000000000008000000100000000000000030018020200000010000000200101100000000000031040800050800010410200000000004144040000001800841010000c20200008404004208080040101000042020000000c0000000800000030000c2000000001800000018000000200000006000000100060080801051020000000400000010004088080100101000000080000000000030810000000600000006001004040005080000000060000000000048400000000280085101
  | 7, 6 => 0x80010440400000028000000000000006000000040000001000851020002420400000014006408080000001000000060000001000000038000000700100202000000180000001800000060000000600000014000000280000003000000080000001400000000000000500000006004104040000002800000000000000400000010000000300080100000000060000001000000018000000400000000000000140000003000000070000c20000000010000000300000000000000080000000400000030000000100000006004104080003080000000030021020200420404008088000000006001022040000000c000000200081100
  | 7, 7 => 0x800000018000000380006100000000080000001400000028000000500000002000000140000000000000000000000200000010006408100000003000000080000001400000000000000000000002000000100040081000c0102000000000000000800400800000000500000000000000000000000000121000000420200038404002008000002101000000020042440400800800000000700000008004244040001081000000040000000a000000100001081000000050000000c00000018000000280000003000000060000000c0000000000000050000000c000000040000000000061020002420000000000000000100041101
  | 7, 8 => 0xc00100408000000200000004000802000020440000428810000000200024204000000100000002000000020000000c000184040000000800000030000000a0000001400030808000e10000108204000000100000000000000000000000600000014000000000000002000000060000000c00000008000a1010000000a0002840400828808000000400000002003004040000000000000010000000c000000100003080800c0102000000080000001c000000280000005000000060000000400000008000000100190202002144080000002000000010002420400200404006008080105100000000000000000c008008000000003
  | 7, 9 => 0x6000000100001080800061010000420400038408000000000000004000000060000001000000030010910200000000004044040000003800851010000000600000010000000280101101000000040002840400000028000a1010000000c000000100000001800000060000000a0000000c0042081001081020020a2000000840800408800000610200080202000000000003080000000040000000600000004002088100000005000000080000001400090808000000500000008004104000000003000000030000000c0000000000000020000000500000006003104040000000000851000000000a00000000000000180000004
  | 7, 10 => 0x8000000100003081000000040000000a003244000000000800000000000000c000000000042080000000020000000a00008400000000080000003001002000002840800000010000000700000000000000140000002800000040000c20200000004008208000000006000000060000001c00000020000e100000000060000000800000018000000000000000000000140000002800000010000000200000000000000180085100000000060000001c0000000800000050010820200000000008408100002101000000060000000c00000008010510000000004000184000000002800000040020a2020000000c000000200000003
  | 7, 11 => 0x10000000200000007000000080000000c00000028000e1000000000600000000000000200101102000042040003840800000028000000000200202000000100084881000000060000000a0040040400000000000000400082202000000000000002000000060000000a0000000c0000000800000060000000c000000000000002800000040021820200048404000000200000004000000000000000000090808004110200000004003004040000000000c41020020820000000010000000200000002000000000000001000000018000000300000006000384080000001800000070020820200424408000000000000004
  | 7, 12 => 0x4000000080000003000000060000001400050810000000400192200001044000000001800000050018020200000004004208000002100000042020000001000620810000e10100000006000384000020080001051000000000a000000000000002000851010000000800000010000308000012101000000080000000c00828808000000300000000000000040000000800000030018020400018408000000280000003000000000000001c0000001800021010001c202000000040000002800000040000000200000010002088080000001000000000021440000200800000a1020002420000000008000000000000002
  | 7, 13 => 0x4200000284080000002001081010000000a000184040000002801041000000000600310404000000300000003000000060043040800090810000a1010000000a0000000c0042881000000030000000a000000000000002000000050010a2000000000c00090800000610100000006000000140000001801081000000000c0031040800000020000000500000004000000000001080000000030000000600000010004088080000003000000080000001800408808000000100014204000000180000002800000040000000e0041440000000018000610200004202000000140000000000000010000c20000000018000000000000005
  | 7, 14 => 0x802000000001000000028000000500000008000000000064880001081000000000600000000000000180000003001082000000001000000028000000300000008000284040000002000000050000000a0010440000000008008410100000006000000000001080800000000000000c000184000000002800000040000000c00000014000000000101101000000080000001c00820800000000400208200000284000000000000851000000000a0032440000000020001210000188202002104080005080800021020000000e0021040000800810000210000000006004044080000002000851010000000000000018000000100012101
  | 7, 15 => 0x190202000000140000002000000040000000400000000004008080002100001002020000000c0084880000000050008220200430408000908100000005
  | 8, 0 => 0x200000004000000000000000000000000000000400000010000000000000002000000000000000000000010000000200000008000000100000002
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 18
  | 4 => 93
  | 5 => 289
  | 6 => 659
  | 7 => 371
  | 8 => 29
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 2
  | 4 => 85
  | 5 => 688
  | 6 => 1996
  | 7 => 976
  | 8 => 16
  | _ => 0
def facts : List SliceFact := [(Restriction9.dom, Restriction9.roots, Restriction9.goal, 7), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 7), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 7), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 6), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 6), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 307, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_0 : ∀ i, 0 ≤ i → i < 12 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_12 : ∀ i, 12 ≤ i → i < 24 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 36 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 48 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 60 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 72 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_72 : ∀ i, 72 ≤ i → i < 84 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_84 : ∀ i, 84 ≤ i → i < 96 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_96 : ∀ i, 96 ≤ i → i < 108 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_108 : ∀ i, 108 ≤ i → i < 120 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_120 : ∀ i, 120 ≤ i → i < 132 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_132 : ∀ i, 132 ≤ i → i < 144 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_144 : ∀ i, 144 ≤ i → i < 156 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_156 : ∀ i, 156 ≤ i → i < 168 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_168 : ∀ i, 168 ≤ i → i < 180 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_180 : ∀ i, 180 ≤ i → i < 192 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_192 : ∀ i, 192 ≤ i → i < 204 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_204 : ∀ i, 204 ≤ i → i < 216 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_216 : ∀ i, 216 ≤ i → i < 228 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_228 : ∀ i, 228 ≤ i → i < 240 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_240 : ∀ i, 240 ≤ i → i < 252 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_252 : ∀ i, 252 ≤ i → i < 264 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_264 : ∀ i, 264 ≤ i → i < 276 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_276 : ∀ i, 276 ≤ i → i < 288 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_288 : ∀ i, 288 ≤ i → i < 300 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 307 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 7 300 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 307 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)))) (range_split (range_split (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180)) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216))) (range_split (range_split tagChecked_228 (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 tagChecked_300)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 18 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → dat.check 3 i = true := (range_split z3_0 z3_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_84 : ∀ i, 84 ≤ i → i < 93 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 84 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 93 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 289 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 289 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split z5_36 (range_split z5_48 z5_60))) (range_split (range_split z5_72 (range_split z5_84 z5_96)) (range_split z5_108 (range_split z5_120 z5_132)))) (range_split (range_split (range_split z5_144 (range_split z5_156 z5_168)) (range_split z5_180 (range_split z5_192 z5_204))) (range_split (range_split z5_216 (range_split z5_228 z5_240)) (range_split (range_split z5_252 z5_264) (range_split z5_276 z5_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_648 : ∀ i, 648 ≤ i → i < 659 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 648 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 659 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split (range_split z6_108 z6_120) (range_split z6_132 z6_144)))) (range_split (range_split (range_split z6_156 (range_split z6_168 z6_180)) (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228))) (range_split (range_split z6_240 (range_split z6_252 z6_264)) (range_split (range_split z6_276 z6_288) (range_split z6_300 z6_312))))) (range_split (range_split (range_split (range_split z6_324 (range_split z6_336 z6_348)) (range_split (range_split z6_360 z6_372) (range_split z6_384 z6_396))) (range_split (range_split z6_408 (range_split z6_420 z6_432)) (range_split (range_split z6_444 z6_456) (range_split z6_468 z6_480)))) (range_split (range_split (range_split z6_492 (range_split z6_504 z6_516)) (range_split (range_split z6_528 z6_540) (range_split z6_552 z6_564))) (range_split (range_split z6_576 (range_split z6_588 z6_600)) (range_split (range_split z6_612 z6_624) (range_split z6_636 z6_648))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_252 : ∀ i, 252 ≤ i → i < 264 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 252 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_264 : ∀ i, 264 ≤ i → i < 276 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_276 : ∀ i, 276 ≤ i → i < 288 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 276 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_360 : ∀ i, 360 ≤ i → i < 371 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 11 360 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 371 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168)))) (range_split (range_split (range_split (range_split z7_180 z7_192) (range_split z7_204 z7_216)) (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264))) (range_split (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312)) (range_split (range_split z7_324 z7_336) (range_split z7_348 z7_360)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_24 : ∀ i, 24 ≤ i → i < 29 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 5 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 29 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 10 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 10 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 10 :=
  dat.lower 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction25
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0e8e0eac0e8c0eec0e8c0eac0e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 37, 101)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (317524060831910934726210537525501552832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 13]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, Top.dom.testBit r.val = true →
    Top.roots.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    Top.goal.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ Top.roots, Avail mask256 Top.roots v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates Top.roots hfan 0 Top.roots Top.roots rfl hsup0
  set out := (execN C.gates Top.roots).getD C.output 0
  have hout : out &&& Top.dom = Top.goal &&& Top.dom := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : Top.dom.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : Top.dom < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates Top.roots r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates Top.roots).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates Top.roots)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates Top.roots).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : Top.dom &&& mask256 = Top.dom := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& Top.dom = Top.goal &&& Top.dom := by
    rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63, hout]
  have hncT : ¬ IsConst Top.dom Top.goal := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst Top.dom (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail Top.dom Top.roots w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 Top.dom, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach Top.dom Top.roots 0 Top.roots from rfl) hwsD
  have hL := Top.lower q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.L_meta_115132

theorem PEqualNP.Outside.L_meta_115132 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524060831910934726210537525501552832 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524060831910934726210537525501552832 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524060831910934726210537525501552832 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524060831910934726210537525501552832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115132.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 13]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
