import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115181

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
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xea00000000000000a80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (41, 43), (41, 45), (41, 105), (42, 43), (44, 45), (46, 47), (46, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (40, 43), (40, 45), (40, 47), (40, 105), (40, 107), (40, 109), (40, 110), (41, 111), (42, 111), (44, 111), (46, 111), (104, 111),
  (106, 111), (108, 111), (40, 111)]
def dictW : Nat → Nat
  | 0 => 0xaa00000000000000aa0000000000aa00000000000000000000000000a000000000000000a000000000008800000000000000880000000000550000000000000055000000000033000000000000003300000000000f000000000000000f00000000000000000000000000ff0000000000
  | 1 => 0xee00000000000000000000000000ec00000000000000ec0000000000e000000000000000e00000000000cc00000000000000cc0000000000cc00000000000000880000000000cc00000000000000000000000000c800000000000000c80000000000c000000000000000c00000000000
  | 2 => 0xfa00000000000000f00000000000fa00000000000000000000000000f800000000000000f80000000000f000000000000000f00000000000f000000000000000a00000000000f000000000000000000000000000ee00000000000000ee0000000000ee00000000000000cc0000000000
  | 3 => 0xff00000000000000f00000000000ff00000000000000cc0000000000ff00000000000000aa0000000000ff00000000000000a00000000000ff00000000000000880000000000ff00000000000000000000000000fc00000000000000fc0000000000fa00000000000000fa0000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xfeffff1abff25ecff9c7c7ff07f
  | 1 => 0x10000e00000000000000000000
  | 2 => 0x20006004000c002000300400060
  | 3 => 0x20006005400da02000301500368
  | 4 => 0x40018008003000ac01b79500368
  | 5 => 0x4c018e080030013006382600c70
  | 6 => 0x7001f00e003e01b807bc2680c77
  | 7 => 0x7c01fe0f403fa1c407c3b800f80
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8148000a925800c8c6800703b
  | 1 => 0xff7eb7ffee1613fd32197f95129
  | 2 => 0xffab6d3ff42d03feadb4ffc4a60
  | 3 => 0xfff1f89ffdfdefff37397fd5b69
  | 4 => 0xffcdce5ff83903fffffffffdfed
  | 5 => 0xfffdfedffe3f13ffbfbdffe6e72
  | 6 => 0xfffbfdbffe3f13ffbfbdfffffff
  | 7 => 0xfffdfedfff7fb7fffffffffeff6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xa3d874d52074d51c74d35874fc9874d5d874d61854ed1864dd1874d4d874d65074b51874d51674d52244f51474d55874d51874e51874d51274
  | 4, 0 => 0x1ed51875d51872aea8c39941a61c29dd51875d628c3aea8c38975461c6baa31075d518a3aea8c3917faa30ea0a30e04d51870a835460d354930ea0d51874d522c3a835438935461c0bacd1875
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xef258ee5e60aef59e21e1e21d2840a62cba3254ab9366796acfc34a8a3304a288c3a6e9e779002fb6727d7ab64ab7cd65c9fdc0554553e5051199053428ede7f2e08116123eade7921856109
  | 4, 0 => 0xf8bf0425f88ac725f285dff1e1f792a4da0481bbd78ea8b5d5b5dbc2cb09be4dc3039595bf55851fac4757189e105cff90df4ab651be784145bb7a19416581382e0811611e53626e12c6b62106e30ca504e25eb5
  | 5, 0 => 0x2e081161
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 24
  | 4 => 29
  | 5 => 24
  | _ => 0
def NN : Nat → Nat
  | 3 => 19
  | 4 => 21
  | 5 => 1
  | _ => 0
def CN : Nat → Nat
  | _ => 0
def facts : List SliceFact := []
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 32, 5, 112, widthAt, 1, 32, 0,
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
private theorem tagChecked_24 : ∀ i, 24 ≤ i → i < 32 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 8 24 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 32 → dat.tagsOK i = true := (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 7 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 19 → dat.check 3 i = true := (range_split z3_0 z3_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 21 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 9 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → dat.check 4 i = true := (range_split z4_0 z4_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → dat.check 5 i = true := z5_0
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_3 : ∀ i, 3 ≤ i → i < 6 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 3 3 = true)
private theorem rootChecked : ∀ i, 3 ≤ i → i < 6 → dat.root i = true := rootChecked_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 6 :=
  dat.lower 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction0
namespace Restriction1
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000aa000000a8000000a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958386924543016960, 78, 110)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xee00ea0000000000ec00a80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 42, 58)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0x44004400440044000000000000000000
def goal : Nat := 0x44004000400000000000000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (78, 94), (78, 110), (90, 94), (90, 122), (106, 110), (106, 122), (74, 94), (74, 110), (74, 122), (78, 126), (90, 126), (106, 126),
  (74, 126)]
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
def dom : Nat := 0x44004400440044004400440044004400
def goal : Nat := 0x44004000400000004400000040000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90388882938272629459820008321310523392, 46, 110)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction4
namespace Restriction5
def dom : Nat := 0x55005500550055005500550055005500
def goal : Nat := 0x44004000400000004400000040000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(90388882938272629464719999483821179904, 28, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00
def goal : Nat := 0xcc00c800c8008800cc008800c8008800
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(180777765876545258929439998967642359808, 10, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff000000
def goal : Nat := 0xe8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (25, 27), (25, 29), (26, 27), (26, 30), (28, 29), (28, 30), (24, 27), (24, 29), (24, 30), (25, 31), (26, 31), (28, 31),
  (24, 31)]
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 25, 89)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xee000000ea000000ec000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 26, 58)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00aa0000000000e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78918677504442992529097359360, 14, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xec000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xec00a800e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 14, 30)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0x55005500550055000000000000000000
def goal : Nat := 0x44004000400000000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(90388882938272629459820008321310523392, 92, 94)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xee00ea00ea00aa000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(225972207345681573649550020803276308480, 72, 73)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0x44444444000000004444444400000000
def goal : Nat := 0x44404040000000004440000000000000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (38, 54), (38, 102), (42, 58), (46, 62), (46, 110), (50, 54), (50, 58), (98, 102), (106, 110), (106, 122), (114, 118), (114, 122),
  (34, 54), (34, 58), (34, 62), (34, 102), (34, 110), (34, 118), (34, 122), (38, 126), (42, 126), (46, 126), (50, 126), (98, 126),
  (106, 126), (114, 126), (34, 126)]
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
end Restriction15
namespace Restriction16
def dom : Nat := 0xcccc000000000000cccc00000000
def goal : Nat := 0xc8c0000000000000888000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction15.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xcccc0000cccc0000cccc0000cccc
def goal : Nat := 0xc8c0000088800000888000008880
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(4153774104297850691579498773610496, 70, 102)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xf000f000f000f000f000f000f000f00
def goal : Nat := 0xe000a000a000a000c00080008000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xff00ff00ff00ff00, 56), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction17.lower
end Restriction18
namespace Restriction19
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xee00ea00ea00aa00ec00a800e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 13), (9, 73), (10, 11), (12, 13), (14, 15), (14, 30), (25, 27), (25, 29), (25, 89), (26, 27), (26, 30),
  (26, 58), (28, 29), (28, 30), (41, 43), (41, 45), (41, 105), (42, 43), (42, 58), (44, 45), (46, 47), (46, 62), (46, 110),
  (56, 58), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (72, 73), (74, 75), (76, 77), (78, 79), (78, 94), (78, 110),
  (88, 89), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (104, 105), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110),
  (120, 121), (120, 122), (124, 125), (124, 126), (8, 11), (8, 13), (8, 15), (8, 27), (8, 29), (8, 30), (8, 43), (8, 45),
  (8, 47), (8, 58), (8, 59), (8, 61), (8, 62), (8, 73), (8, 75), (8, 77), (8, 79), (8, 89), (8, 91), (8, 93),
  (8, 94), (8, 105), (8, 107), (8, 109), (8, 110), (8, 121), (8, 122), (8, 125), (8, 126), (9, 127), (10, 127), (12, 127),
  (14, 127), (25, 127), (26, 127), (28, 127), (41, 127), (42, 127), (44, 127), (46, 127), (56, 127), (57, 127), (60, 127), (72, 127),
  (74, 127), (76, 127), (78, 127), (88, 127), (90, 127), (92, 127), (104, 127), (106, 127), (108, 127), (120, 127), (124, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x3000300030003000f000f000f000f000000ff000000ff000000ff000000ff000000cc000000cc000000cc000000cc000000550000005500000055000000550000000000ff00ff0000000000ff00ff0000000000550055005500550055005500000000000f000f000f000f000f000f000000000000000000ff00ff00ff00ff00
  | 1 => 0x700070007000700070007000700070005000500550055000500050055005500050005000f000f00050005000f000f000500050005000500550055005500550005000500050005000f000f000f000f000500050005000500050005000500050004000400040004000400040004000400030003000f000f00030003000f000f00
  | 2 => 0xf000f000f000f000a000a000a000a000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f000c000f000c000f000c000f000c000f000a000f000a000f000a000f000a000e000e000e000e000e000e000e000e000c000c000c000c000c000c000c000c000a000a000a000a000a000a000a000a00
  | 3 => 0x150015001500150015001500150015001100550011005500110055001100550011001100550055001100110055005500110011001100110055005500550055000f005f000f005f000f005f000f005f000f000f000f000f000f000f000f000f000f000f000f000f000f0000000f0000000f000f000f000f000c000c000c000c00
  | 4 => 0x33003f0033003f0033003f0033003f0033003300ff00ff0033003300ff00ff00330033007700770033003300770077003300330033003300770077007700770033003300330033003f003f003f003f0033003300330033003300ff003300ff00330033003300330033003300330033001f001f001f001f001f001f001f001f00
  | 5 => 0x4400440044004400440044004400440044004400000000004400440000000000440000004400000044000000440000003f003f003f003f003f003f003f003f003c003c003c003c003c003c003c003c00370037003700370037003700370037003300770033007700330077003300770033007700330077000000000000000000
  | 6 => 0x5500550055005500000000000000000055005500000000005500550000000000550050005500500055005000550050005500440055004400550044005500440055001100550011005500110055001100550000005500000055000000550000005400540054005400540054005400540050005000500050005000500050005000
  | 7 => 0x8c008c008c008c008c008c008c008c0088008800cc00cc0088008800cc00cc00880088008800880088008800880088007700770033003300770077003300330055005500550055005500550055005500550055005500550055000000550000005500550055005500500050005000500055005500550055004400440044004400
  | 8 => 0xaa00ee00aa00ee00aa00ee00aa00ee00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa000000000000000000aa00aa0000000000aa00aa0000000000a500a500a500a500a500a500a500a500a000a000a000a000a000a000a000a0008f008f008f008f008f008f008f008f00
  | 9 => 0xc0008000c0008000c0008000c0008000bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb003300330033003300bb00bb0033003300bb00bb0033003300b300b300b300b300b300b300b300b300af00af00af00af00af00af00af00af00af00af00af00af000f000f000f000f00ae00ae00ae00ae00ae00ae00ae00ae00
  | 10 => 0xcc000000cc000000cc000000cc000000c800c800c800c800c800c800c800c800c800c800c800c800c000c000c000c000c800c800c800c8008800880088008800c800c800c000c000c800c800c000c000c800c80088008800c800c80088008800c000c000c000c000c000c000c000c000c000c00080008000c000c00080008000
  | 11 => 0xcc008800cc008800cc008800cc008800cc008800cc008800cc000000cc000000cc008800cc0088000000000000000000cc008800cc000000cc008800cc000000cc008800c8008800cc008800c8008800cc00880088008800cc00880088008800cc00880000000000cc00880000000000cc008000cc008000cc008000cc008000
  | 12 => 0xcc00cc0000000000cc00cc0000000000cc00cc0000000000cc00880000000000cc00cc0000000000cc00000000000000cc00c800cc00c800cc00c800cc00c800cc00c80088008800cc00c80088008800cc00c000cc00c000cc00c000cc00c000cc00c00088008000cc00c00088008000cc00c00000000000cc00c00000000000
  | 13 => 0xcc00cc00cc00cc000000000000000000cc00cc00cc008800cc00cc00cc008800cc00cc00c000c000c000c000c000c000cc00cc0088008800cc00cc0088008800cc00cc0088008800cc00880088008800cc00cc0088008800cc00000088000000cc00cc00880088008800880088008800cc00cc00880088000000000000000000
  | 14 => 0xcf00cf00cf00cf000000000000000000cf00cf000f000f00cf00cf000f000f00cf00cf0000000000cf00cf0000000000cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc008800cc008800cc00cc00cc00cc00cc000000cc000000cc00cc00cc00cc00c000c000c000c000cc00cc00cc00cc008800880088008800
  | 15 => 0xea00ea00ea00ea000000000000000000ea00ea00c000c000ea00ea00c000c000ea00aa00ea00aa00ea00aa00ea00aa00e000e000e000e000e000e000e000e000e000e000e000a000e000e000e000a000e000e000a000a000e000e000a000a000e000a000e000a000e000a000e000a000cf00cf00cf00cf00cf00cf00cf00cf00
  | 16 => 0xec00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00ec00a000a000a000a000ec00ec00e800a800ec00ec00e800a800ec00ec00a000a000ec00ec00a000a000ec00a000ec00a000ec00a000ec00a000ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00ea00e800a800e800a800ea00ea00ea00ea00c000c000c000c000
  | 17 => 0xee00aa00ee00aa00ee00aa00ee00aa00ee00aa00ee00aa00cc008800cc008800ee00aa00ee00aa00cc000000cc000000ee00aa00ee00aa000000000000000000ee00aa00cc000000ee00aa00cc000000ee00aa00aa00aa00ee00aa00aa00aa00ee00aa0000000000ee00aa0000000000ee000000aa000000ee000000aa000000
  | 18 => 0xee00ee00aa00aa00ee000000aa000000ee00ee00aa00aa00cc00cc0000000000ee00ee00aa00aa00cc00880088008800ee00ee00aa00aa000000000000000000ee00ee0000000000ee00ee0000000000ee00ea00ee00ea00ee00ea00ee00ea00ee00e000ee00e000ee00e000ee00e000ee00e000aa00a000ee00e000aa00a000
  | 19 => 0xee00ee00ee00ee000000000000000000ee00ee00ee00aa00ee00ee00ee00aa00ee00ee00ee00aa00cc008800cc008800ee00ee00ee00aa000000000000000000ee00ee00ea00aa00ee00ee00ea00aa00ee00ee00cc00cc00aa00aa0000000000ee00ee00aa00aa00ee00ee00aa00aa00ee00ee00aa00aa00ee00aa00aa00aa00
  | 20 => 0xee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00aa00ee00aa00ee00ee00ee00ee00ee000000ee000000ee00ee00ee00ee00ea00ea00ea00ea00ee00ee00ee00ee00e000e000e000e000ee00ee00ee00ee00cc00cc00cc00cc00ee00ee00ee00ee00cc008800cc008800ee00ee00ee00ee00aa00aa00aa00aa00
  | 21 => 0xf000f000f000f000a000a000a000a000f000f000f000f0000000000000000000f000f00000000000f000f00000000000f000e000f000a000f000e000f000a000f000c000f000c000f000c000f000c000f000c000f0000000f000c000f0000000f000a000f000a000f000a000f000a000f0000000f0000000f0000000f0000000
  | 22 => 0xf300f300f300f3003300330033003300f300f300f300f3000000000000000000f300f30033003300f300f30033003300f000f000f000f000f000f000f000f000f000f000f000f000f0000000f0000000f000f000f000f000e000a000e000a000f000f000f000f000c000c000c000c000f000f000f000f000c000c00000000000
  | 23 => 0xfa00c800fa00c800fa00c800fa00c800f800f800f800f800f800f800f800f800f800f800f800f8008800880088008800f800f800f800f8000000000000000000f800f80088008800f800f80088008800f800f80000000000f800f80000000000f400f400f400f400f400f400f400f400f300f300f300f300f300f300f300f300
  | 24 => 0xfa00fa00f000f000fa00fa00f000f000fa00fa00f000f000aa00aa0000000000fa00fa00aa00aa00fa00fa00aa00aa00fa00fa00aa00aa00f000f00000000000fa00fa00aa00aa000000000000000000fa00fa0000000000fa00fa0000000000fa00fa0000000000f000f00000000000fa00ea00fa00ea00fa00ea00fa00ea00
  | 25 => 0xfa00fa00fa00fa00fa00aa00fa00aa00fa00fa00fa00fa00fa000000fa000000fa00fa00fa00fa00f000f000f000f000fa00fa00fa00fa00f0000000f0000000fa00fa00fa00fa00ea00ea00ea00ea00fa00fa00fa00fa00c800c800c800c800fa00fa00fa00fa00aa00aa00aa00aa00fa00fa00fa00fa000000000000000000
  | 26 => 0xfc00ec00f000a000fc00ec00f000a000fc00a800fc00a800fc00a800fc00a800fc00a800fc00a800fc000000fc000000fc00a800fc000000fc00a800fc000000fc00a800f000a000fc00a800f000a000fc000000f0000000fc000000f0000000fb00fb00fb00fb00fb00fb00fb00fb00fa00fa00fa00fa00fa00fa00fa00fa00
  | 27 => 0xfc00fc00f000f000cc00cc0000000000fc00fc00cc00cc00f000f00000000000fc00fc00a800a800fc00fc00a800a800fc00fc0000000000fc00fc0000000000fc00f800fc00f800fc00f800fc00f800fc00f800f800f800fc00f800f800f800fc00f800f000f000fc00f800f000f000fc00f80000000000fc00f80000000000
  | 28 => 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00f000fc00f000fc00fc00fc00fc00fc000000fc000000fc00fc00fc00fc00f800f800f800f800fc00fc00fc00fc00f000f000f000f000fc00fc00fc00fc00a800a800a800a800fc00fc00f800f800fc00fc00f800f800fc00fc00f000f000fc00fc00f000f000
  | 29 => 0xfe00fe0000000000fe00fe0000000000fe00fe0000000000fc00fc0000000000fe00fa00fe00fa00fe00fa00fe00fa00fe00fa00fe00fa000000000000000000fe00fa00aa00aa00fe00fa00aa00aa00fe00fa0000000000fe00fa0000000000fe00aa00fa00aa00fe00aa00fa00aa00fe000000fa000000fe000000fa000000
  | 30 => 0xfe00fe00fe00fe00fc00fc00fc00fc00fe00fe00fe00fe00fa00fa00fa00fa00fe00fe00fe00fe000000000000000000fe00fe00fa00fa00fe00fe00fa00fa00fe00fe00fa00fa000000000000000000fe00fe00aa00aa00fe00fe00aa00aa00fe00fe00aa00aa00fc00fc0000000000fe00fe00aa00aa000000000000000000
  | 31 => 0xff00a000ff00a000cc008000cc008000ff008800ff008800ff008800ff008800ff003300ff003300ff003300ff003300ff000f00ff000f00ff000f00ff000f00ff000a00ff000a00ff000a00ff000a00ff000000ff000000ff000000ff000000ff000000ff0000000000000000000000fe00fe00fe00fe00fe00fe00fe00fe00
  | 32 => 0xff00aa00ff00aa00ff000000ff000000ff00aa00ff00aa00f000a000f000a000ff00aa00ff00aa00cc008800cc008800ff00aa00ff00aa000000000000000000ff00aa00ff000000ff00aa00ff000000ff00aa00ff000000cc008800cc000000ff00aa0000000000ff00aa0000000000ff00a000ff00a000ff00a000ff00a000
  | 33 => 0xff00cc00ff008800ff00cc00ff008800ff00cc00ff000000ff00cc00ff000000ff00cc00aa008800ff00cc00aa008800ff00cc0000000000ff00cc0000000000ff00c000ff00c000ff00c000ff00c000ff00c00000000000ff00c00000000000ff00bb00ff00bb00ff00bb00ff00bb00ff00aa00ff00aa00ff00aa00ff00aa00
  | 34 => 0xff00ee00aa00aa00ff00cc0000000000ff00ee00aa00aa000000000000000000ff00ec00a000a000ff00ec00a000a000ff00e000ff00e000ff00e000ff00e000ff00e00000000000ff00e00000000000ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00ff00cc00f000c000f000c000ff00cc00ff00cc00aa008800aa008800
  | 35 => 0xff00f000ff00f000ff00f000ff00f000ff00f000ff00f000cc00c000cc00c000ff00f000ff00f000aa00a000aa00a000ff00f000aa00a000ff00f000aa00a000ff00f00000000000ff00f00000000000ff00ee00ff00aa00ff00ee00ff00aa00ff00ee00ff00aa000000000000000000ff00ee00aa00aa00ff00ee00aa00aa00
  | 36 => 0xff00fa00aa00aa00ff00f00000000000ff00fa00aa00aa000000000000000000ff00fa0000000000ff00fa0000000000ff00fa0000000000ff00f00000000000ff00f800ff00f800ff00f800ff00f800ff00f80088008800ff00f80088008800ff00f80000000000ff00f80000000000ff00f30033003300ff00f30033003300
  | 37 => 0xff00ff00000000000f000f0000000000ff00ff00000000000000000000000000ff00fa00ff00fa00ff00fa00ff00fa00ff00fa00ff00fa00ff00f000ff00f000ff00fa00ff00fa00f000f000f000f000ff00fa00ff00fa000000000000000000ff00fa00f000f000ff00fa00f000f000ff00fa00aa00aa00ff00fa00aa00aa00
  | 38 => 0xff00ff0033003300ff00ff0033003300ff00ff0033003300ff00330033003300ff00ff00330033003300330033003300ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00000000000000ff00ff0000000000ee00aa0000000000ff00ff0000000000cc00cc0000000000ff00ff0000000000cc00880000000000
  | 39 => 0xff00ff00aa00aa00cc00880088008800ff00ff00aa00aa00aa00aa00aa00aa00ff00ff00aa00aa000000000000000000ff00ff00a000a000ff00a000a000a000ff00ff00a000a000ec00ec00a000a000ff00ff00a000a000a000a000a000a000ff00ff0088008800ff00880088008800ff00ff00880088008800880088008800
  | 40 => 0xff00ff00cc008800ff00ff00cc008800ff00ff00c000c000c000c000c000c000ff00ff00bb00bb00ff00ff00bb00bb00ff00ff00aa00aa00ff00ff00aa00aa00ff00ff00aa00aa00ff00aa00aa00aa00ff00ff00aa00aa00ff000000aa000000ff00ff00aa00aa00ee00ee00aa00aa00ff00ff00aa00aa00cc00cc0088008800
  | 41 => 0xff00ff00ff00ff000f000f000f000f00ff00ff00ff00ff000c000c000c000c00ff00ff00ff00ff000500050005000500ff00ff00ff00ff000000000000000000ff00ff00fa00fa00fa00fa00fa00fa00ff00ff00f000f000ff00ff00f000f000ff00ff00f000f000f000f000f000f000ff00ff00f000a000ff00ff00f000a000
  | 42 => 0xff00ff00ff00ff00cc000000cc000000ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff00c0008000c0008000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff008800880088008800ff00ff00ff00ff003300330033003300ff00ff00ff00ff001100110055005500
  | 43 => 0xff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00cc00cc0088008800ff00ff00ff00ff00cc00cc0000000000ff00ff00ff00ff00cc008800cc008800ff00ff00ff00ff00cc008800cc000000ff00ff00ff00ff00cc00880088008800ff00ff00ff00ff00cc00880000000000ff00ff00ff00ff00cc008000cc008000
  | 44 => 0xff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f000a000f000a000ff00ff00ff00ff00f0000000f0000000ff00ff00ff00ff00ee00ee00aa00aa00ff00ff00ff00ff00ee00aa00ee00aa00ff00ff00ff00ff00ec00a000ec00a000ff00ff00ff00ff00e000e000e000e000ff00ff00ff00ff00e000a000e000a000
  | 45 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00fc00a800fc00a800ff00ff00ff00ff00fa00fa00fa00fa00ff00ff00ff00ff00f800f800f800f800
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x83f80fffffffff003ffc0007fff83fdeddfffffff003fff1fc7c78819b367fffffff000f0cf0f9f8f8007ffffffffff000003fffffff
  | 1 => 0xa48b367fffffff304104f0f9f8f9c78f1ffffffff0fc0fc0ff807f0850a1400000000380e80ec00689c78e1dfffffff0fc0fc0fc0078
  | 2 => 0xad9b367fffffff33cf0cf0f9f8fad99245fffffff33cf0c10c1c0809102440000000038e0800c1c08a59b167fffffff304f0cf039f8f
  | 3 => 0xad9b367fffffff33cf0cf0f9f8faff92ddfffffff33fffc10c7c78ad99267fffffff33cf0c10c1f8fad9deddfffffff33cf0f1fc7c78
  | 4 => 0x21831620000000300f00f039f8709123660000000038e08e0f9f8f09102440000000038e0800c1c0800021220000000000000e038387
  | 5 => 0x2d9a122000000033cf0ce0383872d98000000000033cf0c00000002c03300000000033c000f0f800029932640000000338f08f0c1f88
  | 6 => 0xbdfbf7ffffffff3fcffcfff9fffad9b367fffffff33cf0cf0f9f8f2d9b060000000033cf0cf001f802d98244000000033cf0c00c1c08
  | 7 => 0xffbd6cdfffffffffff1f11c7c18fefde9dffffffffff1ff1fc6078f7fd4ddffffffffc7fff1107c78f6adeddffffffffc71171fc7c78
  | 8 => 0xf6af7efffffffffc7117f1fff9ff6affbfffffffffc7117fffe3fff6af5abffffffffc7117f13e397ffbf7effffffffffff1ff1fff9f
  | 9 => 0xfebf7afffffffffff11ff1fe39ff7ff5ffffffffffc7ffff13fffff7ff5ffffffffffc7ffff13fffff6affffffffffffc7117fffffff
  | 10 => 0x5b346cc0000000cfbe1b01c7c18ffbf7effffffffffff1ff1fff9ffefffbfffffffffff1fffffe3ff7ef80000000000fff1fc0000000
  | 11 => 0x950a540000000038ee80ec1c680800a0000000000380000ec000001000400000000000e000001c00ffbf7effffffffffff1ff1fff9f
  | 12 => 0xf7ad4c9ffffffffc7f171107c1063850c00000000f03f031007c005b74edc0000000cfbefb0fc7c785264c980000000cc30f30f06070
  | 13 => 0x7ff80000000000fffffc00000007c05e000000000ffc0031fc000073e5cd80000000fc3ff31f07c706bd5ad40000000f3bfeb1ec7c68
  | 14 => 0xfffdeddfffffffffffff1fc7c787ffd0c00000000ffffff1007c007ffcc980000000ffffff0f060707ff8a540000000fffffc0ec1c68
  | 15 => 0x9102440000000038e0800c1c0801500540000000000ee80001c68000000000000000000000000000feaffabffffffffff117fffe397
  | 16 => 0x21000000000000000e038000ad99245fffffff33cf0c10c1c08000000000000000000000000000ad9b367fffffff33cf0cf0f9f8f
  | 17 => 0x852b3600000000380e8eef83ef83fa1fffffffff003ffce03ffff00021220000000000000e038387000000000000000000000000000
  | 18 => 0xf6af5abffffffffc7117f13e397ad9b367fffffff33cf0cf0f9f8fad9b367fffffff33cf0cf0f9f8f09123660000000038e08e0f9f8f
  | 19 => 0xf6af5abffffffffc7117f13e397f6af5abffffffffc7117f13e397f6af5abffffffffc7117f13e397
  | 20 => 0x4081000000000000e00e00060000080000000000000000e00000004081000000000000e00e00060000080000000000000000e00000
  | 21 => 0x1000400000000000e000001c00004081000000000000e00e00060004081000000000000e00e00060004000000000000000e00000000
  | 22 => 0x1000400000000000e000001c00
  | 23 => 0x1000400000000000e000001c0001000400000000000e000001c0001000000000000000e00000000001000400000000000e000001c00
  | 24 => 0x80000000000000000e0000001408500000000000ee00e01c60000080000000000000000e00000000080000000000000000e00000
  | 25 => 0x800a0000000000380000ec000008000000000000038000000000008000000000000038000000000001408500000000000ee00e01c60
  | 26 => 0x80000000000000380000000000080000000000000380000000000080000000000000380000000000080000000000000380000000000
  | 27 => 0x9500000000000038ee800000000900a400000000038e000ec1c00084081000000000380e00e000600800a0000000000380000ec0000
  | 28 => 0x9500400000000038ee80001c0009500400000000038ee80001c0009508100000000038ee80e0006009500000000000038ee80000000
  | 29 => 0x2dd8000000000033cfec0000000ad9bb67fffffff33cf0cfef9f8f2c03b00000000033c000fef80000950a540000000038ee80ec1c68
  | 30 => 0x80000000000000000e00000000080000000000000000e00000000000000000000000000000000addbb77fffffff33cfecfef9fef
  | 31 => 0x4000000000000000e00000000004291000000000000e0ee3806000021220000000000000e038387004081000000000000e00e00060
  | 32 => 0x1000400000000000e000001c00004293200000000000e0ee383e7004000000000000000e00000000004081000000000000e00e00060
  | 33 => 0x950a540000000038ee80ec1c6809500000000000038ee800000000800a0000000000380000ec00000800a0000000000380000ec0000
  | 34 => 0x1021400000000000e00e039c0000021220000000000000e03838700021000000000000000e03800000020200000000000000e000380
  | 35 => 0x1021620000000000e00e039f8701000400000000000e000001c0001000400000000000e000001c0001000000000000000e000000000
  | 36 => 0x802b000000000038000eef800001429720000000000ee0ee39fe701428700000000000ee0ee01fe000028200000000000000ee00380
  | 37 => 0x8020200000000038000e0003800800a0000000000380000ec0000080000000000000380000000000080000000000000380000000000
  | 38 => 0x802b220000000038000eef838709521000000000038ee8e0380000802b220000000038000eef838708021220000000038000e038387
  | 39 => 0x9500000000000038ee800000000902b620000000038e00eef9f8709000400000000038e000001c0009000000000000038e000000000
  | 40 => 0x9508100000000038ee80e000600950a540000000038ee80ec1c6809500400000000038ee80001c0009521220000000038ee8e038387
  | 41 => 0x952b760000000038ee8eef9fef09521620000000038ee8e039f8709520600000000038ee8e001f8009529320000000038ee8ee383e7
  | 42 => 0x42448900000000c030e30e0606042048800000000c030030e0600042040800000000c03003000600042040800000000c030030006000
  | 43 => 0x52600000000000cc30f0000000052600000000000cc30f000000005004c000000000cc00030f0000042048800000000c030030e06000
  | 44 => 0x52640800000000cc30f3000600052600000000000cc30f0000000052608100000000cc30f00e0006052608000000000cc30f00e00000
  | 45 => 0xf6ef5abffffffffc71f7f13e39776e80000000000fc71f40000000f6afdabffffffffc7117ff3e3975264c980000000cc30f30f06070
  | 46 => 0x5004c000000000cc00030f000005004c000000000cc00030f000005b74edc0000000cfbefb0fc7c78f6efdbbffffffffc71f7ff3e3f7
  | 47 => 0x42468b00000000c030e3ee063e05264c980000000cc30f30f0607052600000000000cc30f0000000052600000000000cc30f00000000
  | 48 => 0x50000000000000cc000000000005006d000000000cc0003ef380005004c000000000cc00030f0000042469b20000000c030e3ee3e3e7
  | 49 => 0x5266d980000000cc30f3ef3e07052621000000000cc30f0e0380005006d220000000cc0003ef383875004c000000000cc00030f00000
  | 50 => 0x52629320000000cc30f0ee383e752608100000000cc30f00e0006052621220000000cc30f0e03838752600000000000cc30f00000000
  | 51 => 0x52661a20000000cc30f3e03e38752660a00000000cc30f3e0063805264c980000000cc30f30f0607052640800000000cc30f30006000
  | 52 => 0x42040800000000c03003000600042040800000000c030030006000f6efdbbffffffffc71f7ff3e3f75266dba0000000cc30f3ef3e3f7
  | 53 => 0x4a04a800000000c3b0030ec600043040c00000000c03e030007c0043040c00000000c03e030007c0043040c00000000c03e030007c00
  | 54 => 0x5364cd80000000cc3ef30f07c705264c980000000cc30f30f060705264c980000000cc30f30f060705004c000000000cc00030f00000
  | 55 => 0x5a60a000000000cfb0f00ec00005954c000000000cf8eeb0f000005804e000000000cf80030fc00005804e000000000cf80030fc0000
  | 56 => 0x5b74c980000000cfbefb0f060705b700000000000cfbef800000005a64e980000000cfb0f30fc60705a64e980000000cfb0f30fc6070
  | 57 => 0x5b74edc0000000cfbefb0fc7c785b74cd80000000cfbefb0f07c705b740c00000000cfbefb0007c005b74c980000000cfbefb0f06070
  | 58 => 0x5006d220000000cc0003ef383875006d000000000cc0003ef3800042061a20000000c03003e03e38742060a00000000c03003e006380
  | 59 => 0x5806f000000000cf8003eff80005804e000000000cf80030fc00005366dfa0000000cc3ef3ef3fff753600000000000cc3ef00000000
  | 60 => 0x5a600000000000cfb0f000000005806f220000000cf8003eff83875804e000000000cf80030fc000058000000000000cf80000000000
  | 61 => 0x5b74edc0000000cfbefb0fc7c785b76dba0000000cfbefbef3e3f75b700000000000cfbef800000005a66fba0000000cfb0f3effe3f7
  | 62 => 0x63871e20000000f03f03f03ff8763870e00000000f03f03f007f8063800000000000f03f0000000005b76ffe0000000cfbefbeffffff
  | 63 => 0x63800400000000f03f000001c0063870e00000000f03f03f007f80f7af5ebffffffffc7f17f13ff97ef9f3e7ffffffff3ff0ff0fff8f
  | 64 => 0x63871e00000000f03f03f03ff8063800400000000f03f000001c0060071000000000f00003f03800063870e00000000f03f03f007f80
  | 65 => 0x63870e00000000f03f03f007f8063840800000000f03f03000600063800400000000f03f000001c0063800000000000f03f000000000
  | 66 => 0x63c78f00000000f03fe3fe07fe060078000000000f00003fe00000f7af5ebffffffffc7f17f13ff9763871e20000000f03f03f03ff87
  | 67 => 0x6b87ae00000000f3bf03fec7f806b87ae00000000f3bf03fec7f806807a200000000f38003fec03806807a000000000f38003fec0000
  | 68 => 0x60078000000000f00003fe000006bd7af40000000f3bfebfec7fe86bd48900000000f3bfeb0e060606bd20200000000f3bfe8e000380
  | 69 => 0x6807a000000000f38003fec000068000000000000f3800000000006807a000000000f38003fec000063c78f00000000f03fe3fe07fe0
  | 70 => 0x7007c000000000fc0003ff000006b87be20000000f3bf03fefff876b800000000000f3bf0000000006807b220000000f38003fef8387
  | 71 => 0x73e7cf80000000fc3ff3ff07ff073e08500000000fc3ff00e01c6073e20200000000fc3ff0e0003807007c200000000fc0003ff00380
  | 72 => 0x73e7cf80000000fc3ff3ff07ff07007c000000000fc0003ff000007007c000000000fc0003ff00000f6afdabffffffffc7117ff3e397
  | 73 => 0x7007c000000000fc0003ff0000070000000000000fc000000000007007d000000000fc0003ff380007007c000000000fc0003ff00000
  | 74 => 0x73e4c980000000fc3ff30f0607073e00000000000fc3ff000000007267d980000000fc30f3ff3e0707007d220000000fc0003ff38387
  | 75 => 0x7c033000000000ffc000f0f80007c000000000000ffc000000000073e7dfa0000000fc3ff3ff3fff773e7cf80000000fc3ff3ff07ff0
  | 76 => 0x7c070000000000ffc003f0000007c021000000000ffc000e0380007c00a000000000ffc0000ec00007c000000000000ffc0000000000
  | 77 => 0xfeaffabffffffffff117fffe397feaf5abffffffffff117f13e397feaf5abffffffffff117f13e3977c07f000000000ffc003fff8000
  | 78 => 0x7c00a000000000ffc0000ec00007c000000000000ffc00000000007c070000000000ffc003f0000007c000000000000ffc0000000000
  | 79 => 0x7c000000000000ffc00000000007c021220000000ffc000e0383877c000000000000ffc00000000007c070000000000ffc003f000000
  | 80 => 0x7c071220000000ffc003f0383877c070200000000ffc003f0003807c02b220000000ffc000eef83877c00a000000000ffc0000ec0000
  | 81 => 0x7d07f400000000ffce03fff9c007c408100000000ffc0e00e00060feaffabffffffffff117fffe3977c07f220000000ffc003fff8387
  | 82 => 0x7e66dba0000000fff0f3ef3e3f77e67f980000000fff0f3fffe0707e64c980000000fff0f30f060707e07f800000000fff003fffe000
  | 83 => 0xfffb367ffffffffffffcf0f9f8f7ff82440000000fffffc00c1c08fff9245ffffffffffffc10c1c087ff80000000000fffffc0000000
  | 84 => 0x7ff80000000000fffffc00000007ff80000000000fffffc0000000ffff5abffffffffffffff13e397fffd4ddfffffffffffff1107c78
  | 85 => 0x7ff80400000000fffffc0001c007ff88100000000fffffc0e000607ff80000000000fffffc00000007ffa1220000000fffffce038387
  | 86 => 0x7ff80400000000fffffc0001c007ff80000000000fffffc00000007ff80000000000fffffc00000007ff80400000000fffffc0001c00
  | 87 => 0x7ff8a540000000fffffc0ec1c687ff8a000000000fffffc0ec00007ff8a000000000fffffc0ec00007ff80400000000fffffc0001c00
  | 88 => 0x7ffa1620000000fffffce039f877ff80400000000fffffc0001c007ff88100000000fffffc0e000607ff80000000000fffffc0000000
  | 89 => 0x7ffcc980000000ffffff0f060707ffc0800000000ffffff00060007ffc0800000000ffffff00060007ffab220000000fffffceef8387
  | 90 => 0x7fff0e00000000fffffff007f807ffc0c00000000ffffff0007c007ffedba0000000ffffffef3e3f77ffcc980000000ffffff0f06070
  | 91 => 0x7ffff000000000fffffffff8000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x1fe03f00377c0006fff0000000010122000244214858400000000006664900030c30c968d00000000001fff00000377dfdfb
  | 1 => 0x2222649104104b0e968d00000001e1e1c70dc0bc0b7803f000000014141450980a80a48029000000010000000900800800000
  | 2 => 0x400064922080030c94890000000400020022080010810000000000400020022080010810000000000226600910430c802068d
  | 3 => 0x622220032490490a120400000004100220222c40108584000000004066209220b0c108168d000000040012202208021485840
  | 4 => 0x666664932cb0cb0e968d0000000666664932cb0cb0e968d00000004444649228a0830c94890000000266644910c30ca06868d
  | 5 => 0x666644932cb0ca06868d0000000666600032cb0c80202040000000660064032c800b0e900000000006464649328b08b0c9689
  | 6 => 0x76666493bcb8cb8e968d0000000666664932cb0cb0e968d0000000666660832cb0cb0a16840000000666664932cb0cb0e968d
  | 7 => 0x40002002208001081000000000010000000900800800000000000001000200024400004840000000000012200000021485840
  | 8 => 0xaaaaedb545115f1fb79f0000000aaaa9d7545115c37a33f0000000aaaa892545115c1323160000000666664932cb0cb0e968d
  | 9 => 0xaeae8d354d11dc17a31f0000000abfe8bf54777dc136fff0000000abaa8b2547555c136b560000000aaabab2545117d5b7b56
  | 10 => 0xccccedb669a1971db59b0000000eaaaa92765915d1b33160000000baaa8925d5195c9323160000000baaa0005d51948820204
  | 11 => 0x15101220ab2cc21c8584000000015001200ab08821c8100000000014101220a22c4214858400000000eeeeedb76db1df1fb79f
  | 12 => 0x14101220a22c42148584000000014101220a22c42148584000000015101220ab2cc21c85840000000111010208924c20c04840
  | 13 => 0x15100000ab2cc0080000000000015001200ab08821c8100000000015101220ab2cc21c8584000000015101220ab2cc21c85840
  | 14 => 0x15101220ab2cc21c8584000000015101220ab2cc21c8584000000015101020ab2cc20c0484000000015101220ab2cc21c85840
  | 15 => 0xffffffe445474d228a2832c94a9ffffffe055456d00a668224cce9ffffffe045454d00822822484a90000001faaba92ff5997ddb3316
  | 16 => 0xffffffeae00dc054c001e378000ffffffec898b966618315393132ffffffe88989964410314312132ffffffe667674d32cb2cb2e96ad
  | 17 => 0xffffffebefeddf5dd3bdeb7a7bfffffffeaffedff54f77de37efffffffffeaefeddf54d33de37a7bfffffffeaefe00054d33c8020204
  | 18 => 0xffffffeaaba996545135c332336ffffffeeefefdf76db3df3fb7bfffffffeeefe64976db3cb0e968dffffffeeefefdf76db3df3fb7bf
  | 19 => 0xfffffff01111248024620604860ffffffeaefeddf54d33de37a7bfffffffeaefe89254d33dc132316ffffffeaeaadd254d115e37a316
  | 20 => 0xfffffff151156489a4e22e4c860fffffff145554d8982aa2e484a9fffffff11111248924e20e04860fffffff10111048900a20e00020
  | 21 => 0xfffffff4141628a22e423485cc0fffffff155556d89a6ea2e4cce9fffffff155512489a6ea0e04860fffffff155454d89a6e82a484a9
  | 22 => 0xfffffff455576da2ae6a36cdce9fffffff445574da28a2a36c94a9fffffff4401740a2880236c9000fffffff415172ca22e623685ce0
  | 23 => 0xfffffff455576da2ae6a36cdce9fffffff4555628a2ae6a3485cc0fffffff4554000a2ae680000000fffffff4541768a2ae4236cdcc0
  | 24 => 0xfffffff545574dab8aaa3ec94a9fffffff515172cab2ee23e85ce0fffffff505170cab0aa23e814a0fffffff5001700ab08823e81000
  | 25 => 0xfffffff5401740ab88823ec9000fffffff5401740ab88823ec9000fffffff5401600ab88823c81000fffffff555576dabaeea3ecdce9
  | 26 => 0xfffffff545574dab8aaa3ec94a9fffffff5455608ab8aaa3c81480fffffff545454dab8aa82a484a9fffffff5454000ab8aa80800000
  | 27 => 0xfffffff5554000abaee80800000fffffff555576dabaeea3ecdce9fffffff5511124abace20e04860fffffff545574dab8aaa3ec94a9
  | 28 => 0xfffffff555576dabaeea3ecdce9fffffff5555628abaeea3c85cc0fffffff5555124abaeea0e04860fffffff555454dabaee82a484a9
  | 29 => 0xfffffff7776000bbefec8820204fffffff7667749bbcb8ebee968dfffffff7601740bbc882bee9000fffffff555576dabaeea3ecdce9
  | 30 => 0xfffffff99999b6cd34f34f16972fffffff9899996cd10b34f12132fffffff89999b6c434734716972fffffff777776dbbefeebeedeed
  | 31 => 0xfffffffbffe000ddf7fc8820204fffffffbf11de4dde4e3ef7c860fffffffafffdffd4f77fe77effffffffff99999b6cd34f34f16972
  | 32 => 0xfffffffc9d9fbee63e737797df2fffffffbfffdffddf7ffef7effffffffffbfffdffddf7ffef7effffffffffbfff124ddf7fe8e24a64
  | 33 => 0xfffffffddddfffefbefb7fdfdfbfffffffdddc996efbef94b12132fffffffddddfffefbefb7fdfdfbfffffffdc99fd6ef98b37fdb132
  | 34 => 0xfffffffef41fe8f6ee43f7fdcc0fffffffeefffdff6db3ff7fb7bffffffffee01fc0f6c803f7f9000fffffffe0e1e18f21b03f483780
  | 35 => 0xfffffffefffffff6ff7ff7ffffffffffffefff76df6ff7eb6edeedfffffffefff628f6ff7eb4a5ec4fffffffeffe000f6ff7c8020204
  | 36 => 0xffffffffe01fc0ffc883fff9000fffffffffffffffffffffffffffffffffff9f9fbeff3ff3ff97ff2ffffffff8f9f9eff1bb3ff937b2
  | 37 => 0xffffffffeffe18ffdbbffca3784ffffffffeff740ffdbbebee9204ffffffffeff74dffdbbebee96adffffffffefe000ffdbbc8820204
  | 38 => 0xffffffffffffffffffffffffffffffffffff54dc0ffeee9eb78000ffffffffefffdfffdbbffffb7bfffffffffefffdfffdbbffffb7bf
  | 39 => 0xffffffffffe000fffffc8820204ffffffffffffffffffffffffffffffffffffff76dfffffebeedeedffffffffffe000fffffc8820204
  | 40 => 0xfffffffffff9b6ffffffcf36b76fffffffffff76dfffffebeedeedfffffffffff76dfffffebeedeedffffffffffeddffffffdeb7a7bf
  | 41 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe38fffffffca7fc4fffffffffffdffffffffef7efff
  | 42 => 0xfffffff9191934c934e34e06960fffffff9181930c934c34e06940fffffff89999b6c434734716972fffffff8181830c034434406940
  | 43 => 0xfffffff9998996cd34f14b12132fffffff9998000cd34f00800000fffffff9801980cd00834f10000fffffff99999b6cd34f34f16972
  | 44 => 0xfffffff9999830cd34f34c06940fffffff99999b6cd34f34f16972fffffff9999124cd34f20e04860fffffff9999100cd34f20e00000
  | 45 => 0xfffffffbbba892dd75f5c932316fffffffbbba000dd75f48820204fffffffbaab992dd5197cf32316fffffff99999b6cd34f34f16972
  | 46 => 0xfffffff9c55dcdcd82ab6f584a9fffffff9c01dc0cd80836f58000fffffffd999bb6ef3cf35f97972fffffffbbbb9b6dd75f7cf36b76
  | 47 => 0xfffffffb5f5d7dd9b7ebee4efe9fffffff9ddddffcdb6fb6f5edfbfffffff9ddc54dcdb6f82a484a9fffffff9ddc000cdb6f80800000
  | 48 => 0xfffffffbefe000ddd3bc8820204fffffffbe01dc0ddc083ef78000fffffffbe01980ddc083cf30000fffffffbfffdffddf7ffef7efff
  | 49 => 0xfffffffbf99df6ddf4f3ef7e972fffffffbf98dc0ddf4f1eb78000fffffffbeffddfddd3bfef7a7bffffffffbeff980ddd3bfcf30204
  | 50 => 0xfffffffbfffdffddf7ffef7effffffffffbfff56dddf7feae6ceedfffffffbffeddfddf7fdeb7a7bffffffffbffe000ddf7fc8820204
  | 51 => 0xfffffffbfffdffddf7ffef7effffffffffbfffc38ddf7ffec26fc4fffffffbfff9b6ddf7ffcf36b76fffffffbfff830ddf7ffcc26b44
  | 52 => 0xfffffffcd99ff6e6bc7377df972fffffffc181e30e23c437487940fffffffbfffdffddf7ffef7effffffffffbfffdffddf7ffef7efff
  | 53 => 0xfffffffdd99ff6efbcf37fdf972fffffffcdddfffe6be7b77dfdfbfffffffcddde38e6be7b7487dc0fffffffcdc1ff8e6be4377dfdc0
  | 54 => 0xfffffffddddfffefbefb7fdfdfbfffffffddddfffefbefb7fdfdfbfffffffdd99ff6efbcf37fdf972fffffffdc01fc0ef88837fd9000
  | 55 => 0xfffffffdd99740efbcf23ec9000fffffffdd55980efaeeb4f10000fffffffdcddfdfef9abb7fdb5bbfffffffdc01fc0ef88837fd9000
  | 56 => 0xfffffffdddd9b6efbefb4f16972fffffffdddcddfefbef96b5a5bbfffffffddddfffefbefb7fdfdfbfffffffdd99ff6efbcf37fdf972
  | 57 => 0xfffffffddddfffefbefb7fdfdfbfffffffddddfbeefbefb7f97df2fffffffdddde38efbefb7c87dc0fffffffdddddffefbefb6f5edfb
  | 58 => 0xffffffffefffdfffdbbffffb7bfffffffffe01fc0ffc883fff9000fffffffefffffff6ff7ff7ffffffffffffe1e1e38f23f43f487fc0
  | 59 => 0xffffffffe01fc0ffc883fff9000ffffffffe01fc0ffc883fff9000fffffffffffffffffffffffffffffffffffffe000fffffc8820204
  | 60 => 0xffffffffffe000fffffc8820204ffffffffefffdfffdbbffffb7bfffffffffefffc0ffdbbffff9204ffffffffefe000ffdbbc8820204
  | 61 => 0xffffffffffffffffffffffffffffffffffffffdffffffffef7efffffffffffffe000fffffc8820204fffffffffffffffffffffffffff
  | 62 => 0xfffffffe7e7e79f2ff4ff4effcdfffffffe1e1e38f23f43f487fc0fffffffe1e0000f23f408000200fffffffffffffffffffffffffff
  | 63 => 0xfffffffe9f972cf63f72b685ee0fffffffe5f5f7df2bf6bf6cffe9fffffffebebebaf67f57f5b7fd6fffffffe7e7e79f2ff4ff4effcd
  | 64 => 0xfffffffefe1ff8f6ff43f7fffc0fffffffefe1768f6ff42b6edec0fffffffee01fc0f6c803f7f9000fffffffe9f9fbef63f73f797ff2
  | 65 => 0xfffffffefffe38f6ff7ff4a7fc4fffffffefff9b6f6ff7fc736b76fffffffefff76df6ff7eb6edeedfffffffeffe000f6ff7c8020204
  | 66 => 0xffffffff1f1f3cfb3fe3fe87fe0ffffffff001f00fb0883fe81000fffffffefffffff6ff7ff7ffffffffffffefffffff6ff7ff7fffff
  | 67 => 0xffffffff5f5f7dfbbfebfecffe9ffffffff5e1f78fbbfc3fecffc0ffffffff4f5f5dfb9babfecb7a9ffffffff401f40fb8883fec9000
  | 68 => 0xffffffff801f80ff0883ff91000ffffffff5f5f7dfbbfebfecffe9ffffffff5f5934fbbfebce06b60ffffffff5f4d5dfbbfe9ea4a7a9
  | 69 => 0xffffffffefff40ffdbbffee9204ffffffffefe000ffdbbc8820204ffffffffc99fd6ff98b3ffdb132ffffffff9f9fbeff3ff3ff97ff2
  | 70 => 0xffffffff801f80ff0883ff91000fffffffffffffffffffffffffffffffffffffe000fffffc8820204ffffffffefffdfffdbbffffb7bf
  | 71 => 0xffffffff9f9fbeff3ff3ff97ff2ffffffff9f972cff3ff2be85ee0ffffffff9f8d9eff3ff1eb127b2ffffffff8f9f9eff1bb3ff937b2
  | 72 => 0xffffffffdfdfffffbffbffdfffbffffffffc55fcdff8aabffd94a9ffffffffc01fc0ff8883ffd9000ffffffffaabf92ff5997ffb3316
  | 73 => 0xffffffffefff80ffdbbfffb1204ffffffffefe000ffdbbc8820204ffffffffe01fc0ffc883fff9000ffffffffe01f80ffc883ffb1000
  | 74 => 0xfffffffffff9b6ffffffcf36b76ffffffffffe000fffffc8820204fffffffff99ff6fffcf3ffff972ffffffffefffdfffdbbffffb7bf
  | 75 => 0xffffffffe00640ffc880b8e9000ffffffffe00000ffc8808820000fffffffffffffffffffffffffffffffffffffffbeffffffffb7ff6
  | 76 => 0xffffffffe01e00ffc883fca1000ffffffffe01fc0ffc883fff9000ffffffffe01740ffc882bee9000ffffffffe01740ffc882bee9000
  | 77 => 0xffffffffeabfd2ffd997fffb316ffffffffeabe92ffd997fdb3316ffffffffeaa892ffd995c932316ffffffffe01fc0ffc883fff9000
  | 78 => 0xffffffffe99fd6ffd8b3fffb132ffffffffe98996ffd8b1cb32132ffffffffe55f4dffcaabfee94a9ffffffffe5454dffcaa8aa684a9
  | 79 => 0xffffffffeff74dffdbbebee96adffffffffefeddfffdbbdeb7a7bfffffffffefe000ffdbbc8820204ffffffffe99f96ffd8b3ffb3132
  | 80 => 0xffffffffefffdfffdbbffffb7bfffffffffeffe18ffdbbffca3784ffffffffefffdfffdbbffffb7bfffffffffeff74dffdbbebee96ad
  | 81 => 0xfffffffff55fedffeeebfffdce9fffffffff11124ffece28e24860ffffffffefffdfffdbbffffb7bfffffffffefffdfffdbbffffb7bf
  | 82 => 0xfffffffffffdffffffffef7effffffffffff99ff6fffcf3ffff972fffffffff999b6fffcf3cf36972fffffffff99ff6fffcf3ffff972
  | 83 => 0xffffffffffe649fffffcb8e968dffffffffffe649fffffcb8e968dffffffffffe200fffffc98a1204ffffffffffe000fffffc8820204
  | 84 => 0xffffffffffe996fffffdcb32336ffffffffffe54dfffffcaa686adffffffffffe892fffffdc932316ffffffffffe020fffffc8824a44
  | 85 => 0xfffffffffff628fffffebca5ec4fffffffffff124fffffe8e24a64fffffffffff124fffffe8e24a64ffffffffffeddffffffdeb7a7bf
  | 86 => 0xfffffffffff768fffffebeedec4fffffffffff74dfffffebee96adfffffffffff740fffffebee9204fffffffffff72cfffffebea5ee4
  | 87 => 0xfffffffffff76dfffffebeedeedfffffffffff74dfffffebee96adfffffffffff740fffffebee9204fffffffffff76dfffffebeedeed
  | 88 => 0xfffffffffffffffffffffffffffffffffffffffbeffffffffb7ff6fffffffffff9b6ffffffcf36b76fffffffffff9b6ffffffcf36b76
  | 89 => 0xfffffffffff9b6ffffffcf36b76fffffffffff9b6ffffffcf36b76fffffffffff830ffffffcc26b44ffffffffffffdffffffffffb7bf
  | 90 => 0xfffffffffffe38fffffffca7fc4ffffffffffffffffffffffffffffffffffffffdffffffffef7effffffffffffffdffffffffef7efff
  | 91 => 0xffffffffffffc0fffffffff9204
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xb44aa3cd689d451cd1ac813
  | 3, 0 => 0x642d11e6c4a6369325f4a63d0f45f4b04d11e5645a275325f4abad1325f4b3ab9325f4b02d11e6c4a62d13c5a4a63a4f47449fad14e5f4842d13a994aaad1325f4abaf91e6749fc2168a74ae2d11e6c49a32106564a63acf2744b34d1045f49ead1325f4b3cd11e544a62d1325b4a62d1365f4642d1325f45a264be284a636cfa674a623cf66c4a636d324f4a63b4f26c4af2d11e684a6421ba824a241568a04
  | 3, 1 => 0x9fad11e7445a2711e6c4ae2d1325f45a265288e45a2511e6c4ae2d1325d4b32d1325f4a63691e6c45a254be454a62d11e6b4b22d1285f45a2652a5f4a6264f65f479ad1325f4b3ab91e6c4a82d1325f4762d11e6c4ae2d1328f4b1ad1186c4a62d11e6345a251145f4ad2d1325f4ae2d1305f4a6511ac824b2ad1325f45a271325f4a62c91e6c49a359047f45a265285f4a62d11e854b54d1ac824a63851e504
  | 3, 2 => 0xad2d11e6c4
  | 4, 0 => 0x5a26528672fad3168992f86969934681f0beb4c9a23cf2565a2415686f22ad31aeb42f9156cefa64a64e8b44642d11e74500531686c0f257289085a29d668d06420ce8b575f19cae455a62d11e79362d9210b44a1d167f085a1d08ab4c56220e8455a62d11e6c28ac21e6b44c9d1669055a2808ab6a9a358a2455b3ab8ce5f22ad9298b44c97d6cf342b9508ab4c5a264be5d5a63e97c8f33ad3168a94c97d5d0b44a1d08ab50842d132745aa531688f362d7210b44c97d6c1445a23ce8b085a25114745
  | 4, 1 => 0xa634d68993a2d3268be479596b8b44c9d0bea005a23cd8004b04d1a08f3a2d9e98b4479b1699445a23cc8b4c842d132565a62d11e6c2d2d31f4dd41115698f45a264beb345a265285f59a321688f2b2d3168ae479b15f4c83395882b4c5a23cd8255a64d1688f34ad71f4b44c97d568943397c8ab5c842d132745a62d11e6c002d7288b45397d6b9343e17c8ab4c682d11e6c5a62d11e6c0f2cfd68742f9156cd085a264e8b4ca2358a2455a64d106823a2d3288b2479d1698b44ca3cd8b4ca22d1405f5
  | 4, 2 => 0xa64d152822fad71686c2f9154014c4c97c3494c9a2d11e525842d128883a2d3150903a1156b8b44799c8ab629a34106745a62d132942fad3168994417d698b44c97c9eb5fa242168a0500531685f0ea59e88ae479d1698b4479b0a0b345a284be455a23b1688f3a2d3168993617d698e12b9408ab4c691e8e8455b1d11688c3a2d3294b44c97d590b43615c8ab67a64d11e565abad132571ead3168992f875699346b2d104b5ea62d11e6c500531689914a57168662f9156cf4c9a208beb4c5a23cd8685
  | 4, 3 => 0xa64216882362d7168672f9156ceae3615c8ab4ca22d1325f5ae2d0ce5d22ad3168992f8a5698e83d1d08ab665a19cbe455b34d210823a2d3168632b915698e15a23cd8b449ead14e5f5ae2d132672fad3168993717d568994a17c8ab4c5a264de5f5a62d11e6c0d2d3168a84c97d699346b208a2b6ca62d1325f5a636d68992fa80168994a17d298b44f264beb4c9a208f85f58432168993a2d32687932115698fa6e9588ab4c9a2f91e6755a26528571ead3268be479bd698b4479b0beb4c5f2d11e675
  | 4, 4 => 0xa636cce4f22ad3210f43d1d1699348436d04a00a623cd81a4ae53168992fad31a0833a19d698b44c97caeab44ca511e7459a421ce823fad3269086b2096bb4c5a264beb4c5a264be51500531688f12a531c0b44c97d698b44c9e8beb4c9a2d11e5455a250d85722ad3208b44c97d69944769e4e8b67842b932745005317c8f33a53268be479456a94c5a264beb4ca3ad1325f5842d132942fad3268d641115698b43595c8ab4c84374a2455ae4d168992fad9e68c9479d1698be4799caea00a64d1ac824
  | 4, 5 => 0xa62d11e8c362d7968682b915698ea3c9d08ab4c5a264be5a5b1d31688f362d3288b44117d698b44ca3cbeb5c5a264be455a62d11e672b2d3168ae4c97d6b9445a23ce8b346415cac415a63e568992fad31688f379b1698b44c97c00b4c5a208ce5f5a64d1b6822fa802b8b44c97d0014c5a264be8fa5a265285f5842d132943a2d3268d62b115590b43397c8ab4c682d1325f59a2d1047f2fab4968943a115568672f91450b4ca2421ce825a62d13c8f362d3288b4479cd6cd342f9448ab33669d0ae455
  | 4, 6 => 0x53168994517d5fcb44ca50e8b4c9a3e9ac825ae4d168822fa80168992f8012aab43397c8ab4c9a2d1045f5842d144994a2d9e98b44c97d699445a23cacb5c5a24cbe4555a26528742fad3288b4479c1698ed5a23cd8b4c9a34106565
  | 5, 0 => 0xa6511f4e741115ab9345a1ccbe456a62d0ce5722845a99345a264e85f6005316867228a54014c5a264e804500531f47c36115698fa5a1b0ac456a62d1326c2b915a98d35a1d0ce456a646df47c3a115abf1b7d2d0de456ae2d0e8672f915a993b7d2d0e8456a64d1525f28915aa94c842d132746a63e9c26c28915a98fa7a1e8e8456a642168992f915a68fa641f0e8456a9ad0e8672b915acf1b7d2b8e8456a64d9f4b43a115aa6fa6e2d0e8456ac4d168742c115a88c85a1d0ae456a642168672b115a99345a23cac456a64d1688f38115a98fe5a264e8676a64d252a93a115aa7347d2e0e8456
  | 5, 1 => 0xa62d12c742b915a98b4571b0ae456a63e96874228f18014c5a2651e745a62d0ce5f27915a98b43615c8a25694499f4b43a115a6908832b8e8456a64d210e72b115abb4c842d132746a6511688f3a17dab9345a1d0ba456a64d168692b915a99085a264e8516afcd1f4b44d115a98b43a19cbc456a64d210b44117da98b43615c8a006a6495f4d03a105a99347f2d132746ae51168742f9159f4b44ca50e8456b34d168742f915a9908702d132746a642168993d1d1a99337d340e8416004d1689f2f91569908822d132746b04d1688f3a115a98d05a1b0ae456a64d1a08f3c9d1a99085a24cbe456
  | 5, 2 => 0x2d0d857228016b934842d14e456a64d168702f915a98fa5a264ae3d6a62d11a7433915ac5345a20ce8456863e990b43a115a99345a280ae3d6a64d1feb43a115a98fa5a1c4d8456b3d31686c2b9158013482ad0de455a6511688f3a069a98d85a1d0be456a63e96899288f5a68d0642d11e746a6cd1f4d03a105a993464ad11e746b34d2107428915acf347d2b94e3d67d3419074339058014c3397c8a1a5a62d1328f3a115a98b43a1145c2d6a6455f4b43a1158014c5a19cbe3b5a64d1a6b43a115ab9345a1d0be456b5be968963a115a68c85a15cac4569a3e99ab33a115aa90c7d2d0e8446
  | 5, 3 => 0x9a421689f2f915a9934843e9ce826b3d3268572b115a98fa5a19cac456a636d68672f915a99085a264e8006a63e9687236115a99085a208e8676a64d1688f411d18014c9a358a24559a3e95ca33a115a98fa411d0ce416a6421686c28915abd4c5a1b0ae45600531f4b44c97d4014c842d132745843e968994a1d1a10c85a1d0ce456a6421a0b44c9d1a68c85a23ce84569a42168823f9d180000a62d11e6c40053288b45397d698b4361a0ae456b3ab8e8672b915a99345f15cac4569a3e9047f3a105a98fd5a1d08a36600532687c2f9156cefa6e2b8e84567d2d144994a115a99345a17cac456
  | 5, 4 => 0xa62d0ce5f228a5a98fa5a208ce3d6a63e968932f915a99447d39cac456ae4d168a72f915a98fa5a25ce8456a651210b4411d1aa7343a15ca2456a646df4d03a105acf4c9a3411e746b34d210d03a115a98b43719cbe456aa4d1fab43a111a98fa709d0a0456a64d1aab43a115a99085a2b932746a6421f4b4539b1acf44571d0ae456a62d0de672f915a98b43615ca0456adcd168742e115801337d334e84557d321687436115a99177d2d0e84560053268be479d1699345923ce8456a63e968992f915a99345a280be456a9c31f4b43a115a99347d340e8426a64d1a0b45397d8014c5a23cd8455
  | 5, 5 => 0xa03e968ae3a115ac8fa5a250e8456a64d1f4be31115aa5345a19cae456a64d17c6f2b915a99347d39ca64565a250e8672b915aa5347d2d0c4456a64d2107c2f915a99085a26514746a646df4cd3a1158014c7f2d132745a62d132742f915a99346d9d09e4569a419f4ae3a1159f4f35a264e84569a4220ab437915a98be5a19cae456a64d16874228cd801085a264e8005a64d168712f915a99347d2d1045f6a64d210b4411d1a68fd642d0e8456b3d3210b44c9d1a98fa77ad0ac4560053168993a17d699345a15ca4456a649df4b43a115a31167d2d0e8456a6511686f2f915aa0fa5a264e8456
  | 5, 6 => 0xa64d1688f378f5acf347d318e8456a6385686c2b915ac7345a230e8456b3c31f4ae3a115a99076e2d0e84569a3e968b351115a99085a2a53274600531686c2f9156993483b9ca2456aa53168672f915a99345a208e85f6a64d1f4d032105a98fa6eb40e8456a62d0d85722869a99348436ca24569a32168742f915a99217d2f8e8456b44d1f4bc3a115a68b43a17c8a286a63e9c0672b115ad5346b2d0e8456a9cd1fab43a1158014ca22d11e215a64d210d6289159f4b44ca50e83d67d3c9e0b43a115a99345a23cc8456ae4d168672f915ab9345a1bcbe456a651210b45397da99345f19cae456
  | 5, 7 => 0x7d3bd90b43a1159f4c85a19cac456b3d1210ae3a115a98fa421d0a2456aed3168672f915acefa571d0d8456a64c5f4d03a105a98b43397ca2456a64f1f4b43a115a99346d97ca2456a6511acb43a115a98e05a19cbe456a64d1f4e02b115abf34842d140456a641168672f915a833d7d2d0e8456a642168993a17da98d03a19cae4169a3e9689f2f915acf347d2dce84569a3e9c4b43a1118014ca223ce81a5a651210e728915a98fa5a1d0c6456a63e9b8d03a105a99347f2d104746b3c215c7433915acf345723ce8456b253210b44c9d1a99345a23cce3d6a64d1688f3a159a68ec5a23ce8456
  | 5, 8 => 0x9a415f4b437915801337d2d144455a6511688f3a1bda99337d2d10e456a6421e4b43a115a98fa5a1d0d6456accd168742f915a993e9a2d11e746a651210b4501d1a692a7d340e8416a63e968992b115acf345a1bcbe456a6511685f28915ad3347d320e84160053168993397d5f4f45a250e8456842d132943a19dad6fa669d0ce456a64d1f4b4530f5a99085a264e81a6a64d210d03e1d1a98cd3a19cae456a63e9c07a3a115abf44842d0de456a63e9b8cd3a115abf347d340de416a651612b43a115acf34649d0ae456ae53168672f915a98b44c99cae3d6aacd168742f915a99086bad0e8456
  | 5, 9 => 0x5317c672b9154014c9a3e88a2b5b1d3288b4479d1801525a19cae4559a3e9cec82b115a99345a264ae3d69a3e9ce7f289158014c5a19cbe455842d1287433915a99347d358a2456ae4d1685f28915a98d05a19cbe456a63e9bab428915a98fa5a24cac456a6491f4cd3a115a98fa5a1d0d4456a64d17c5728915aa5345a15ca24567d381907433915a99345a17ca2456a6401b8b43a115ab9305a1d0be456a63e97c672b115a99447d2d14e5f6a6421686c2f915a99347d39d00456a62d132672f915a99347d1f0be456a64c168742f915a99346a2d0e8456b3cd1faae3a115a98b4419d0ce456
  | 5, 10 => 0xa64d168992f915968994a1d0ae45600531686c2b8ed698b44799cbe456a9be8e86728915a99137d1f0e8456afcd200b437915abf447d2d140456a646df4b451115acd48842d0e8456a62d15c672f9159f4b44a1d0d84560053168572289564afa642d0e8456b3cd15c742f9158014c9a2d1325f5a6421e8b44c9d1a99345a15ca84569a42168994a1d1a99346815cac416a64d1f4e72a915a994476ad11e746a64c600b43a115a98b43a19cb0456a64d210e75a209a99445a23d18746a62d0ce5f22801a98fa5a1d0c2456a64d1f4db289158015c5a19cbe455b3d31f4672b115a9934682d106746
  | 5, 11 => 0xa6429f4e7289159f4c85a264e8456a646df4b443915a98fa77334e8456a63e9e2b43a115aaf345a1d0bc456a642168993a1b1a98fa6bad0e84560053210b44c885699085a264e81d6a64d18ab4479d1aa94ca22d11e746002d0ce5f22801698b4479d0d8456b3d3168672f915a99337d2f8e8456a63e992b44c9d1acf347d2f4e8456b3d326908411d18014c5a23cce3d5a64d210b453959a99085a264ce5f67d2d128883a115a990c7d340e8416a63e968993a17da99397d2d0e8456a64d1688f288f5a68fa3f9f0e845600530d85722869668fa70320e8456b3cd1fcae3a1158014c5a23ce86c5
  | 5, 12 => 0x8dbe990b43a115a98b45499cbe456a64d210a9411d18014c84264e81a5a64d1f4e73f115a99445a23cf27469a3e990742b105a98b43395cac456a63e9686c2f915a692e82ad0e8456a62d0e0672b915acf3481ab8e8456a63e9b8b42b115a99325a23ce8456a64d1acd03a115a99337d2d14e3d6a6511688f3a145a99348439d045169a42190a93a1159f4c85a24ce8456a64d210b44c97da99085a2652874600531685f22899698fa5a1b0c4456a62d0de6c2b915ab9085a19cbe456a64d1f4b4490f5acf3484324e8456a6431f4cd3a115aa91b7d2d0e84460053210b43a0756993481b9ca2456
  | 5, 13 => 0xa64d104742b90580000a62d1325f40042168994a1d1698fa5a208d8456a64d168822f945a68fa66b30e8456a9c6df4b43a1158014c7d374a2455a63e9ce51228d9a68fa669d0e4456a64d210823e1d1a994482ad0e8456a651168572b1158014c5a264ae3d5af3e9687434115a99445a1c0ae456a64d1f4be39115a98d05a23ce8676a63a9688f3a115a99347d3e0ac4160053288b43a07969934812d0e84569a34190742b905a98b43397cba456a64cdf4e728915abf3481ad0de456a62d1328f3a19dacf4c7d1b0a2456a63e9687c36115a99347eb40e8416a64d1067428915a9934769e4e8456
  | 5, 14 => 0xaa531686c2b915aa8b43a19cae446a650610b43a115aa8fa6e2d0e8446a64d210e741115a98fa702a8e8456aa4d1f4e728911a99347d328e84160053210b4539b1698b43397c8a1a6b3be95c74228d9a98fa56264e8456a6511688f3a001a98fa5a264ce5f60053168992f915699345a2651e746842d132943a115a99345a23ce6456a6489f4b43a115a99085a264e86f6a62d108742b9158014c9a421ce825a64cdf47c3a115acefa649d0ce456a6511a0b4479d1a98b43a1b0be456a646df4be3a115a99347eb34e8456a6511688f3a079a98fa5a240e84560053268d0419d16a51b7d2d0e8456
  | 5, 15 => 0xb3d3288b4479d1acf347d1d0a8456642d0e8672b915a99207d2d0e8456b351210b43a115a99449a2d14e5f6afcd1f4b4431159f4dc642d0e84569a3e9cec828915ab8fa5a19cbe4560053268b44117d6b9085a1d0ce456ae4d1688f3a115acefa57264e8456a64d1acb428915a98fa5f19cae456a646df4b4538f5aa4fa5a19cae4568dbe9689f3a115a98fa5f19ca2456a93e96867289158014c5a24cbe455b3d32685f28915a99345a208ae3d6a64d1687c2f915a68fa642d0c8456a6421bab43a115a873d7d2d0e8456b3d11f4c93a115acd085a1d0ce456a651168ae479d1abefa5a1bc8a366
  | 5, 16 => 0x9a3e9ce823f9159f4e05a250e8456ae51210b43a115a69055a2b8e8456a650210b43a1158014c842d1325f5a64d1b6a93a115acefa5724ce84568cbe968993a115a99346c9d0be456a64d1f4be32115a99347d3dcaa456a64d168822f9158014c9a2d11e5659a3e9ead03a105a66fa66ad0e845600511688f3a001698b43615ca2456a646df4e728915a68fa642a4e8456a64d1a0b447959a99345f2d11e746a62d132743397da99347d2d1325f6a63e9ded03a105a98fa6819cac416
  | 6, 0 => 0x431f4b43a11400d4c9a421ced03a115ecf3497421687422bcd1f4c85a1d0ac457a64d1f4b43a1147ef6b7d2d0e86722911e68fa5a1fce85122b80298fa4c9d08a1a6004d168741d8c800d4c7d2d15c7436115e99347d32d687422bd9e68b4571d0ae4570053236fa5a11442d4c5a1d0ce5722911c014c802d0e86722b531f4b43a1b08a2570055268fa3a11034d4ca23e9687422845ecf4c863e9687422bd32690882ad0e8457a63e9b8b43a11488f4c9a2d0e85f28915c014c7d2d132741db532690373ad0e8457a64d1f4e72891488f677d2d0e86f33915c014ca23f5687422b53268fa5a1d08a127a64d1fab43a11486f4c9a3e9ce8228915e99347d2d0e86922bd3168743395c8a1a7
  | 6, 1 => 0x3e968741d8d800d4c9a3e9687422845e98fa5a1d0de451b3d3268fa7c2d0ac457002d0e8450300c00d4c9a3e9ceb42b115c0134642d0e85722b59e7d347d2d0e8457a64d200b43a11442e007d2d08a2101801801085a1d0ce4500353271347d2d0e8457a64d1f4b43a1548af67a64d0e85728915e99347f2d0e85122b80268b4479d08a0069a34190b43a15c8af4c9a32568742b915e99347eb41687422b802b934842d0e8456b3cd1f4ae3a1147af4c98be9687422869eb94c9a2d0e85f22bdae99347d2f8e8457a646df4b43a11482f67a6421687433915e99348fbe9a07420bd9e99345a23ce8457a647df4b43a1b08af4c7d2d0f47433915c014c5a1d0ce5f22b53289085a2b8e8457
  | 6, 2 => 0x53168742281006d4c99be9ceb43a115c014c9a421683b10b53268fa5a280e83d70053288b43a17c8ad4c9a41d68ad3a115ecf4c9a3e9a07420bd3268fa5a1d08a197b3d31f4b43a1b08af4c9a3e9047c3a115e98fa5a1d0ce45183d3268fa73b1ce8457004d1f4c83a11434c00a64d17c7422819ac34c9a3e8f87422b80299347d2f88a2160054a68b43a1140cc00a63e9267422869801529a3e9684510b53268fa5a1d08a0d7afcd1f4b43791434f4c9a3e9c6d03a115c014c7f2d0e86722b00268fa642d0e83b6a64d1fab43a11400f4c9a3e9c4b43a115c01539a2d0e84503359e88fa5a1d0de457a64d168ad479d08ae00a63e968933a0ed801539a3e9684510b53288b43a15c8a1a7
  | 6, 3 => 0xa646df4b43a11476e00a64d1f4e741115a9934682d0e85f22b802a7345a1d0ae4560053210b43a1144cd4c9a3e968742284de99347d2d10c7422bd32691f7d334e8457002d0e8572280c00c00a64d212b422885a99345a208e85722bcd1f4c85a29ce8457afd3268fa5a1145ee00a64d1fab41d8858014ca13e9687422b531f4b43a1b0d0457a64d1f4be3a1588ae00a2421687422801a98fa5a2bce86722b802991b7d1d08a1a60053269082288434d4c9a4b5f4d03a105c00fa5a265287422b00268fa681d082006003e968743611400d4c9a3e97eb43a115e99347ead15c7422b80298fa5a1d0762e6b3d3289085a1d08af4c9a3e968843a115c0000a62d0d85722a802991b7d2d0e83b6
  | 6, 4 => 0xa642168a93a19c8af67a64d1fab43a115ebf3497421687422b80269085a1d08a006a63e968763a19c8af4c9a2d0e85f22801c014c7d2d14e6c22b002a7347d1d08a1a6a63e968b33a19c8ae00ae4d168742f9158014c7d375687422b53210fa5a1d0d8457b3d3268fa3a1588af4c7d39d6874228d9c00fa3a11434030035321efa5a1d0d8457a64d1f4b43a12c8af6ba64d1f4b4538f5c014c9a2f8e85722b53236fa5a29ce8457a64d200b43a11400e00a62d0e83b1900d801529a2d0e85722b53269085a1d08a2c7a63e968993a1bc8ae00a64d168742f915aa9347d2d0e86722380299417d2d0e84560053268fd2288434c007d2d0e83b01801abd4c7d2d0e86c22bd3268fa5a1d08a277
  | 6, 5 => 0xa64d1688f3a17c8af347d321687433915e99347d3dd9a7422bd3268fa739d08a307a64d1f4cd569d08af4c7d2d0e86230115e99347f2d0e845003d3268fd5a2b4e84570053268b4228840ac00a641d68742280da993481ad0e85122bd7e7d347d2d0e8457a6429f4b43a1448af4c9a445f4b43a115c014c9a2d14e3d03353269107d2d0e8457a64d168ae3a17c8ae00a64d210741d869ad74c7d371687422b80268fd5a1d08a006b5d3268fa739448af4c9a3e9a0c83a105c01345a27ce84503353268fa652d0e8457a63e96874361408af67a64d1a0742b915e99347d2d0e84504b80298b43391442066a6511f4b4579d08af4c7d341687433915c014c5a23ce84501b002a5347d1d08a1a6
  | 6, 6 => 0xa64d1f4b45391422f4c9a42168823a145ecd34842d1527422b802990d7d2d0e8456b3d3269005a1d08af4c9a42170b43a115e9d347d2d0e84508bd3288fa73b40e8457a64d1f4b43a11468f4c9a3e9687429115ebf4ca2421687422b80299347d1d08a2060053288b4228840cd4c7d380e86728915e99347d2e0e84520b80298dc5a1d08a066a64d1fcb4571d08af4ca242168a93a115ebf4c9a3e9a07420b80299347d2d09a4560053268e7289140cd4c8dbe9687437915c014c9a2d0e85e22b00298fa681d0820360053268fa3a11416d549a3e9ceb43a111ebafa5a2b8e86722bd3268fa5a1d08a187a6511f4b4599d08ae00a64d168742e115a99085a1d0ce5f22bd3268fa73ad0e2457
  | 6, 7 => 0xa64d1f4e7599d08ae00a63e968672b115801347d27ce8450d35ae99347d1f0e8457a64d1f4b43a11418f4c863e9687422869c014c3a19c8a1a033531f4ef682d0e8457a64d1f4b43f1d08af4c9a3e9ceb439115c014c7d19c8a210d3531f4d05a19cac457afd3268fa5a1888af4c7d2f9687433915e990e7d381687422bd3268fa5ead0e8457a64d206b43a11442e009a4016874228018014c5a1d08c4503359e99345a1d0be457a62d0e8672b91482e00a6501f4b43a115801347d2d13e741db00298fa5a1188a216a64d210e75a1448ae00a62d0e8671d8198014c9a2d11e741eb000014c842d132745a64d168742b91414f4c893e96874228d9e98fa6e2d0e84520b80298fa5a19c76216
  | 6, 8 => 0xb3d3268fe5a1d08af4c9a3e9689a3a115c014ca22d0ae4510b53262fa5a1d08a417004d1f4d0641d082d4c9a3e97c7433915e98fa5a1d0ce45163d31f4b44b1d0ce4579a3e9f0c85a1d08af4c842d0e86722869ea5347d2d0e86722bcd1f4e7642d0e8457a64d1688f3a11434e00a64d0e8450d015a99347d2f8e86f22bd32692e7d2d10e457a64d210b4589d08af4c843e968993a19dc014c842d1327422b53268b4569d0be457a6431f4b43a11488f4c99be9687428915c01679a2b8e84503300299347d29c7a1a60059e68fa5711442c00a64c5687422819aa7347d2d0e86722bcd1f4f5682d0e84570053268b43a0ec0ac009a2d0e85f22801a993482be9687422bd3289085a1d0be457
  | 6, 9 => 0xafcd1f4b43791482e00a61d0ce5722869a99347f2d15a7422b80299443a114340660053268b4469d08ac00a7cd1f474228598014c9a2d14e5f22b00299447d114421a6a64d1f4b43a11474e00a63e9b874228698014c5a1d0ae4622b55269127d2d0e8447a64d1a0b43a15c82f4c9a41d687422869e99469a3e9687422bd3236fa73ad0e845700532687c3a1140cc009a3f9687422801800fa5a1d0ce45003002bf345a1bc8a0660053168743395c76c00a651168741d8198014c7d334e84501b59e68fa3a1bca2457b3cd210b4571d08ae00a6511f4b41d885a99499a3e8e85122bda699347d340e841700531f4dc5a1d076c00a63f568742280da98fa5a1d0ce4517b80299347d39ca23b6
  | 6, 10 => 0xa64d216fa739448af539a3e9ceb43a115c01679a3e95c741db53288fa5a1d08a2c7a63e9c0d03a19c8ae00a64d1f4b41d8858014c98be968741db53289085a1d08a1a7a64d1f4de5a1d08ae009a42190b43a115a98b43a19cae451db80299375a1144206600531f4742311434d4c9a3e9687424115c01679a2b8e85722b53266fa5a1d08a217a64d206b43a11400f4c7d2d0e86c22869c014c842d1267422b59e9934841d0a2457a63e9b8b43a11476f348434190b43a115e99347d380e85122bd3269085a1f0e845700531f474338ec34d4c7d2d0e851228d9e99347d39ca2451dbd32690864ad0e8457ae4d210b43a17c8af54a63e968993a115c014c7d2d0e8461db00299347d1d08a126
  | 6, 11 => 0x53168742f91406c00a63e968843a115a69127d321687422bd3262fa5a1d08a3b70053288742b91434d4c9a2d152742f915ea94c7d2d1267422b80299347d1f0e83b60053268fa739588ac00afcd1f4b4378eda98fa70ad0e86c22bd3268fa602d0e8457afd3269005a1d08af4c9a475f4b43a115e98fa5a2c0e86722bd3268fa73b40ac457a64d168672b9147ae00a640168742280da993481ad15c7422bd3268b43a15cac457a64d1f4b43a1b48ae00a64d210b4411d1a99347d2d0c4451eb80299445a1d0ae3b6a64d1f4b43a1141ef4c9a2d0de57228f5e68fa68335907422bd321cfa5a264e84570053268fa2288434d4c9a2d0e8702b915c014c98be8e8450d300299347d208e8416
  | 6, 12 => 0xa64d1c6b43a15c8af4c8fbe9c07433915ebb4c7d2d1327422bd7e68fa5a1bc8a3b7a64d1fab43a11434e00a64ddf4b41d885a99257d341687422bd52991b7d2d0e8457a63e968993a1448ae009a2d08a2103001a68fa5a1d0e44522380210b43a11406006a63e9c0ae3a19c8ae00a64d168672f915a9934842d1047422bdae68fa66ad0e8457aa4d1f4b43a14488f679a3e95ca73a115e9934842d0e84e22b80299345a1bcbe456a64cdf4d05a1d08af4c7d38168993a115e99347d2d12c7422bd3268cd5a1d0ae457a63e968993d1d08ae00afcd1f46f228698014ca23e8e83b0d353268b43a17cba457a63e96874228d842f4c9a421687422869e9934843e968993a3d9e68fa571d08a3b7
  | 6, 13 => 0xa64d210a93a1448af4c7d2d0e8672f915ea9347d2d0e84410bd3288fa5a2ace8457a6511f4e75a1448af67a64d210d03a115e9934973e97c7422bd3268fa70340e8457b3be968ae3a19c8af539a449f4b43a115e993a9a3e9687422b80269035a1d08a006a64d1f4cd609d08af4ca23e970b43a115c014c9a2d08a2102300299347d1d0761a6afcd210b4571d08af4c7d2d0e86731115ecf4c9a40d687422bd3268fa5cad0e8457a64d1fab43a11488e00a64ddf44510869a99347dad0e8450d3d3268fa672d0e845700531fcb43a11406d4c9a2d140742b915ecf347d340e86f22b802a8fa5a1d0ce446a64d1f4b43a1146af4c7d2d1527433915e99347d334e8450d3d3293347d340e8457
  | 6, 14 => 0x531f4b4361448ad4c9a2d0e85f22869e98fa5a2a8e86722bd3288fa5a1d0c4457004d0e8450d01800d4ca22d0e86f2b915e991b7d2d0e85122bd3269085a29cbe457004d1f4451086800c007d321687433915a99447d2d1627422bd3668fa682d0e8457a6526691f7d1d08af4c9a3e968742287de993e9a2d0e85722b80299345a0ec64216b3d31f474339448af679a3e95c7433915df4d0642d0e86722b80299347d1d0820a6a63e992b43a19c8af4ca23e968a93a115c01345a1d0760600300268fa5a0ec42006a63e96874228d800f347d32184b43a115e99347d340e841053d9e692e7d1d0a24579a3e990b43a1448af4c7d2d13274338f5c01345a15c8a21003532691f7d2d144457
  | 6, 15 => 0x53269075a11442c00a63e968993a115a68fa642d0e84510b80299343a11434046a64d1f4b44391400f4c9a421687422829e98fa682d1327422bcd1f4b4411fce8457a6515f4b43a1388af4c9a3e9a0af3a115c014c5a1d076360335ae99347d340e8417b5d31f4b43a1b08af4c9a47df4e03a115c014c7d2d0763610b00269085a27ce84560053168451081806d4c8fbe96874228d9e99447d2d0e85f22bd3268fa5a1d098457a64d1f4b4521d08af4c9a2d0e8712b915c014c842d0ce4510b00299345a1d076046b3d3268fa639d08ae00a64d1688f22885acf447d2d15c7422b801f4b43a1144c006a6431f4b43a11482f4c9a3e9c0ae3a115e99347d2d0e845013d31f4b4571d08a367
  | 6, 16 => 0x549f4b43a19c8ad4c9a3e968993a0f5e9934842d0de5f22b80299086e2d0e8456afd3269035a1d08ae00a64d1a074208198014c5a1d0d84503300299348439ca2456004d1f4741d86800c00a64d1f4d0208858014c7d2d0d84510b002990c7d2d0e83b6b3cd1f4e7571d08ae00a9be9687433915a9934973e968a71eb80268742b91434006a64d1f4be3a1448af4c8dbe9687422885e98fa5a264e845003d31f4b4411d0ce45700511f4c85a1d08ad529a3e9687428915e99343a15ca24520bd3268fa5a1d08a237a64d1f4b456a888af67a6511f47428915e88fa68321687422bd3288fa5a1f0e8457a64d1fcb43a11434e009a2d0e8571d801a99447d325687422bd31f4b43a19c8a1a7
  | 6, 17 => 0xa6431f4b43a11476f539a3e9687422885e99347d340e85620bd323efa5a264e84570053268d65a1d08ac00a6511fab4228858014c5a1d0760601b4d1f4e768320e84570053210b43a1188ad4c9a3e97cba3a115e9934973e9ce5122b80298fa5a0ec42036b3cd25cfa681d08af549a47df4b43a111c014c842d0e8671db4d1f4d0642d0e84570053268b4479d076c007d2d0e8451b0018014c5a1d0ae3b1b353268fa5dad0e8457a63e968ae4c9d08af4c9a421a0a93a115e98fa682d1267422b80298b42b91442036ae4d1f4b43a17c8ae00a6431f47422869a9934842d0ce5f22b80298fa5f1d0ce4560053268741d8c834c00a651210b422885a99348fbe9688722bd9e98fa5a1d08a367
  | 6, 18 => 0x4d1f4b44391400d4c9a4215ca93a115e991b7d2d0e845003d31f4b45724ce8457a64d16857289147ae00a64d1a0742b905a993495c21687422b8029934839d08a1a60053168743615c8ad4c9a3e988b43a115ecf4c9a3e8e845183d9e99347d2d10e457aa53168743395c8ae00b3cd210ae3a115a99348f3e9687422b8029934842d08a2160053263085a1d08ad54a63e9b8b43a115c014c7d2d0e84512b00298fa3a0ec6c1a6a646df4d05a1d08ae00a61d08a1a0300da99447d2d1047422bd5299347d39ca245700531f4451086806d4c7d2d1267422801e99347d2d0e845123d3288fa5a1d09c4570053210743391434c00a64d11e7422869acf4c7d340e86722bd3268fa5a1d0a8457
  | 6, 19 => 0x53210fa5a264e8c00a61d0ae450d00da9934842d0e84f22bd5268fa5a2b4e84470053268fa3a11480c00a64d1685f28915a991b7d2d15c7422b801f4b44c9d08a0060053289083a11434d67a6511f4d03a115e99347ead0e84520b8029944842d14e746b3cd224fa571d08af348fbe990b43a115c014c5a1d0ae3b01b53268fa5a208e84570053168672b9147ac00a63e8e86c22869a98fa7a2d0e86722bd323efa5a24ce84570053268cd3a1140cc00a64d2107c3a115a9934842d0e85622bd9e98fa5a264e84570057e69085a1bc8ac00a64d1f4cd228858014c7d2d1444501b57e88fa5a2b8e8457a64d168742b9288af4c9a421687438115e68fa5c2d9687422b80298fa5a1d0d83b6
  | 6, 20 => 0xa642168743799c8ae00a64d1fab43a0eda99345a23ce86f22bd3268b43a15c8a1170053269005a11442c00a64d19a742b915abb4c5a1d0ce5722bd3210fa5a264e84570053269083a11434d5fa63e96874228d9e9934842d1407422b80299345a1d08a296b3d31f4b4499d08af4c9a451f47c3a115e99348438d687422bd3268fa5f1d08a007a64d210d05a29ce8f54a64d1f47c3a115e98e05a1d0ce5722b80298b43a19c8a0560000298b43397c8ab4c9a31568742b915c014ca1be9687422b0029937842d08a21600531f4741d86806c00a64d1f4742283da993481ad0e8450d3d5299445a1d0ae45700531f4b44b1d08ad4c9a4b9f47c3a115e98fa5a1d0ce45053d3268fa5a1d08a387
  | 6, 21 => 0x53288b43a1140ac008dbe9687422801a99347d39d684517bcd1f4b4599d08a447004d210b42288400d4c9a41d687433915c014c9a3ece8450d353268fa5a29cbe457a63e96874228bc5cf4c9a47df4be3a115e98fa682d0e86720b80299345a20ce8456a94d23efa5a1d08af347d32168ad3a115e99447d2d0e845053d9e991b7d2d0e8457a64d1f4b43a1142ef4c9acd1f4b43a115e993463ad0e85722bd32690856aa4e84570053268fd3a11434c00a23e9689f3a115a99347d2f95c7422b80299345a17c8a216a9cd23efa5a1d08af3496be990b43a115e68fa62b0d687422bd3268b4479d0ce4570053250fa5a1d08ac00b5cd1f4cd3a115800fa5a24ce84500300299347d1d092456
  | 6, 22 => 0xa651210b43a1bc8ae00a6511f4e728915a99347d340e86720bd3268fa739448a437b1d3268b4479d08ae00aa3e968742200d801347ead08a2100353268fa5a1d08a1c7a64d210d65a1d08af34843e990b43a115c01677d2b8e86722b53268fa682d0c8457a64d1f4d03a1bc82f4c9f4d210b43a115c014c9a3f9684510b531f4b43a1bcd84579a3e9a0b44f9d08af4c99be9687422869ecf345a1d0de5722bd3288b43a15ca2457a6421f4b4499d08af4c9a3e968a222869e99337d2d0e8451ebd3268fa5f1d08a0f7a64d1f4f65a1d08af4ca4cd168742b915e98fa5a1d0ce450ebd3268fa67ad0e8457a64d1f4f45a1d08af4c9a3e9687426915c014c7d2d10e4501b53268fd5a1d08a3b7
  | 6, 23 => 0xa74d1f4b43a11434f4c7d2d0e8451b069ea5347d2d15a7422b80299343a17c8a1a60053268b43a1608ad4c7d371a0b43a115e99347d39da05122bd9e68fa64ad0e8457004d1f4be3a11400d679a3e95c7422885e993494c21687422b8029934801d08a1a6b2531f4b44c9d08ae00a64d168742f8eda99347d2d14e3d00380299347d2d096456a63e96874339588af4c5a264e8672b915e9934842d0e87122bd3268ed5a23ce8457b3d3268fa5f1d08af4c9a38168742b915e99348436d687422bd3269087d2d104747a63e968743819c8af4c9a2d11e8c3a115e99347d2d0e845113802bf347d2d1404560053230fa5a1d08ad4c7d2d0e86722821e99347d2d0e845053d3268b43a17c9e457
  | 6, 24 => 0xafcd1f4b43791486f4c9a3e9f0d03a105e98fa5a280e86722bd3268fa73b40e8417a6511f4b43a1c08af4c7d38d687433915e98b43a19cae45003d32691f7d2d14e3d7a64d168742b91460f4c9a4220cb43a115e994b9a3e9687422b80298fa5a1d0ce3b6003e990b43a11406d4c7d371687422801e9934842d0be5122b80269083a11434006a64d1f4e72891400f348fbe9689f3a115e99347d341527422bd3268b447a24e8457a64d1f4b45729c7af4c9a3e968672f915c0167a23e95c7422b59e68fa571d08a437a64d20ee75a1d08ae00a64d1688b3a115a98fa66ad0e86722bd3268fa5a1bcbe457a634168743395c8af4c9a3e97cad3a115c0134842d0e83b00353268fa5a298e8457
  | 6, 25 => 0x531fab42288406d4c9a3e9ceb431115e9934972d11e7422bd323efa6e2d0e845700531f4f25a1d08ac00a64bdf47422869a99348fbe9ce5122bd3288d05a1d0ae457aa53218fa5a1d08af4c9a4216874228a5e98b4571d0ce5722bd3268fa5a1d08a0170053268b43a11c8ad4c9a40568a93a115e98fa6e2d15c7422bd7e991b7d2d0e8457a64d168af3a15c8af4c9a3e9687422875ecf347d3415c7422bd3268fa669d08a0b70053210b42288406c00a642168672f915a99448439d687422bd3262fa682d0e84570053288fa3e1d08ac00a64d1fc7422869a99447d2d0e85622b80298fa3a19c8a1a600531f4b44c9d07ac00afd11f4b437915a99347d334e86722b802a7347d1d0a2456
  | 6, 26 => 0xa64d1f47c3a11400e00a93e968742280dad3347d321687422bcd1f4b456a7ce8457a64d200b43a1bc8af4ca23e968a03a115c01347d2d14e3d00353269015a1d0be4570053210b43a1b08ac00a9be968742280d8014c9a40d684510b53288fa71ad0e8457a651168742b91400f4c9a3e968a53a115df4b44ca50e86722bd5299085a1d0ce457a64d1f4b43a1588af54a64d1688f3a115e99346dad0e85f22bd3268b44c9d0ae457002d0e8672281800d67a64d1f4b4538f5e9934842d0e8450dbd31f4b44c9d08a1a7a64d1f4d03e1d08ae007d2d0ce4510801abf347d341686f22bd31c0d25a1d0ce457004cdf4b43a11488d4c9a3e9ccb43a115e99347d2d0e845043d5268fa5a1d0881a7
  | 6, 27 => 0x4d1f4e72891400d34843e9689f3a115e98fa5a1d0e26722bd9e98b43a19cae457afcd1f4c95a1d08af4c9a48df4be3a115c014c9a2d07621033532692e7d340e84170053210b43a0ec06c007d2d1287433915acf4c7d371687422bd32692c7d334e8457a651168ae3a15c8af4c9a3e9cecd3a115ecf4c9a3e9567422bd9e691f7d2b8e8457a64d168743397c8af679a4b968742b915ecf4c9a3e9ce5122b80298b43a19c8a046a64c63efa5a1d08af4c9a2d0e86f2f915e99347d2d0e845153d3268fa5a1d0a6457a64d1f4b4391147af4c9a421687425115e99347d2d15aa71eb80298fa5f1d08a036b3d3268fa5c1d08af34953e9a0b43a115c01345a1d08a0500353269005a1d0ce457
  | 6, 28 => 0xa646df4b43a11434e00a62d0e8671d8c9a98fa3a19ca24520bd3268fa5a208e83d7a646df4b43a1147ae007d2d0e84622801a99347f2d0e86722b80298b43a1144c066a6421c0b43a19c8af4c9a3f9687437915e99347d2d0e84507380299347d1e08a116003e96874338ec00c00a63e9684513085a993484315687422bd32691f7d1f0e8457a64d1f4b4519d08af549a42208b43a115ebf348fbe9686f22bd75f4b43a1bcce457002d0e8672b91400c00a22d0e84503001a9908822d0e86722bcd1f4c85a1d08a1a7a64d1f4d15a1d08af54a63e9687436115c01447d2d08a21003002993422884340660053210742286806c007d371687422801a9934893e9a07420bd31f4b4499d08a1a7
  | 6, 29 => 0xa63e9e8b44c9d08af4c9a2d0e85f2c915e68fa5a265287422b80298fa5a1d08a3e600531688f3a19c8ad6ba63e96874228d9e99347d391687422bd3288fa5a1d0e2457b3d3288b43a15c8af4c9a401ceb43a115e99347d39d688222bd3268b4479e4e8457004d1f4b42288400c00a64d168571d8858014c9a40ce8450d353268e0692d0e8457a63e968743919c8af4c8dbe9687422911e99087d371687422bd3269085a1d08a117a6cd1f4b43a11414e00a64d168a2228198014c99be9684510b53269087d39ca24570053288b43a11408d5da6421687433915ead4c9a3e9ce5122bd3268b43a17c8a297a64216874339448ae007d1d0ce450d001a99345a23ce85122b80268fa3b9d08a1a6
  | 6, 30 => 0xa63e96874361448af529a3e9687422869e99347d2d0e8451cb80298b43a15c8a266a64d224fa669d08ae009a3e8f874228018014c83ad0e86722b55299347ead0e84570000299445a23ce8a00a23e968741d8018014c9a2d0e8450f300299343a0ec3406600531f4b4538f406c00a64d20ab43a1158014c9a3e876210d353268fa6b2d0e84570053268b42b9588ac009a3e96cb422885acf347d341907422b801f4b44f9d08a036b3d3268fa3e1d08ae00a22d0e85722801a99347d334e85522bd328908822d0e84570053268b43815c8ac00a64d0ae4510869a9934682d0ae5622bd3268be5a1d0ae457a64d25cfd5a1d08af4c99be9687422905e9948842d1527422bd3269075a1d0a2457
  | 6, 31 => 0x4ddf4b42288400d4c7d2d0ce51228f5c014c7d39ca24501b002d7347d2d144456a63e9beb43a19c8ae00a63e9a074339058014c7d1d08a260d353269085a1d08a137b5d3268fa5a21c8af4c9a3e96ab43a115c014c7d1d4e8450d353288fa5a1d0e44570053268fa7391458d4c9a2d0e857228bdc014c5a1d08a3603359e69087d2b8e8457a64d1f4b4489d08af4c9a3e9b6b43a115ecf34842d0e86f22b80298fa5a1146c216a64d168742b91458f4ca2421687428915c01447d1d08a1a00300298fa5a1d076266afcd1f4b4569bc8af4ca4cd210b43a115e99347d341847420bd3263087d2d0e84570053210b44c9d0ced4c9a3e97c7422869e991a7d2d1327422b80298b43a1140a036
  | 6, 32 => 0xa64d25cb43a17c8af4c9a3e9a07420885e99345a23ce8450f3d3269067d2d0e8457a64d1f4b42f9448af347d321687422829e9934842d0e85122b80268fa3a114340060053268742b8ec34d4c9a3e968742282decf4c9a3e9047422bd3269095a1d09c457a64d1f4b4491d08af4ca2421f4b4539d1e993497401687422bdae98fa5a264e84570053266fa3a11434d4c9a3e9687422851e99347d2d14e5622b80299347d2888a1a6a6431f4d05a1d08af4c842d1327433915e9934843e8f87422bd326908702d0e8457a64d1f4b4539c08af5f9a421f4b437915e98fa5a1d0ce4a22b80268fa5a1d076006a64d20eb43a11442e00a64cdf4b43a0ed8014c9a341688f3a300299445a23ce8456
  | 6, 33 => 0x53a68fa3a11434c00a63e8e8451b069a99345a1d08a2f16bd3218fa5a2b8e84579a3e9689f3a11434f4ca23e9687425115e99347d2d0e84514bd3210b43a19c8a007a63e968993a1b08af4c9a2d11e7422801c01679a3e9927422b00298b44c9d08a066b453268fa5f1d08ae00a63e9689922885a99347d334e85122b802cefa571d08a036a63e968993a1143ae00aa4d1687422019aa94c9a2d0e85f22bd3268fa5a1d08a317a64cdf4b4539d08ae00a63e968672f915801549a3e9684410b00299085a1d0ce456a64d206b43a1bc8ae00a62d0e857228d9a990c7d2d0e845003d3289085a1d08a217a6421a0b43a19c8af4c99be96874228ede9934682d11e7422b80299345a21c8a066
  | 6, 34 => 0xa64d1f4b4401d08ae00a62d1267422819a98fa5a1d0d845003d3268fa669d08a217a63e968843a19c8ae00aa4d168742b911a9934822d0e85f22bd3268fa5bad0e8457a64d1f4b4339588ae009a2d0e84502001a99347d37d687422b802991c7d2d0e8456a642168ae3a19c8af4c7d2d0e87232915e68fa68321687420bd3268fa5f2f0e8457a64d168ae479d08af4c9a3e968742281de98fa682d0e86c22b80298fa5a1d08a1d6a64d210b4579d08af4c9a3e9cab43a115c014c7d1f0e84501b53268fa632d0e84570053269085a264e8c00afbe9686f2280da99347d2d14e3d0d3d31f4b43a19c8a117a64d1f4e33a1448ae00a63e99a7433915a9934973f9687422bdae98fa5a24ce8457
  | 6, 35 => 0x14ca2421687422801c014c9a3e90e450d300268c85a1d08a0660053168993a15c8ad679a3e968a03a115c01669a421687422b00268fa642d08a216a63e9b8b43a11434f4c7d2d132943a115e9934842d1327422bd3268fa681d082007
  | 7, 0 => 0x299347ead0e845600531f4b4539d08a03700531f4b43a19ca24570053268fa5a1388a217a64d25cfa682d0e84580053268b43a114340670053269085a1d08a0070053268b43a1147a0670053268fa5a114421a7afd3268fa5a1d08a3b80053268fa5a1147a21700531f4b43a1147603700531f4e05a1d0ce457a64d23efa73ad0e84580053268fa62ad0e8457000029934842d0e8456a64d1f4b4569d0de4580055299447d2d0e84570053289127d2d0e84570057e99347d1d08a1a7a64d224fa5a1d08a438005326908682d0e8457004d1f4b43a19c8a007a64d1f4e75a2b8e84580000298fa3a114340360053268fa3a114341670057e99347d2d0e83b7aa53268fa5a1d08a218b3d3268fa5a1d0ce458005321cfa5a1d0ce457b5d3268fa5a1d08a1a80000298fa5a1d076036
  | 7, 1 => 0x53268fa702d0e84570000299345a1d0be456aa532691f7d2d0e8458005ae68fa5a1d08a4470053268fa3a1147a1a700531f4b43a1bc8a0370053268b43a15c8a447000029934802d0e84560053268fa5a1d0761a7a64d25d1f7d2d0e8458a64d224fa5a2b8e8458a64d1f4e75a2b4e84580059e68fa5a1d0de4570053288fa5a1d0a2457a64d1f4b43a1448a4380053293347d2d0e84570053268b43a15c8a1a70053268b43a15c8a3d7004d1f4e75a1d08a007b3d3268fa73ad0e8458a64d224fa5a1d08a0080053268fa63ad0e84570053269085a2b8e8457a64d210fa5a1d0ce458aa53268fa682d0e84580053268b43a114880670053268fa5a1d08a1170053268fa5a11488217a64d224fa682d0e8458a64d210fa5a1d0de4580000299347d334e84560057698fa5a1d0ce457
  | 7, 2 => 0xa64d1f4b43a11442008005ae99347d2d08a217a64d25d087d2d0e84580053288fa682d0e845700531f4b4571d0ce457a64d23efa5a1d0a245800531f4e75a1d08a0370053268fa5a2bce8457aa53268fa5a2b4e8458a64d224fa5a2b4e8458a64d1f4d05a1d08a218004d224fa5a1d08a00700531f4b43a19c8a0070053268fa5a1d08a307b3d3269127d2d0e84580000299347f2d0e84560000298fa5a1d0ce456a64d1f4b43a1448a0080053269085a2b4e84570053288fa5a1d08a21700531f4d05a1d0ce457a64d1f4b43a11486218a64d1f4b4539d08a1a80000269085a1d08a0060053268fa5a1d0a2457a64d1f4b43a114761a8a64d1f4d0612d0e84580053268fa3a114881a7a64d1f4d05a1d0a2458a64d210fa73ad0e845800531f4b44c9d0ce4570059e9934842d0e8457
  | 7, 3 => 0x1f4b43a19c8a00600532891f7d2d0e8457a64d23efa5a1d08a4380053268b43a114820670059e98fa5a1d0ce457a64d1f4d05a1d08a0080053268fa5a11482217004d1f4b43a1448a0070053288fa5a2b8e8457a64d1f4b4571d08a4380053268fa73b40e84570059e692e7d2d0e84570057e9934842d0e8457a64d23efa5a1d08a2180000299345a114420660053268fa682d0e84570000299085a1d08a0360053269085a2a4e8457b3d3268fa5a1d0a2458a64d1f4b43a19c8a448a64d1f4b4571d08a2180053268fa5a2cce84570053288fa5a1d08a007a64d1f4b43a11486008a64d1f4b43a19c8a1a8b5d3268fa5a1d08a418a64d1f4b43a19c8a3d80053268fa5a264e8457a64d1f4b43a1bc8a1a8aa53269087d2d0e8458a64d1f4b43a1bc8a3d8005323efa5a1d0ce457
  | 7, 4 => 0x298fa5a1d08a2660000288fa5a1d08a0060000299343a11434066004d1f4b43a114860070000299347d114421a6a64d23efa5a1d08a0080053268fa5f2d0e8457a64d1f4b4569d08a218b5d3268fa5a29ce84580053268b43a15c8a4170059e99447d2d0e84570053210fa5a1d0ce457b3d3268fa5a1d08a4380000299345a1d076066a64d1f4e75a1d08a4480000299347d2d076216004d1f4b43a11442007b5d3268fa5a1d08a3b8a64d23efa682d0e84580000299345a15c8a216a64d1f4e75a1d08a1a80053e99347d1d08a1a7b3d3268fa5a1d08a218a64d210fa5a1d0a2458ab53268fa5a1d0a2458005ae99347d1d08a1a7a64d1f4d05a2b8e845800002993481ad0e84560055298fa5a1d08a0370053224fa5a1d08a0370053269085a1d0be457005ae99347d2d0e83b7
  | 7, 5 => 0x53268b43a15c8a3b7a64d224fa5a1d08a448a64d1f4b4569d08a008b5d3268fa5a1d0ce4580000299347d1d0761a6aa53268fa5a1d08a1a8a64d224fa5a1d08a1a8a64d1f4b43a114341080000299343a15c8a1a6a64d1f4b43a11434118a64d25cfa5a1d08a1a80057e692e7d2d0e8457a64d1f4d05a2b4e8458a64d25cfa5a1d08a3d80000268fa5a1d08a0060053289087d2d0e84570000299345a1d0ae3b6a64d25afa682d0e84580000299337d2d0e8456004d1f4d05a1d08a0070053268fa5a1d08a2f70000299347d2d14445600531f4b43a1448a0370053268b4539d08a0670053268fa5a1d08a2c7a64d23efa5a2b8e84580053269085a1d08a1a7a64d210fa5a1d08a218b3d3268fa682d0e84580053268b43a114760670053268fa5a114762170053268fa3a114821a7
  | 7, 6 => 0xa64d1f4b43a1448a448a64d1f4b4411d0a245800002a9347d2d0e84460053268fa5a2a4e8457afd3268fa682d0e8458b5d3268fa73ad0e845800531f4d05a1d08a037a64d1f4b43a1448a3d80000299347d2d10e456a64d210fa5a2b8e84580053268fa5a2ace84570053268fa73ad0a2457a64d1f4b43a19c8a418a64d1f4b43a1bc8a4180053268fa5c2d0e8457a64d23efa5a2b4e84580057e99447d2d0e84570053268fa539d08a1a7afd3268fa5a1d08a4380053268b43a19c8a0670053268fa5a19c8a2170053268b43a1bc8a067a64d1f4d0642d0e84580053268fa5a1bc8a217a64d210fa5a1d08a0080053268fa3a114761a7004d23efa5a1d08a0070053268fa5a29ce83b700531f4b43a11442037b3d32691f7d2d0e84580000298fa5a1d08a366a64d210fa682d0e8458
  | 7, 7 => 0x5323efa5a1d08a0370000298fa5a24ce84560059e99347d1d0a2457004d1f4d0642d0e84570053268fa5a1f0e8457a64d1f4b43a1bc8a3b8004d210fa5a1d08a0070053268fa64ad0e8457a64d1f4e75a1d08a418a64d1f4b43a114421a800531f4b4571d08a0370053268fa3a19c8a1a7b3d3269087d2d0e84580053268fa3a1bc8a1a70053268fa5a1d0be4570053268e75a1d08a0670059e68fa5a2b8e8457a64d1f4b43a1143415800531f4b43a19c8a4470053268fa5a1d0ce3b7004d1f4b4569d08a0070053268fa5a1d0de3b700531f4b43a114060070053268b43a19cae4570053268fa5a1d0763770053268fa5a1d0c4457b3d3268fa5a2b4e845800531f4b43a19c8a1a70053268b43a1bcae45700531f4b43a19c8a3d70053268fa5a2c4e84570000298fa5a264e8456
  | 7, 8 => 0x2a5347d2d0e8456afd3268fa5a2b4e8458a64d1f4e75a1d08a3b80053268fa3a1288a1a70055299345a1d08a067a64d25cfa5a1d08a41800002a7347d2d0e84560055299347d2d08a217a64d1f4b43a11434008a64d1f4b43a1147a00800001f4b43a114060060053268fa5a208e84570053268fa739d08a1a70053268fa5a1d09c45700532692e5a1d08a06700532692e7d2d08a2170053268fa5a1d08a1a70059e98fa5a1d08a0370000299347ead08a2160053268fa73ad0e83b7a64d1f4d05a1d08a1a800002991b7d2d0e8456000029934842d08a2160053288fa5a1d08a1a7a64d210fa5a2b4e8458b4d3268fa682d0e8458a64d1f4b43a114861a80000268fa642d0e8456afd32691f7d2d0e8458a64d1f4b43a114882180053268fc7d1d08a1a7a64d1f4b43a19c8a3b8
  | 7, 9 => 0xb5d3268fa5a1d08a218b3d3268fa5a1d08a1a8a64d25cfa5a1d08a3b8b3d3268fa5a1d08a3d80055299347d1d08a1a70053268b43a1448a0670053269127d1d08a1a70053268fa3a114341070053268fa5a1448a2170053269085a29ce84570053268fa3a114341170055299347d2d0e83b700532692e7d1d08a1a70053269127d2d0e83b7005ae98fa5a1d0ce4570055299345a1d0ae457a64d23efa5a1d08a44800532692e7d2d0e83b700532692e5a1d0ae457000029934841d08a1a60059e99347d340e8457a64d23efa5a1d08a1a8afd3269087d2d0e8458b5d3268fa5a1d0a2458a64d23efa5a1d08a3d80053210fa5a1d08a037000029934842d0e83b60057e68fa5a2b8e8457a64d1f4b4571d08a3d8a64d1f4b43a1bcce4580000299347d2f8e8456a64d224fa5a1d08a418
  | 7, 10 => 0x53268b43a114860670053269085a1d0ce4570000299447d2d08a2160053268fa5a11486217a64d1f4b43a11482218b5d3268fa682d0e84580000298fa6e2d0e84560053269085a1d0de4570053268fa5a1d0a23b70000299347d39ca2456a64d210fa5a1d08a1a80053268b43a15ca24570053268b43a11442067a64d1f4b4569d08a44800532690880ad0e84570000299345a1d08a05600531f4b43a19c8a417aa53268fa5a29ce8458005ae99447d2d0e8457b5d3268fa5a1d08a4380000299347d2d14e3d6a64d1f4b4569d08a3d80053268fa5a1d08a0a70057e98fa5a1d08a0370000268fa5a27ce8456004d1f4b43a11434007a64d1f4d05a1d08a0a80000298b43a19c8a066004d1f4b43a1147a007a64d224fa5a1d08a3b8a64d25cfa5a29ce84580000298fa5a19c8a216
  | 7, 11 => 0x53268fa5a1d0e04570053268fa3a114421a7a64d1f4d05a1d0ac458afd3268fa5a1d08a1a80053268b43a1140c0070000299445a1d0ae4560053268fa5a1144200700531f4b43a114340370053268b43a15c8a43700531f4b43a1147a037a64d216fa5a1d0a24580053268fa5a1d076217a64d1f4b43a1143416800531f4b43a19c8a3b700002cf347d2b8e84560053268fa3a114341570000299347d2d08a216aa53268fa5a1d0ce4580000299317d2d0e84560053268d05a1d08a0670053268fa682d08a2170053268fa5a1d0763070000298fa3a19c8a1a6a64d1f4b43a1448a3b80054699347d2d08a2170000298fa5a1d08c4560053268fa682d0e84170000298fa5a1d0ce3b60053268fa3a1448a1a70053268fa5a1d0763670000298b43a19cae4560000299445a1d08a066
  | 7, 12 => 0x531f4b43a1bcce4570053268fa5a1d0760070000299347d1d08a1a60053268fa5a280e8457a64d1f4b43a19ca24580053268fa681d08a1a70053268fa71ad0e8457a64d23efa5a1d08a4180053268b43a15c8a007aa53268fa73ad0e84580053288fa5a29ce8457a64d1f4b43a1bca24580000299347d2d0e83b60053268fa682d0e83b70000299377d2d08a216a64d25cfa73ad0e845800532691f7d2d08a2170053268fa66ad0e84570053268d05a1d0ae4570053268b4571d08a0670053268fa5a2b88a2170000299447d1d08a1a6a64d1f4b43a114762180053268fa3a114861a7a64d1f4b43a1148200800532690873ad0e845700531f4b43a114880370000299347d1f0e84560053268fa5a1d0ac45700002bf347d2d0de4560000299447d2d0e83b60053268fa3c1d08a1a7
  | 7, 13 => 0xaa53269127d2d0e84580053269087d2d08a217a64d23efa5a1d08a3b8a64d1f4b45729ce84580000299345a1d08a046a64d25d127d2d0e8458a64d1f4b4571d08a3b80053288fa5a1d0de457a64d1f4b43a1bc8a43800532691f7d1d08a1a7a64d1f4b43a114881a8005327d347d2d0e8457004d1f4b43a114820070053268b4569d08a0670053268fa5a2b48a217a64d1f4b4539d08a0080053268fa571d08a1a700532691f7d2d0e83b7005529934842d0e8457b3d3268fa5a1d08a4180000268b43a1140c006a64d1f4b43a1147a1a80000268fa5a11442006a64d1f4b43a114760080053268fa5a2b8e83b700532692e842d0e84570059e99345a1d08a067a64d1f4d05a29ce84580059e99347d2d08a2170053268b4571d0ae4570053268fa3a11434007b5d3268fa5a2b4e8458
  | 7, 14 => 0x298fa5a114420360053288fa73ad0e8457a64d1f4e75a1d08a4380000299085a1d0ce4560000299345a23ce8456004d1f4b43a11476007b3d3268fa5a29ce84580053268fa569d08a1a70053268fa5a1d0e4457a64d1f4b43a19c8a008b3d3268fa5a1d08a3b80053269085a1d0a24570000268fa3a1143400600002990c7d2d0e84560053268fa5a2b4e83b70000299345a1d0763260053268fa3a1448a4170053268fa5c2d08a2170053268b4569d0ae457005ae98fa5a1d08a0370059e99347d1d08a1a70000268fa5a1d076006a64d1f4d05a1d0ce4580053268fd7d2d08a217a64d1f4d05a1d0de4580053268fa5a1d0762f70000268b43a15c8a006005326908822d0e84570059e99347d2d0e83b7a64d23efa5a29ce84580053268fa5a1d0e24570059e99345a1d0ae457
  | 7, 15 => 0xb5d3268fa5a1d08a3d80000298b43a15c8a0360053268fa5a1d094457a64d1f4e75a1d08a008a64d25cfa5a1d08a218000029944842d0e8456a64d210fa5a29ce84580000299347d340e84160000298fa5a1d0d84560055298fa5a1d0ce457a64d1f4f8682d0e8458a64d1f4e7682d0e84580053269085a1d08a217a64d23efa5a1d0ce458afd3268fa5a1d08a41800002993483ad0e8456a64d1f4b456a9ce8458a64d23efa5a1d0de45800531f4b43a11482037aa53268fa5a1d0a24580053269087d1d08a1a7a64d1f4b4571d0ce458a64d1f4b4569d08a3b80057e99345a1d08a067004d1f4b4539d08a0070000298fa5a1d0763660053269087d2d0e83b70000298b43a1140c036a64d25cfa5a1d0a2458
  | 8, 0 => 0xa64d1f4b4539d08af4c9a3e96874228edc014c9a3e8e8450d300299347d2d0e83b60053268b43a15c8ad4c9a3e9687422905c014c9a2d0e84503300299347d2d08a216b5d3268fa5a1d08af4c9a3e9687422911e99347d2d0e8450d3d3268fa5a1d08a3d7afd3268fa5a1d08ae00a63e968742280da9934843e9687422bd3268fa5a2b4e8457004d1f4b43a11400d67a64d1f4b43a115e99348fbe9687422bd3268fa5a2b8e8457a64d1f4b43a11400e00a64d1f4b43a115a99347d341687422b80299447d2d0e8456a64d1f4b43a11486f4c9a3e9687422885c014c7d2d0e86722b53268fa5a1d0a2457aa53268fa5a1d08af4c9a449f4b43a115e9934973e9687422b8029934842d0e8456
  | 8, 1 => 0x14c9a3e9ceb43a115e99347d2d0e86722bd3268fa5a1d0de457
  | 9, 0 => 0x299347d2d0e8456
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x9484dad54ad4c624496bb9e0
  | 3, 0 => 0xf916f0a0e3403652dc5a34edd96c6571d6445bdcd61cd9bfd231ebadccb90779ca765019bf53c835bdbe18ebbb6c370fb96e6fd6b8c94c7db1e462c4b167ef76afb84311ae330c56ad679248a7a503fca4fff391a2a71bfe9b8d94e290aba5ba8e83ee8989e20440803a9c887e8d42367ce629ca7a48d36577a59a1c776fd9ce75fb0028735ad5676cc92fba62b02d975f903dcf5e82a1f4588630b2565cb44254ac59235170d70b4df491ec482335de395ceeb23917d47d368789fb35b866ff3277a72330e7df9730ba51222f1351872e6669ae2e4c17f2219d97681c9cce161af10a681a48806512cca1e80f4b73860bf59f73099cd64a039ed31d027f1b4e
  | 3, 1 => 0xfc054e10
  | 4, 0 => 0x50250c5d4ffe3b8b4f28befe4e3ae9564e0718654b35429e481028dd4770c70b43315a6941fb45713f9632533f43b4a53dce1dfd3cbd388f3c295d7a3bf6b9e438894ae13854941537c293a937bbb70d36487d7735b78f5e33aef0af30c461cb2f6fb9342f0865e42d936dcd2cd9bcc72c7ba24b2b5c239b2b41136b2ae1aca128b87a9f26f7ac1026f09ece26ca9b5422fe55a0222097b1214d4644211c873b20c1a0591e4a876d1dce91f11ac6838e1a7721ff191f9b0b179b5df3176afdfa174f5ce5142ace9d140e678813d3b12913629a9112bad07a101518bf0fba93fa0fb23f670d6791b40d46cf390cc971960577ac3d01c26e6e017e3b55006175b1
  | 4, 1 => 0x99a5b32b97369ecc939311d591bb390490f9439e903fc1da8f76842f8d0e558c8c1bd3428953b30d88cdefbd8870abf8882c85c285c0e80a84b0767783be429b8055de227fef05c17f3f22647e6804887dda500d7ce629ca799153977917cf8877fe50367767f9f3774bb3fa76156b1a75c8023d74deaf2a6f56213a6f3784bf6beff7296ba9dc436b7807906a42064f6a207e6069ce2712690f763568b0770064f3bdeb63bbb3cf62e8b72161251ec45e228abe5d05e9d75ce7fca55b4030e25ad9ca2459683c02591e88df588d3fdf5889195b57f9ca8a57a9af395788bbf357647a6756e2be6155f049c75421ce9a536a806852afe486505f7601504f09e5
  | 4, 2 => 0xed283835eb4b855beb02515ae9d32857e97be6d7e965b81ee7d0c691e424819ae3c8c397e35f067de0d9ee12df4cb397de20b12edd1c74addcea4b65dc9f7da5dc62b582dc5a34edd922adb6d8e088f2d847abead78b607dd77937f5d7662fb9d747549ad65d8ae9d5cd7447d3a74ebad2ef85a9ce7ca6e3cce8682fcb0d2827ca27dd65c82ab1dac4f5ad91c4d639a2c467c90ec3c9378bc1b528f5c18d8b44c188eb36bfd8dec8bf1fdeacbdf12ad3bbb12b98bae47d39ba958340b93f3f79b7f30aedb7b4a267b7172686b3e7b2d2b3b7e03faf119762ac197a2ba7587d49a24e634ba23af1f4a10277469fccea2a9eb7bfc89d9e572f9c4a5b7e9a70a547
  | 4, 3 => 0xf9fcab20f896e4b5f66b046ff6623ee2f4dcb744f4395891f32ab7abf1f4b211f1d7108cf08efe10efde3cc5efb4b3dbef38faa7ee2d1a97ed4108c6
  | 5, 0 => 0x1ea2c57d1e6be7a01dfb9aef1dca0f301dc521001da568f51c9af4c01c2dfe4b1a87097d1a8160cc1a77a84d1a5307b51a37f9f21952acf31947cb9d1919763a1892f12c17f72c8817d9ad441730f37c16cb635616a41e3e166819a31645ff5915f7056014d0b5951477449613162487130d878f127310dc12218622120eef0f1203c10e116aa2eb1028e42b0e4ec2a20e46ea470dbe47c00d848a9f0d5294080cefc27c0b01763c0afeea4e0a8f57590a0528dd08d01c06081e0e36077afc4b07335b540687242e065533e405e5319f04bc652a0475556d0443e482032d2d2d02d96a8f02cb364c024d30ea021e4a4a00c846e100a5b976005eacb00011b8a5
  | 5, 1 => 0x39df7e173966ad6f39376b0438df569138b6b9ec384bcd85383b2af13800ffc537d21925369ebc5436509256362d58a235d3ca3835d07dab351d0cde34842fd634420b1232daba1532c7b1d932abd37532a8d6ba3280dfc83280082731fdb8f631ee5e6f31acea9c30d52f9730a244a430776978305f267230512465304572e12fe998672fd9d3a72eef6f782dfee5512dcff4222db6e62a2da2f2ad2d8884a12d39d2452cebf8692ce3f1af2cc3552d2b7765352a43bcd02a3ae72f292508cb2918196f28772cfa2849ea4f27f2470c278048482654716f25945bdd24010972231bf12e2304d2ae218cb042209062e32038d7e71f7ccd0e1efa161c1eae192e
  | 5, 2 => 0x57b339aa577c0d5f570bf8bc56f388e7568d5e3b568be389564e5787563b677855dfa2f9555e2d4054d7259954d368a153bb84745381a17c52c023f2528740f1522b8eae50e633d0508f1c17503e39644fded7424f2516d34e8c39cb4e67814b4d3892ac4c41cd584bf137c74bf0b5604bdf4d634bb08cc74b60e6f34b25e3ea4b1c2bb948e93a0148a114b647542f974746db98451c309244c73a3e449677cd43253afd42dfa6c141beef35409d51e93f72a7cc3f54f6d93ef7cbc13ec0889d3eba625c3eb498e83e9aac7a3e96abb63e85136b3e750c103de01d333d7c52bb3d11a4563ceb6fd53ce7598b3c70f8db3c5a5c043ba1c3493a8889b73a4b2c75
  | 5, 3 => 0x7ccf56837c5976f17b8a572a7b5b2e4979fc488b79c97fcf791e936178cd94b2789ab8f87890cc8f76596e3b75c0e71875acbb9a72b46afe72910c46724c273971597148709e43ff7071a3be7066a2236ffe29346ff7c0b56fd565c76f8a21076f0f0c026edb72966ec41cb16e9536116e1c529a6d8fcbd26d2287ae6c69165e6c590fe26c4f29826a7c9ece6a186595698c55496926705768e1c91b68c913d46872550c685757dc66f5e40a65f941bc64ff23f062a29ec862048d336123c49e60d2fc0c603ca696602bd9485f27385e5f2181945d53629d5d1eeaa25c8725695c06f5d55bfe70375a105ed6599f7517599429a7585d6db757e841a857c41a2b
  | 5, 4 => 0x95668f5094b4b9e8949d6dea9495fe0c94934f8494621104944927ea93ff1795932415c992991b7c929055ef9242999891deb4519186f48a914b347d90d44e0390c046738fefb52f8faf0abf8f58ceb88ee8af4c8e8ca7c78e89947f8e7a674f8dda8e8d8d2bc86e8cbf4b388c71c8a08b5520908b286f758a50e3e788cfa6b588bdb455885cbf0f883dfbc087c4bd9f875b86d58738e54086e9554b86a232c586432ec18633b97f85cd395f85ccb5358593cf2b8572fccc84f4fe8b84576f388419fcbf83e6410582ab250c82592e30825220ee82502e9b81d56f1481a4591680c0f69e800ee6d67fd79e467f4d06407f4432ed7dd6d6fe7d931ca87d8219d1
  | 5, 5 => 0xb7ccfabcb65ac28ab6194307b555184ab52a5937b504a47eb4c9be22b4143f78b368ee64b2444081b1ce77c3b0993350afb92123ad19b686acb37a6bac678af7ac261c0fabd7a48babc0f821ab3240f7aa932109aa5d380ca87cf0b4a83c3ad9a7eb96efa7e49f97a68bf81aa687ae2ea684e8b3a63a44c5a59e8f82a54f69d9a34a853ea33c3a55a33549f2a2ad3070a17321b0a0ff37849fe88a209f8191189ebed8989e9a4a169e3b705c9e2978e79d5fdaa99d4065189cbc5ea89b8038919af7b4739aedee8a9aa536c59a16153a99f98366994ea1aa98f836ab98f0133f98ebf2c79849bf4897c6b54497c0c5f997b5ea4597369ecc961414e795d41611
  | 5, 6 => 0xd950aebfd922adb6d847abead802257fd7f934c8d7e161b5d7435c28d65f0fd1d5e16eb4d4d97098d47951a8d33edeedd23dad21d2048629d181f355d0e7a9b8cffd656ecf1fae65cd39cc7ecc903856cbe3276ccadfe5f5caa39e65ca96fdd9ca6bdea2ca1ab5ccc99c6005c99aae35c9042f1fc900c977c8a9b958c8a672c0c88bf2d1c843fb93c7517949c6d989b0c6735198c598a912c5832191c57772a8c46cb434c42a7e49c4216f3fc400b3e0c3e83aabc3927e66c2e24b4bc2ce17b7c270e3f8c23acb64c22b3399c2147db5c0e87212c055400bbfbb1cdabf49be3fbecb23bebc9ed84dbc8af5fabc22c482b9ee2575b9971952b9840cdeb84bc27d
  | 5, 7 => 0xf656c9b1f64b86b9f604fbd3f5e8eed5f5361225f4dd9302f4b6513cf475c3d6f3a6ab5bf330fdf4f32ab7abf29820ecf2693a4cf2442526f21e60d4f160ee78f1229d1ff0905d34eefec56ced9cf056eccc5f12eca6b58eec8d8d0eec0c901eebf70df8ea65dbc4e94c9b9ee947fb99e8efea9ce86fd7ace7debfa2e7b06203e7265b4ee7102254e5c95dc1e580ea57e5369af4e4e0e74ce4b1d1dce49e3bc8e2c00334e1d415efe1966017e18c8aace16a048ae0ef5db3e0ecfa63e0279a0be011f897e00bf31ddfabf189df1fc4bbdea471c3dd6c4e47dcaa64e6dc29b023dbe5e8dedb40df1ddabc105fdab2b413da914047da7bd2afda547191d9eb7f1b
  | 5, 8 => 0xffe55d8affa5ba1eff5e5b65ff32a320fef24f5dfe8ae737fe007c0ffdfde051fdf200a5fc9c6437fc95f952fb816eabfaf50458fa53fd9dfa048867f9f4b090f95c7069f8fe0bf6f8c0640af8bd5940f8977fa0f89148d6f7c3889cf77a97b9f7689eaff6f2bf1d
  | 6, 0 => 0xcf2a1c20cea8c2b0cce72000cc051cd0ca3e60d0c98d3a40c9035d90c5f94740c1e4dd70beff36e0b1aa3430b1a982a0b196eea0b1950ec0b0989a30aebbca30ad3b7dc0a25dc0b0930e2ee09235af209061b0408e0292f089df7040863f9f2082baa270814fc8b07fab3ed07e615eb07cf4ed2076594e606cda1a606632cf505e2dbdb05ddf44b05c6d66005b33b0805b085c2058749170569136e0535fc0404f78d8b04a2559a0457500a03f93cf503f690ff03f136ad03dfcb3203dbd6ef03589a1d03258c9e02dd3523026c17fb0261feb0022758c901e65d4301cb73f10192e635013522f60128615e00f19abc00ef91d600973db8006e67ec005fd9cd
  | 6, 1 => 0x1be1da371bc8c09b1b9c5daf1b479f301b1c9efa1a7a4edd19d4613919ac9e8919a350f71992ca6e1980c836197d1c88192fbc3c18d7da921873e7d1183426f017e3589617e0ddbc179f72d517672c4b1725ec2316aa67bb16a41e3e164b6b7c1620066115bbd5a01529b9b214dc793f14db37041469e087142f8ed914178d8a13f91d9513eb901613d64d6213bef29b1393dc1f134661a21345c4c4132b9cd1131a5fa912d5c3fc12bd127612a582fb124d739c11c0e87d11499449110cf5de10f0573910efb72f103c649a101d85680fd07ca40fcb5c920fafd2800efdd4db0eb4fe9a0e6faec80e4834460dfb5d6f0dcf4e740da0186e0d9441a70d261446
  | 6, 2 => 0x2c06f4872bca6a972af97adc2af6eb092ae0e7e92a4ae4802a02aa35298afc4a2988d8d9297bf833296bae0129693fd328ece64028a92b592827753d27d33a24279534732746e8ae2737661826a76a7926684d9d2619166f26039d8a24ce553f24cd19b0248e55d22477d80624702f172465ad4e2436415f2404e50523acffe623a57db323a1c3c122d081bf21a5dd49219fdb102120795b211c75882104dcf320b71d0f209062e31fdec1451fce36541f6dd8fe1f6120281f608eba1f47fd2c1eeffa161eca86b21ec053671e96d5371e32a2e71e10b5ed1defc2231ddf3f551d7c370f1d58dbac1cd591181c5b83681c2779531c10eff91c06eba51c057d78
  | 6, 3 => 0x38f0f5a238df569138c0463738a6d3e13869fcd237fdd0a737e0ca633798b82637933d1c37816a8d372cd7c43722d894371fc903371ca1ca36f188cb36b07a563650798336250ec63610f011360d3e8235a4b329358475043570a776355cfd72351a09d434912ba2348c050e34842fd63450980c3423507a34157b2c33dd390333a104e0335ab6e8333ff5b033306172331f680e32cdadc732ade16032ab1a6532286e353227235a31e4e26331bcc5b6313669903103677c30fa06a4309454a33077654d306bb82c304f70232fecbfb72fc53c282fad67562fa4b0402f6493de2edddbd72e3183502e1eb4f82d8a69db2d7d57882cab1b4c2c35db272c323805
  | 6, 4 => 0x4515560044e0354d44d8a7e544a704dc445b2e2844461cc2440f546143f3123d43d4a6054350fd5043105afb42f3b3a242a92285427dc49d4252f36c4240157e4203c26c41f5161441acc8ea41942f774190968c4157661b41167e7a410f359940cefb3740a3737c406b500c403c5e6f40015e8f3fc092db3fb4fe123f3246143eef6f5c3e65db9a3e35d47a3e25028b3e0b824e3dfa88253de62af63ddcfa3b3d4ddaf83d35980f3d29f6e13d265ccf3d06b16f3cf974253cc3cc353cb99de83c84de363c50dfd33c4e7c833bf6770b3b8f2d873b8bca263b7a2d8b3ae41dea3ac63aec3aa3dc023a81d3ee3a34a1de39a9d5643912e53a38fe3da238fc15a0
  | 6, 5 => 0x522c0d9c520c55ac51e88d2151db329b51a66fc6519dbfaa519129ca5170cc5851192f245101396350b30cc85096c0ce5029136d4fe676bc4f9be46c4f5cb1274f3e7ae34f3e37284ed989ab4ed136bf4ea3172f4e8c39cb4e8659744e56d1054e29b3624e07bef34e00eeed4defeceb4db811ca4d7b33564d6084af4cb892a84c7aacfd4bddc6264ae737774aac656f4a786c624a6873094a10e5ee49fbd28849debd9f4965f41b495ae3394919dbcd48cd98be48cc34d448799875487095a84864ce93483afb2d480837ae47ef0f2e47cbab3c47a9761e478ea18247589018474dd44f47015a3846fc92c146fb9a4d45f89c6445d76e9f457df9fd4571f63c
  | 6, 6 => 0x637f905662c800ce62b688e2625215e161e72fee61641414615c6b406103a66860d5e6d8609ff67860716d2460573a726046127b5f9ad3e15e0aaa335dd90e555dd8a6965da50ad95d5193ba5d3477fc5c53bc255bd6847a5bbbcc185b17984c5b0e3e765afcbcb95a843a7f5a78063d5a61faaa5a37a35a5a184ae459e054f2599f9b26599e3c5e58ddd32058cb861058c25f455886e5b95809c6bb58089ee657af1f4756b572ab567a78aa56790f3956714326565ca2705656867855f11f8b55d1bd6055667f24553f55325525e6805500cf0c54a271ad54683441545b0d21545377b45450d82454140ec853f0c1f053e625ba53c0d21552dc19d952b18424
  | 6, 7 => 0x738d84d172e0a22a71ab6261717b457f714d07a77126564e7124242d7105490e70fb0d3f70ee8a5e70d1496170cd249070a1bf7570297664701d56c26fd8c6b66fce9b0d6f9c2f1a6f8e3b476f6477c16e995dd86e6a9b206e4558436e2ba6be6e2ba2c46e1671a36d9c21516d68ce2f6d42aa036cfc7d2c6cf149646c6f35e26c65efdf6b2dda066a710d1e6a6b45526a260df769ecaad169e04f8e69778de269721b58696cdfbc69520450694832e6690624ee689554556850e1d66822428b67f5facf67b3cd3367b061bf6788627e670285ee66fdddd366d66f3666227c9765fa7aca65df095165cbe48165a7d4a464c696df640d44f863b4dd9563945188
  | 6, 8 => 0x80f8da138062cbb8804c83348049f429801e6dc8800d1fec7fef97987fea3a527fe6193d7fc101df7f60beeb7f3ba4f97f1cd98a7e6c92427e6654ce7e3b9bc57e376e2e7dece6a97dd0b44b7dbcd7a47d1cfaf17cf4953c7cdddf587cce05f77c8ac20b7c7e2c277bc4dbf17b9cfd4a7b92ddd77b0b92bc7aeebbf77ae73ff17acc6c067a987efe7a8e20017a697dcf7a5b3f197a2a131b79feae00799a6554799317e37976207c794abb61792e8d66790fbf6b7824491377c2f800772578e176f6b46d76c51b1076a83fd9765d721976331a3576262329757ec5cc754ad01474c89ae874bc354874769c387425b63274100ae073d5da2073c8c06773c7bdb6
  | 6, 9 => 0x907e8efe903ea1438fb1dd268fa0dba28f87e16c8f58ceb88f4e2b388e9aabb88e7c2e088e313a2e8e0738a18de18a478dd1efbd8d616bc18cef02828ce8ac1f8ce0f0088cbb56ad8c6643f98c03af548bdbfdb78bd8eb988ba6f5018b9505008b6958a38b280b188afe31798aa5ccb08a6d83018a50f19889ea95d7896bb7ec893f738688ed6c0088d9702088d6b61c883aa72b87297e05870a8c4f86fe201d86fe18ea86a6ea95867d0ad28639ccce8581a7e8854f56b7850550de84d092498479052e83f26feb839648a3838df20e83555474833f36598323ac9283235770828b43ba8261fb0482357936820c7b4c81b5f38f81870cef816affb581245c84
  | 6, 10 => 0xa0df1abea0cbdbffa09ff114a09b1e2ea08a9bd7a07b1718a03c2798a009b3899f98fcdc9f91894f9f85cc689f5ae0bb9ec0f80b9e95b5219df37c689dc635479dba34279da2e60f9d8f00859d4eae989d42bac59ca5ecd09c6490179c3d9a3a9c18d5189c111f8f9b65ac3c9b0403ea9ab8bf189a717b0b9a5466e39a17e40699fc2e9a99f31c0499cd47fa9982a842994fc3c698db68a198880c699848dbab98412d9597f0eb5097d27afb97a0ae5e974ec02b96eae9c19675596895efd4ff95ea0bd79561ddb4944caaf69418e04593ff1795937d26d4935757c892ef04f992ac404592aa0ee292722f3e9247e261920aa966919f452f912d41ef90feccae
  | 6, 11 => 0xb0164cf1b007db75aff5416bafae3586af7b4d45af3f2579ae700cfeae348ea9ade240dead94c4fdad01a6b3acc05f12ac78c4eeac5e96c5ac5661bfac217005abade0a2ab4b0f16ab405962aaddede4aadc9a26aad7e4fcaaa37612aa8698f3aa57dd39a9d90b82a95ea4a4a94690a5a8e3bce7a8826c51a7b87bf5a71ee517a6c26913a6678b6ea663b2c3a62ebbe6a62cba24a5d67233a58c2907a58bef80a586a749a5605343a5564258a52f3d67a52cf6d3a526a018a51fcb14a50191b8a4ae6e60a4924b63a4587913a41f9309a40296d6a3fffde3a3e1ebafa3d3f150a3cb97daa3b49386a3b2d007a34a217fa2f17dffa2bb49c8a2589be8a1bd68b1
  | 6, 12 => 0xbea55169be8ffddbbe65e705be64f575bdedac7cbdd6db36bd95dcfabd9497efbd1f9ec2bd08e7dfbcc7343abc8b9310bb8047dabb474ac1bb37fc3dbacfe0a6bac2c8f2ba3e0a0dba24fe61ba22d37fb9a3c439b9675116b955173bb94eacd8b8a611b2b8906660b8741b1bb8481936b83af423b8367ebdb8159d5fb7fe5bb6b7fdaf35b7e72324b7d9669cb7bfa4fbb71e17b2b67c4509b6527922b5f8160fb5e06893b57ede25b579d88bb4f87a75b4cb4bb2b4c34125b4c10839b3fb3723b3f428aab3d43e5cb386bae3b31bd70fb2cb1cd7b2570198b21c7cd1b1e3ad49b1d70950b14c674cb137b704b12045a8b0ce5d76b0c5d2afb0ab9862b01f5d24
  | 6, 13 => 0xcbe69489cbd325decb474503cb3f3e49cb3e3a08ca0a668bca012436c9c595dec9c4c0c4c9b63b70c9b0064cc98f6592c98d6eb3c9718f97c94bd3c4c94ace5dc92b2c81c8f1181ec8e0edd1c89ab19fc8747cd4c7f47091c7dad118c7abcf0dc777c626c7434143c72c5f6fc6fb6940c69491c4c663d2f6c65e23d9c63d560dc632aeeec62ad7fcc5a31643c50887bcc5069a1dc49fa115c448cd9ec3d7a835c3d3d72cc382b509c381ef72c3427f82c318b39bc29a6f86c2766f13c257662ac2391aa8c2287f8ac2107e03c1d6491cc1457a17c14326e6c0d5c66dc0b5a084c0ae9342c0918778c03f004dc02e2f2dc0161422bfe2c8a3bf0da657bed83e9d
  | 6, 14 => 0xd95426c7d9122725d901a919d8f83af6d8a6790fd86e9fbdd81efbf9d80d7f7cd80578c2d7994845d748651bd727f54cd71cc17ed7008f20d6f28abed6b96933d696778bd6782dabd663dcf7d6586684d63f3376d5c3b0b6d5a20b97d594c47cd560ec18d55dcaabd4c11583d475efd0d42f16d2d40222c4d4003032d3b44275d2e6d0cbd2b249f7d25b6fafd242fe18d2367117d2324872d20d5d5bd14775ced1226938d0d6a16bd0d4a8b7d0d323a9d0b28403d093832fd052e516cfd4633ecfa17230cf6700c0cf64d049ce7df116ce44e501ce0bb490cdf28e66cdcd181ccd9b63accd5cc948cd57c1f1cd50c2f7cd145f85ccb5ad04cc81d54dcc6f5baf
  | 6, 15 => 0xe53b342ee517510ee4ffbcebe4592e0ae43585eee40627e8e4041e7be3e82936e3c12c9ae3afc03fe37dfb2fe35cb204e3517978e2d8542fe1cb8e48e149b5dfe13d89d9e1359bb9e12e3755e1179ba9e1098113e0f5514be0c85d3de0b47fbae09919a9e08a51c8e078517de0736456e05680abdffd35aadf81101fdf774c3bdf3479f0df2ca466def6fa4cde46e0b8de33bfe9de251acdde1d8c3ddde42d60dda266dbdd78be7cdd7273a6dd71bf82dd61f600dd03de7adcbdcce3dc18ccf0dc02acaedbed7a59db705a1bdb3e1e4ddb1f7415db0b1f7adadec212dab8c8dfdaaca945da502de1da462eb1da3ff7e7da2194dbd9d724bfd9cff01dd9774360
  | 6, 16 => 0xf496a871f48836f5f46a8364f4652b14f43feab7f410675df39b0d86f3283764f3263076f2f950c4f2b4ea29f2795357f200790bf1c560b8f111c9a7f0b4ae4ef0a0b2d5f09bf170f04fa821f046e375f0424fcfeff976bdefe7fed1ef6099b5ef38c5c9eecaf932edf06ffcedda1ccdeda41bb8ed8d54cfed753518ed1e1b25ec8d0f9cec44aa8dec208c81ec1103cceb532de0eb329c55eaba50d8ea8d5ccaea712a6cea5d8057ea1d6a75ea018d57e9ff2e12e9dbe96fe99f3928e91c64cce912a6e3e90ccc5ee8ef935de8805963e86c5450e820cd58e7d34ac0e7ada33ee7998ff4e763b7cbe74a2ce4e73dbe09e65c0ee2e5c30822e5aae86be56cb388
  | 6, 17 => 0xffee71ddffdac3d2ff90caefff78be41ff0b6f57fefb11b2fedcd850fed0a1d0feb1b25ffeac075efe58ff9dfe4bb3f2fe330e82fe2d9a82fdf69529fddea681fd9b5c5afbead05dfb3f77eefb3ce16cfadff533fac0bff4f9b26113f99cf27cf99c7b03f98b26cef98b0e1cf96e0bdcf8af9ec7f8a97ed6f7e07f32f7988734f775732df73e432ff727ff4df6e1bab1f6ceb03af663c26af65f5225f65657acf5b81284f56f4076f4d61ff7
  | 7, 0 => 0x1e3fc8e51d58dbac1cde17d61c12831d1bf7f1e21becc0371a7c70b31a6b05381958b2d5191b7f5118aac5881849d7ce17c05cfc178776f2174ea76a171c776f16eb13d3163ab41f156645fd12609f4512360a7010f6e46e10282c820db883b80db847da0d7d05c90cea8c2b0cc9132a0cb1eec40c81c7c80c434c8a0beff0520aed60eb0ad62e180ac13c790ab6396709f5af5509eba8e909b3716a093b49350937b64a090c0f5d088756960821331807b48edf07158e6e06e50abd05ebd3bb05b729a605afc64a04a96d340491617104709dac042f55be040a53c503e8953603a6852c01ac8fa00141c2b001280e760104ad0d01020a1d008eba5e0056e66b
  | 7, 1 => 0x41acc8ea40224bd43fe97c4c3f3082453ea722323e8919143e7c8fa63d06800d3cf5529c3cbc83143c7019f23c58fc073ba9e1f03b9a94003afb691d3ac17b653abf05ab3a30b7b93a00d95539b6a571386d9ac837425715368097843647c7fc3625489135d393ba3574e8dd353e2d0534ee8ca134dcff58343e2ced335c115b31f8dfb0319e7a92311a66d330fc7bd8302f18232eb5c87e2e7f6e5f2e2aacdb2e1261362d0c08202c74c4042a28764f29ba5d0b29484c7c2722cf97263b0c8625f2bf5c2514142e24896f1a246c42742436415f243372ec23d7fa8221a5dd49214c767f2122ff8220a86af42039ae761f8ff8821f1475f01eb2f2ff1ea03691
  | 7, 2 => 0x5fe61d3f5fd4c7fb5ee332705e8c0cd95dd90e555d49c4315c436b1b5bbea6555b6b6f535abf8a8559872bac5962a766595f16c458d6cbf8583802f058213356581bd09256da813256bd4d09567b84f356403818562aff89561fa86f559bad55547164fc5423a42853c0d21553997b825375de3b52e6b2555232bfb651ed2af251aec4a14e7303634e6c04694e3a33db4db811ca4daee9104da7dbd04ccedd604c3ebeca4c2fed2f4b6d5cab4b5af8dd4b348d234b1c65a84b1297a94a68730949eb4b8f4989c3ca482acd6447fad40747813ac9474f72d946e5a4d746b4b00045e10107450f15de44fdd42c449d30e44447f7c743419eb142c1152d41bf771d
  | 7, 3 => 0x7eba7d517e9a5d557e8134d57e3b9bc57deab5bf7de9960d7da03c717d8dbff47cc614257c06405b7b8d84197aa5a4117a9a95b9796ee82179533ad47944ed9c776120de775d80b577591a967756055076d59e4f761f49607518c90174e8664e7436e218743044df73cff79773c7bdb673b1aa5e73175e02731703dd72e0a22a72b2d1b971b7293c7103404370c2dd60707f899a6fe7ff116f94ad556e7115256d8569f86c228baa6c17156e6bac2f7b6b6a21ed6a3365fd695fd36e6884e6c06877080a68585602683e388267e8fb64673508c566b23f7466492fe665fe4cd565add09265a35b0265a154ef6508b741630473f1629bae376232dd1b6029b4e6
  | 7, 4 => 0xa46d04a3a3075a92a2823518a256fadea1ca1fb1a0e527aca0c3c69ba03f01d5a031350d9f70d6819f3fe6059e7a80f09e07872c9d7427da9c2e81fe9c0ce1ee9b4da69b9ab7e86b984a496998412d9597f639bb97bc49bb97a4411897883921970bea0796b964d394f18ed4946acc3d93def0cf92ebdf1c92283750918844779157a60c90d9a2f6907c4435902ac0c48f0d77048ecc05088eaf83198e5984658e1a956b8d6a35b78d0b34e08ce8ac1f8c0196498bd17ad98b4ade7f8a96ebe08a52f7bc8a058e2889d21f7988b1f788889679bf8511d27184d09249808df82f8083ce42806c77e6805528a77ff819c27fa559967f979d3b7f7b2d547f2051fd
  | 7, 5 => 0xc0e3173fc0869bdbc07c9cabc01105f1bfde483ebf5115ecbf2a559fbf2629acbf184664be75c9f8bd9a9881bd36fd1abd2c3420bcc2c722bbe17c5ebbdddc35bb62b7f0bb4716acbb0b2ad5ba5a2c92b9a639f3b84e0795b8481936b81c7e45b6b7c596b6783ee4b611066eb4f87a75b3a1d059b396230fb28adb73b251ab02b218db7ab1be2490b19db863b164e8dbb14b19b7b0fd3e07b0fba376b08768a0b0523198b02c8afbafbb313dade49296adc9f32eac81effbac6aa044aaa41a4ba90c9712a8f9c89da8f4bc77a8bbecefa88ec410a8403367a7b87bf5a70f3987a66aec5da60d014aa5fbfdf8a58b7089a55ca196a53e7487a5373018a4d77dea
  | 7, 6 => 0xe1653936e0caf171e0b75327e03f54efdf25eba5dda2a0b1dd8a59efdd548ebadd1bbf32dc3ca53bdbb952f6dbb8c5bfdb51daa6dab445eeda00534fd9ca99d7d90fac03d8ed067ad8e2a030d84c33eed7d0b41dd7779662d71cc17ed7159ed7d5c00d42d52007abd4cb0d65d4467e2bd4171ac6d3526e40d29af0ebd1575763d08e5441cf4b522aced3533cce64a0a2cd1ec754cd16d53fcd077f0fcd012317ccddb328cca308e4cc3dfc9bcbe80b64cb83b47bc9c7367ec9812aa0c8e0705fc8cc09efc7c2f10ac759977cc6530356c59f10b7c50e53afc50149c7c4d58427c35f6ec7c31a16c8c2b7868cc26b113fc2391aa8c1fb7e4ac1beb4eec10a194b
  | 7, 7 => 0xffde5aaafde94769fdd566eafd73da1efd6575f1fc26d42efb6b35a9fa9161eefa65fcd3f8e98bd1f8173c9bf7efbe72f79f1c5af5b99c36f555df4df4a8c643f4a09787f482e046f46b0308f44342f4f43b8cbdf28ca2fef1eb9c87f1d4b8c4f1bd05b6f1389834f0ebedfcf0e9dc7ff080aa6ff035e9e0efe73ce2efae6d5aef6099b5ef31b315ef080ab6eeb75efeed70ee9bed21b191ec17e7e6ec0263feeaba50d8ea8d5ccaea28d24dea214fdae93d83fde8e6a9b5e84491fce7b3b0d8e78cedf4e787b612e73dbe09e693cc3ae5cc7ea1e55d104ae545f331e4d01f07e47dc86ce4381751e36c4e27e1d27f09e1ca784f
  | 8, 0 => 0xf9ac3c6fe8504a37e7198e47d602fc28d34e0128ced3533ccb83b47bc9161579bf97d118bc16aa8fbb62b7f0b2b9bc048de4549c8a52f7bc89a29808723c079771512b5261e632e35b1b94c1583802f055325c3849e74b6146ba5229404597113c7df9623ac17b6532b8f9d532802a4d2e31420125f2bf5c214c767f0f74c5d70e6e6cc10bb22d5205ebd3bb
  | 9, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xd922adb6b3b7e03fa5e1a89e9a70a5473280dfc8095130da
  | 4, 0 => 0x523deb985212802151e9f85b51ca99685150f8744f785d4f4f5e70584e4dcdaf4e3135fd4cacf62f4bf137c748b4d5ba4885f4e146cd75e345c31bab459d1fe8456b976a43d328f142f3d8993f21fedc3d11a4563a4b2c7538d1eb9036f39b58369ebc54351d0cde34842fd63280dfc83280082730b081db307769783038c4472a8908f027aec41726de32d326b269eb26866a5026474c5c25c04269243dd9a424342867219e12b71eda20021dde7b651dca0f301a58c7d814774496142f8ed913af0b1b131f5abb0faa93080ee0bbeb0ea9d7710d848a9f0d78766b0b5be2270afdcd7c0ab245090838c7a607e2e66906bfbe3e0578bb5f00dc7ee5000beda1
  | 4, 1 => 0xab132115a856e1a6a832c16fa54f69d9a3fa3ba0a3f79e8ea3d62e11a3a2447ca33018589fdbabac9dff73479d74f42f9c6cfb229c1f605b9b80389197d20c089650f0c39601cbc195668f5095459a4394dbf92f9495fe0c93ff1795901eb9c48f9054498ea6ee8a8e7b3ef08d33edc48d2d82728af23b4784f4fe8b83e73b027fa57e6e7fa17a3f7b0f16cf7a823db17a654e987a5b1f807691250e7342a02072a7b07c71ecd5276ff2b57c6e53e0196de5c4006d6169a168ad1b116872550c683eedfd6829c82c6695b08b6633badc658ba06c657fa69763c81d0b631febc36256c14d5dffc2e15c3c856c5b32b4815aab8cf557e91949579ee85454d368a1
  | 4, 2 => 0xfa2d0b25f82023c5f7c04915f74f6d02f53bb383f4de6aa3f4d95638f22b0af5f0a8d623efaf22d5eca6b58ee68bffb5e3daf96de2c00334e254721ee1ce7753e183e0dae0ecfa63e0b99354de53309ddda266dbdd9c9c84dd6c4e47da122cf4d9cb71e2d9553f23d7c4ff21d6f264f8d66dd153d242f765d2048629d0b4521fd0536a81cf24dea1cc05e28ecad5f655ca9759cfc950e78ec8845e76c6e11441c6b22da1c56afdd1c4f6c9cec41405e1c3b69bbac24d1c46c1ee30d3c105febdc05842e8bf958e51bf5e7df6bd7c1df5bb822cecbac4eae1bab19ba8ba01b4beb86d2004b59ab77eb4b5be0bb431f877b3a17459b0b103d0ad0ec852ab3240f7
  | 4, 3 => 0xffaf7fa6fe8ae737fdbb8712fd8f9134fc029c2afa53fd9d
  | 5, 0 => 0x9f68a16094310ae09235af208deb93c08afd49e08a902fe08704a72086c033f084163d208378afe08351961081c0e8d07e2a1cf07795ca70764881d06e92eec06cda1a606b51a840674a335065c8a6f060e903b05f4d00005ebd3bb05e2d77805afb2a605995e23053d8695053a984d0537f27f050637a504dc027c04c87e0f043d443a0433bc3f03e11b9103dfcb3203d5d87403ba572f03b863c603625ec003618c7b03524a90030aa05c0305caae03055b4302d3c98002c8faa502c738f3027e4cfd02707835025e14b202553c9b021574f901f8fbb101a9dfc201769d8f01597fd20156a1620128615e0100816000d296eb009f858a0093329e007989c7
  | 5, 1 => 0x14c33b221493ea5b146ffa0414404f1b142f8ed9142ac296140a466b13cea2241393dc1f1386bef013607510130ca23d12e170e712d6b4df12d6346912d5e70112b62dac12a2d31e1275ed1f126eda3d1240e4461209b3e711b476401195220611829fa31124b1be10a605ab1066a757101fbe381017402b100e0ab90fd845e60fafd2800f9c488c0f937a970f31f0260f02f6790efcf20c0ec93bed0ea823fd0e96b5830e331bb40de6cdbe0de532110dbee6a50da959960d3cb48c0d1a55770d14a0cd0ccaca3b0c9035d90c8972430c65f17b0c5e0d280c4ec7470c434c8a0c1285f00bb673030b5377fa0b32796c0aed60eb0a41105a0a3ada370a0f5c4b
  | 5, 2 => 0x1efb84781ede85d31ec123971ec053671e6163ba1e44d3251e3b5cdf1e3b43841e00cb081defc2231ddbe93d1d8e0bfa1d58dbac1d16ab151ccd34841cb3c0241c760cf91c5b83681c2498291bfdefd01bf88e241bc8c09b1bb9c5081ba09ecd1b9606e11b7a30051b5603b71b479f301b3042e31b135b071a7cf4051a6b05381a6564e01a61bf3a19e08ff019b7f60c19b2ee371967e108192b47431907fa6318dac40618714bb417e6d72a17c33a7c17a5bc3817486281172abf9017246dc91718ef4b16d596c416984b671664a5cd164d550a16266d01161fe146156ce44e155f836d1555a3fa150d987e150707d9150117e914fb53da14e696ce14d0e94e
  | 5, 3 => 0x2b0b6f0b2acf1f5b2ac705812aa59e7e2a8660c12a84e9c32a3d596529f46b0c29c1bc3c2997dc43297293bd293e08e7293049f8292a469328b28aa62897c89c288977e8285d2359283dd38027d3c21827a8b6572750db2f2709972226cfa0f626a19f27267696242656afd02649ec3f263b0c8626377875262e1b8125f2bf5c25dfb0b325a41f95252cb49224fa572824ca2053249a671223e5e09623b6f9f623a58f7d239a9156236c5eac23341f112306320b22e61bbf22dda7b4225dd96922406e532236afdc21a78bc82198e0d8211c7588210ae05a20cc7ff1209a9651206dad58203923ab200919f7200812641fef73df1f8ac60f1f06b94a1f01fd53
  | 5, 4 => 0x39446e67393232e439118f3238fe1ea43793d5be372e2a6836f3445136a30ecc36688c693637b19f35f0810c35deacbc35ce257a3593200d358d3759357bd8fe356457283533e65534aa58df348c050e34728b3c3467234334555f91344682c13435ad163400231533930aac3383d77b3330abc0332681413303087432ffa7853279419a31c334bf3197cfa430f40ab630560d292fe9f3272fa4b0402f8655ef2f8567a62f44667c2f214d172f08c2152eeb43b42e9175ba2e7211302e134c6e2dcc3eca2d841a5b2d58396a2d1889aa2cab1b4c2ca50d8b2be0de002bc837cc2bb4eca12baf28f02ba0b7742b81cdf72b81815c2b6cd1aa2b6b297b2b5a4278
  | 5, 5 => 0x44d3103a44ce9ad444a63ad8449d30e4448459f64470582a443a465f441756dd440f5461440b5fbf4405705e43ef570643ac8ede432692bf42f3931b42a5f55241ed81d5419ccc2a4193df0c4192236c41633ccc415ee89b40f065c640cc1892407a602d4004e3fc3fe5c18a3fbb83fe3fb580993fae71f23fa0f48e3f9fc5833f3c7b8d3f3bad2c3f0270193ec90d863e69b1523e3bd1303e0b824e3d93bf8d3d4003fe3d3c9f523d2323c43cf064843cadc5e13cabeda13c7df9623c4e7c833bf4d1813bf11fdb3bd281a53b95d08a3b5d57593acb6fa03a962e9b3a8df51e3a7de41e3a711a9c3a4a54d4399cc6033997c85a398b41ef3982334e39553623
  | 5, 6 => 0x520c55ac5206566c51de228d516a3aab512d5aa25128a15551192f2450d10e6b50cdae00509daae8509d35a3503ad8585026f1b15024b5c94fbd6cea4fb8630e4f06c9264f032d564e7ef67e4e07055c4dece2804de2523e4dc212b74db7c5f94db749d84cf9f3784cb892a84cae30394c97a2e34bb614914baa47104b9851004b488e834afb23a34ac7df374aba49ea4a9c6c124a85c8934a5fc2d449ed9d0e49d8773d4968da864965f41b492d99e249280a60491ab68648f8c2d448b8bcf9480837ae47ba306d476cd0434752896646e1472f46d8739d46992519469539fa45f86d5d45d2955e45cea5264576cc1c454a6a72453e2dc9450ad7a344dbf103
  | 5, 7 => 0x600c9d835ffa850b5fc26f9f5fb50d0c5f84423e5f753f9f5ed6a57f5eb724ac5e513e065e0b7cb35e08344f5dffc0195de7f5275d96b6f85d6e49475d08bbcb5ced2c2a5cc532215cbd45a85c9db54e5c7c4def5c3aedb95c36a3165c07b6c55bdc778c5b9611a95b7883bf5b6969655b4ba4fa5b427dc35b1101c65ac580655a85465f5a37c8e45a113b66594d8cb0587c4f0a5836114c581d5d7257c6d13757721ae8575ea598575daf6e57288bef5719052f56fa2ff256f301ee56c6863756bd4d09565ca270562aff8955bcccf7558e8d45558daa1f5525e6805501faef54dc8f0f5498aa2a547976dd538139fa5343bc3e5321cb355313f15352bba394
  | 5, 8 => 0x6e0475326d8569f86cd9918d6cbfb1696c65efdf6c31c47e6bb456776bb21f276b9cdff86b8d6daf6b320cfb6b04b0e36a423e0b69e0368269c4f42f699333c269847ff0697543c4696cdfbc68d9f88b68817bdf67e5bd6c66e34e606689f2ce6676c781666bf94e666290c9662614b7662461e56613c72965ef8af46595ea13656a838e6532e19b651ba539647e54e9646e2d086452efce6426997164151b0b64103aa463df556463c06a6b63a1858463334b85631a0808630f2b4e62fede4762e044ae62816362624386c862414e976234e7286232dd1b621aa5ed6218f08d61865da96162a0ec61542d7f613fb1566123129460da3d7f60bc3e91606397eb
  | 5, 9 => 0x7b17ed677acc6c067a69887e7a697dcf7a3af6c17a0d3b8a79ce38d1799a65547931493578e07509785114dc7840e1037824491377af44be77828b6d7779d537772769a1771f9fd676f1d4a9764da9a576331a3576074de375fe65ae75c2886175835630757a5f977561df85754db19274de1e9d74d8e5dd74af37fd74771c8b74726ea1742aed7074250c64740b79ec73c01b1d73346baf72e0a22a72b5c56d729d2fd6728ac33f72519740722f53217216495a71fc9e697103404370d34d1c70903ab5708fde3c7087f01c705995bd6fd8c6b66f9227ea6f12f2e46f0e62566ef11bc36ecee5956e890f6b6e7dde386e711d7c6e648ba26e621d666e148e6c
  | 5, 10 => 0x88f7c74c88ba8d2788a18360886e0f42886337c3880237f987de27e087c69dae87a0d80e8792a67f8753b33b8745cea786fe18ea865cef9e864a7d2a86498919862bb85485ea8b1085d6be2685b2603485999c5c8539cd3c8511d27184ea838c84d8b27f84c46446847799e983ce603983c4a0f583907fb5835022488313c6428213ec0b81ccaeea81a8ce7c819d1738816c360f815a04de8121c489805314b08049088f801e6dc8800208707ffed3427ff819c27fe381bb7fb24c317f30b51a7f21b2f37eb6c51d7e9a5d557e4c56147deb92bc7dcf54a77dc0033e7d647e787cf3e1ba7ca3922d7c9192d47c4818877befe98e7bbbba4b7b9cfd4a7b34acc7
  | 5, 11 => 0x93c4bc36938d52de935757c89344437092daab7b92bb569f92a1690092283750920aa96692038a0a920007b591d685c091a3276d918e2b4c9162b08f9157a60c91076d4590e90c5390e2412590ac7b7e90a44765909ac91b907e8efe90466aaf90466a058fdfb2578fdb674a8fadfff08f9d7d588f1669148ef79b1f8eaf83198e85ec048e5290238e1996d18e168c728de1e5188da1d42a8cc69d0a8c8da8518c797d058c6677a18bf052e78be40cbf8bd8eb988b966c818b91a8fa8b7d38e88b7518d58b2fd4608b0968838b014d278a96b3f28a8855718a6b517b8a3642fc8a0905ff8a0148808985ccdd8983ee7b8974b7b08969a65a8965b1b88904b576
  | 5, 12 => 0xa1686994a158afcba1249dcba0f400c0a061decba054610f9fcf69c19fbd1b129f91df3e9f8fa29a9f22f1699f16f34f9eea1c5f9eb7634c9e4ff5349d7c5f899ccdf5c99cc2126c9cc117aa9cb1d8069ca5ecd09be60d1f9bc98cd89bb5b0369b95fd339b5d838f9b588e829ad0a9e89ac12d469ab8bf189aae0be09a6dbfad9a6c753a9a376d6999e99e1f99e8489b99ce883499a150f5998f8317998cd7839964afec991fe9f598fd1b0d98ee7c2598e6e35e98db68a198606d3097e5a41b97a9243d977dfe8a976c63269749668f9721a33597184ba496b98cdd9626f6b1961fe90c95de47449595e12e94d0332f94a8b1cc949f6fac949f453e94336db0
  | 5, 13 => 0xabb8916eabb7af8daba84edfab96f9b3ab704444ab53fd74ab52b39aab33ebd2aaff969faac26ce5aabff278aa1274fba9af4fcfa96d4665a8f452a0a8f39f7fa8eed6c0a8e3bce7a8d308c3a8bf79e6a88ec410a88a14b9a860dcb2a8152a6ba7b2d744a79b81c3a7999426a78767bfa765e90ba7098d65a6f32cd4a6ebbb64a6e7dcf8a6d4e67da69ab271a66e62fba66aec5da5b64db8a54e9238a50c03e8a4b73cc9a430abfea42047a5a3e812c0a3e77701a3b28befa39cdfe4a351d710a345f389a303f142a2e6f9aaa2d66094a2cba1f3a2b4adcea2a481bda2539f2ea25375ffa22ef803a1fdc768a1f80747a1e93a4ea18c8ad5a188f54ca182e4bb
  | 5, 14 => 0xb8deb005b8d31501b8a611b2b889c0a0b879655fb8747454b8461348b83af423b830ee9bb818ee13b80e1ec1b7e285a9b79e078cb654fcbdb652f2f7b5f68e05b5cc3026b5acb291b51d5f56b4b0ceb2b44e9099b4396e0cb3b9576db35b4caab31fa436b2fc8da4b2bfe84ab29cb2f4b28adb73b25189edb22e1937b221f46db1ad4319b178678eb0feee99b0fba376b0ef2ee4b0cdc7c9b0b2f45bb049477bb02c8afbb0181d62afa1322caf7b4d45af1299f6af044069ae395c29adfc475cade752adadc70863adc46438adb4919fad740241ad451ba1ad3bee7dad32b268acd69acbacca232bacc1c661acb0526dac76dd5cac6666cbac11d357abdfd739
  | 5, 15 => 0xc6453b06c61d15edc6027535c596d938c5122be1c4e67688c49fcdb4c4273693c41d0aa8c3ff3c47c3fe267dc3f3b5dfc3d3d72cc3b2a385c35a0b56c32a6257c3203b6cc2e6ecd0c280e493c26b113fc2684265c24d1622c21c911bc1fb7e4ac1f333bec1c95121c1c1ca3bc1ba53b5c156aa35c132807bc0cdc92dc0aa4004c06f78dec001dfaebffa20d2bfd82a30bfc87d89bf5115ecbf25ecddbf1d35efbef7201cbef7063dbe7ead99be5c24a6be3ea207be164122bdedac7cbcf81410bce05c2ebc8b3725bc8209b8bbe17c5ebb0b2ad5bb0a2d47bb01f9ecbae82696bacc1a1bbabb001bba3d7a21b9f05581b9dfc409b9675116b9401edbb91adaf8
  | 5, 16 => 0xd2c3ec19d2a365c7d27d04cad19269e1d173609cd15dd1e6d1233bacd0fe9ae1d09b55b7d0625151d03ec281cf55af7acf2cd42acf2b77d9cef0c8adced45de8ced14d4eceb572f8ce82c274ce790315ce58b712ce09329ccde65a7dcdcdf404cd8e3c39cd6434a9cd60af82cd4c3639cc4d9cb0cc37e19acc1df121cbf3566ccb66d60acb54379ccb243fd2cae477e8cac59357caa8a99dca27f941c9ffef0ec9fc6c3ec9f4ea02c9df5c42c9bd25cac9bb2266c9b63b70c95a0a21c9527d40c9185f80c8d5645cc8c2ebc1c891005ac88ae018c854e04ac8264ce8c815de23c7ed16cec7ba4ed4c76b57c4c7399b54c6a19e12c68ff047c68f9603c678a474
  | 5, 17 => 0xe0417576e03c96dce03b65b1dffdfd16dfd28026dfc096e1dfb54dccdef16cd8dee79f84dee01a50dec8ed70dea59f1bde216112ddb14b3bdda266dbdd567f04dd18caf3dd03de7adcdeb253dcd0750cdc558901dc02acaedba59a37db6c4438db54002fdb5087e1db02fc5fdaddfa27dad79151daaeee5bdaaca945daa844aeda942e7dda177dd7d9ced2d6d9c986a8d9c31a49d9bf4d61d9b689e1d99b4be0d95b07bcd8c4fa57d8b8e33ed8a6790fd8548b27d8414343d771c134d6df022bd68d19b4d67c75e9d638a494d5bca1a0d5b126e3d5a257b0d590deebd5573ad3d526d69fd51b1ac3d4fbccb1d47e6b06d4735ff2d3d65d9cd367d88bd2c4c165
  | 5, 18 => 0xec11ffacec08e470eb9a0565eb8d8fe7eb8ce401eb8cc344eb803be4eb1ecdf2eb196b16eb156621ea8a4fe1ea6d4d34ea28d24dea11acbfea0870aae9f61752e9ad8248e949e879e82d7647e81a3aa8e7e3081be7a71d6ee79228b9e77fdfb4e779a7dfe7674772e75e5dcce75986f8e7319333e6998b05e68f33c3e6833fc7e653bd67e64b6753e5aae86be5a8c705e58d0de9e58ab7fbe56cb388e56572cfe4ff149ee47970fee40627e8e3f6c1afe3d22e18e3924c09e3634197e320c890e2e678dce28b2df6e24c1919e21ebe3ee217a187e203140ce202784de1e1c22ae1ba9cb2e1930722e1335fd2e123b63be107d1dce0a14ad8e09cac48e05680ab
  | 5, 19 => 0xfc40023afc26d42efb2b4920fa9629bcfa9161eefa65fcd3f9fd9afaf99ce410f960f567f9456f53f86aca22f862b13ef85e2712f81275c8f7fd51eff7fcdab0f7de747bf7ce7d42f7c2754cf79cccfaf73f8817f6f05820f6c613c3f67b81a6f6384cd4f5b81284f4a8c643f4a6a536f48644daf46226e5f45d7111f4264ed0f3d65ccdf3ccff61f3ae556ff371e616f369ec59f32586e1f3025321f2e6a5ebf2e3b7c3f2c43aa2f2989903f261c7e3f20ca634f1b272e3f049784cf03d7b4fef8705e3ef6099b5ef60459cef330a67ef31b315eed96aaeeecaf932eea0e29eee180f68ee035731edb9ac75edb0a27fed1cbb24ece8ecf4ece85135ec129b6b
  | 5, 20 => 0xff78be41ff5c3305fefb11b2feee837dfe9881b1fe854b35fe7c6445fe38011cfde7701dfde39ef0fcea946ffcb01ee1fc9e3bcbfc84d8b7fc582f3f
  | 6, 0 => 0x4d2141b04cfe72b04cdbab504afe4b804aa839e048e70de048e25260484b40d04724bb4045571be0451043a044853d1042f55be0424a86e03d5d0e003a6852c0392f793037409550370207c035533510330f66d0311f17802e63a9802e3ec3c02b5874c02aa9313028f9dde02881a89027e4cfd025bae9b02457d7502368de2023487f70233839d021e1db60212184201fd505e01d8595b01b4350b01b2db9e01a31082018c78df018b7e7b018a260f0185cfb1016384020158e1ee014be01d0140e1610124d7a60105df3901020a1d00feec3a00f7a9a100c860f600baed3700b0316e00913d690090f9b5007185ff0056e66b002a3a49001799f30001eb02
  | 6, 1 => 0xa1abcc70a065bde0a00b44409fb607c09e9fe7f09c0d33309b67ab809b3716a09b0a9f009a2cca60990262d09896ee509796dfd0976c754095dc97c0948d4cd09408ea508ff352608c66dac08aab0c808a82a720876d1900873b9890842902508424ed3083e01ea08383728082fc97b07fb9a9c07f1af4e07b48edf079368ae078e5c340731e4e1071f5e15071bb312071b18da070a6cbe0709d0ff06f85d7706ee0b8e06b1171f06afd24f06ac8d1206816b0e060a19b90605260d05fd564405f9266705f0c33205ebd3bb05eb56eb05bf5b3005bd8f0a05afd1980565a907056107c7054aa3af0549ada50520d4d104ee088504eb45bb04e5d38d04d35dc9
  | 6, 2 => 0xe1603c70e13d6500e0cd1b40e052df00dfe35140de9a7fb0db777ba0dad288a0d9245100d8a08ae0d869fed0d6488ee0d6462ac0d5d29190d5777e20d50aac00d44d5060d39f9930d34cef90ce6912d0cd227f40ccaca3b0cb9a6ae0caf63560c8d370e0c75b4920c71860f0c6fdb060c65a4f00c5f23500c4fa3300c4ec7470c4b554b0c434c8a0c4169d60c123fbb0beff0520beaae8d0bda74860bd9aeeb0bd951e40bcd98860bc48f380bb3239e0bb22d520bb17f5c0b87207c0b81931e0b799f820b564daf0b3d116a0b32796c0b011fa80aed60eb0ac13c790ab3c8f50a9c972f0a9034730a8d11180a8843090a86ce8d0a82d1d60a7fd3f90a65c289
  | 6, 3 => 0x135942961303f78213011bbc12fd485512fa44ee12f7fdb012de4a1812cac0ca12c1ecaf12b6fdab12a426b2127bb70b12732625124d8390123a194d120d89cb11f27b0911e4d40111c95acf11c07b6e11a9ee88119bc20311984e94114befb8114aee8611415002113e856a10ff542410fdd1e410f270fa10e9e34110cebe4410b7712610b10e8a10a605ab10a41f721077be43106d36231062cfd1106215c410400f99102ec2e010282c82100aea390fadcaff0f910bce0f8fafe50f825a1c0f76bc570f74c5d70f4b49f60f42dc3c0f201cf00f0c244b0ef7adf90ef267b60edc45240ec38ad70ec111fa0ea6f2060e9391530e853a9b0e6e6cc10e4c0a2a
  | 6, 4 => 0x1856b2ea183fd9fb182ab2d71829856b1825f8fc1820fedd1820631e181f601b1800af2f17fc821017ee552517d71a2317cf984e17b4545d17af58bf17a607fb179a46f21793fd59178776f2177c7747176d5e8a17660bf117534b911715b62916fb984116f51c4816eb13d316c82188169db5971697f710168da443167fa5511678e2b716398c3d162f3b5615ee766e15dc395f15d7f5b415ce338815bcc3e915bb15c015a5aca2159d5974156a651b1562aab71561b03e15420f061541b9bd153298d41499ec9614899877147ac95814717dc2146196bc1451c203144c53731425735b1415b48a140a466b13f5b72713d16c7913d164d4135b0c97135ad467
  | 6, 5 => 0x1e52e0181e3ece551e3d3ec41e3a2fb21e1413d71dfa70471df0ceec1dd753281dc880461db53e321dac575e1daa3da71d9acb7a1d9338871d8c30f21d6bc9511d4c16871d3901e21d31de2f1d2eef761d2cf7641d1e804d1ca6c5ec1ca6aeff1c7bfd381c760cf91c74d5fa1c6be7d91c3d3d711c3aecac1c151ab61c0b94261bfb2d171bd3e5da1bc433561bc3b8781bc19db41afef7801ad5d56f1acb68691ac46f8d1aaee2ce1a99481b1a6b05381a4464421a10ffc419ee1a4b19e02fb919d0a00219c55e8919acfa35197760661965b0de195b06281957bacd19571f0e1943c5471936157f192efd4d1911a87c18ec20ad18b2497818ae873b186996f0
  | 6, 6 => 0x249510c7249067f624896f1a247e8e89246c4274242da2d22405395923bc5fd223b6626a23a58f7d23a084ae2391f972238a4260237611432368d5c1235ee173232db0e0232a98f022fb150c22c080eb227eaebd2274b8712264e8f12256df242231d037222ea06c2226ed922204d98821ad802221a78bc82184384b216cd62c214c767f212df26921184b1e2102e85420a3d266209a9651207a0654205eeaa1205d6125204e4359202b2762200cedf9200a95c11ff99b6f1ff863d21fe6e0821fae12711f98d9e21f8fd2261f834cef1f821d081f7d95f71f79ad231f7230541ecca73a1eb2f2ff1ea8c4e61ea036911e9956211e9724831e72ff3a1e6d2f61
  | 6, 7 => 0x28d8593228c69e1528c5535328adc0682883486d287aa52a28409ec4283485df2827add2281b72e828112763280d34c727fd561827d4573727c314ba27b564ef2765e0e42720aecd270e9e1e26feff4a26eee6ef26c471cd26c2322826a8bee4269badcf26931a44267b80ca265e3e6a26519362263b0c8626371d0c2635b476262a8a592624683c261df54625f2bf5c25f180f925e4dfec25cdc20125b725112595a15625930c5925835c93257f8adf2566b560255f3379255dee5e2554d44c254faaeb25420931252eab06252350ef251ea7ea2515fd1c251074a1250089f424fe7b2d24f7af6024efc14a24efbfe424e8c25b24b87bc224aa350f24a75dff
  | 6, 8 => 0x2c283c432c0e71e52bff9c762bf49ea92bde2a7c2bd980662bd2c6162bcb7ad92bbf5c2c2bad3a162ba0b7742b98d2842b887ebf2b792d782b6eff5f2b6d02b72b67e2172b587a702b44c3892b2d36da2b1671fa2b0508ce2af0c2d42aedc94d2add183e2adca8d22ac22dab2ab3ad052ab311462a9ffafe2a93aea72a91d2b12a805e432a6e72002a6cae2a2a66d4782a5aea572a4dc4d72a3bde582a32e4b72a16c3f129f1b91b29dcae3829d00d5529ba5d0b29b4197e29aaa60629905a86298c448b2988825b2984c4132980599e296d225d296bfcd4294fc06e29484c7c294705d42935f23a29339824292e0d24292883502921cbfe291b8a3528f83f16
  | 6, 9 => 0x31e5368a31ce586a31be0fde31ab860b31a9699031a90efb31870fc53173883c316f9a013167110b3161f847315ec575315b4b40315942c93146ed7731346fef30fc7bd830f3583d30e6438b30e4234630e1840530de0f4030964cad30872c96307c9ce330559a6c302f182330240b0830170ba03015d96c300ee537300c31862ff31b0e2fe809c92fe062042fae7feb2fa646772f83e7772f0c4eaf2f03a7cf2edff3f42eb4bf712e8b641b2e87bc162e7bdbed2e7211302e5a30122e3142012e2aacdb2e1996792e11f6de2e0e077b2e05f5992e04e7e72db6c3ca2d815f5f2d74cbad2d17fcef2d041cbd2ceda9672cbe9e4b2c90bf5f2c6b7bf12c660ef1
  | 6, 10 => 0x36c7729536c5f02436b7f39436b3300d36a7086d36a2a3d636a12e8236809784365f2b70365694ff3651d6c436469417363b196c362aef963615fae73613ecd23606620c35feee2335f8e7ed35edadea35d5fb4c35bf8944358d3759358cd88e3584efc7357bdb243540dfa33539bb4b3529a9903526e027351cb8ba34ef4f8234d1c25d34d07fc634a726393478ccec34467297342c5efc342976da3422dc8c341843a4340fd74f33f6ad3e33b148a433a45e853386bbc93372e58d335c115b334662b13345328b334486d43303087432e67c9532e1a11332b8f9d532af04403293fc7a32802a4d3274578e325f1fe032505d5e324f304331fb11a131ed261b
  | 6, 11 => 0x3c7019f23c5651bb3c4fb4b13c4f80363c3ebc523bfe2e683bf51ba23bf33af13bcdedaf3bc8a0623bb34a503ba9e1f03b18336c3afb691d3af97ca63ad831573ad22ba53ac17b653abf05ab3ab899323ab137133a9f61cf3a711a9c3a66bed23a419c703a30b7b93a250c203a17eb653a157c6639efe96339e71b5a39a87ad839a540e939a2cdf73991e2933971e17939671c093958353c394b17fe394886ae3908a09738f48f5b38d1f45438c5101f3891b5523890a5103851939d383adad9382b15163823fe1737fd0bd637eacfb137d7ea7237d3070837cb010b37bd67bb3797c0dc378362e8376d8e22374e582a374d70f337197c8d36f3445136cdda5e
  | 6, 12 => 0x40ec619d40d29b1e40c8936b40c6f4ef40ab6f20409e9cfd40980e4f40900a354088afbd407c366d407b9aae40459711400b93a43fefef233fdc17963fdafa743fd33eb93fd2b44c3fb580993fae6f2a3f9fc5833f96a4383f84e4fd3f75dd573f4fc8483f3cd66f3f20a78a3f0646013efb54143ef915013ece34473ea722323e922d383e78cec43e033a073e015be83ddb9d7b3dc5ed703da23a913d9e1f383d93bf8d3d850c023d75322f3d6094bb3d519f583d4cb0d53d4c0eff3d47402b3d3eb2b93d3af4233cfbd7223cf12cd43ce78d7f3ccebb2b3cc708aa3cc4a7123cbeeb2c3cb902293cab35593caae7a13c85385b3c83b9ff3c7df9623c7d2a22
  | 6, 13 => 0x464096fc46147fc3460f217d45d7e0b345d5cefb4599f7fa4584e8f5456baced4541f885453917ad4532264e4518235d45164fec45118cd845007f0b44f9a67a44d1158944b10a2a44a9eefe449ac9f8447af00d44783aa244499d6143f2085543ed3aab43e2dc4343c9dc4943c2c9bd43ac8ede43262de1431ed4624317d33c42f201e642ed18d442e935b742e0b2e742dd7af242d76d6042c4d3ff42c1152d42859a5e427ef25a426aeda2423b6749422b603f421c0e2c4214d61a420bc52942015abf41cd64e9419e0c8941923516418b23ec415f3ddc415d971b4159d9d0414fcfcd41422e13411af76741169b7a411437dd4113f94840f7e83040f658b8
  | 6, 14 => 0x4c9650984c7b388b4c65fffc4c439adf4c2d30744c0fde394bfbbc3e4beb11834be315554bcc580d4ba346074b96d03c4b5af8dd4b2ca43e4b2c123d4b1c65a84b0785ec4adb9b074ac796614ac5585a4ac0c29e4ab799024a9c6c124a8749e44a80a63c4a749d194a6ef8444a4ee2b84a1249784a044dac49f0315a49e74b6149a7e636498c6a954970b1b9494b72d44934fa71492995a149187a4d490dc8fe48f8c2d448dfee1548d4f43848c468e148aa569748780122486660484858aa39483923b948386a424834490147de482847a346ec478a9b79474ff14047480e67471e6dbe46d6900946d59a2646c9975e46ba522946afaa8546ad55d3469a05e5
  | 6, 15 => 0x522b1478521777ff520682e351f860c751aec4a151aea461519539d6517a73dd511d0ad55106814250f1f8d850d2b66850cbba1c50c3d019508ad0b4508723f2507d4107503f15225031dadc4ffd14214fbd6cea4fba28f54f9da7d94f5b1c1b4f567a5d4f557c9b4f4bd4d74f2c4db24f0fd78f4f032d564edde5494ed1ffa24ec03ee14eafe9364e939a614e85e9194e7facca4e73b27f4e7303634e6c04694e6409c14e515e654e2578554dfcfe1c4ddf88d64dda165d4dd41ae24dce91454dc8cad94da7dbd04d8f751f4d8d2f684d884b004d5f68cd4d5bbc544d3744684d22cbed4ce23c1b4cd7bbdb4cd140e34cc2eba54cbf7df44cb98bba4cb82ad0
  | 6, 16 => 0x57525f7f57522ef5574d845d572810715727b81b570c2bfb570245d056fa2ff256f9943356f8e30656aeec4856a831f6569cbb685689f66c567dd59556403818563a3a355626e53256211db2561946b755e8b04f559788865591a5b1558bdb6855820c1a5571e1cd5537215055325c385520f57554d8c4d954c3db6254baff2a54ac88c854a9eeaf54902d9b5482df55547164fc546e818c54616382546114e55446066153e2258a53b103ce538c3d7a5375e4fe5360405e53548d95534cb2e2532a58f55316e9e1531245045310726152eff97c52eee63752e9fa8952d4996852cc011f5289686e528503f75260327352534b56523da766523d3d32522d840a
  | 6, 17 => 0x5c0107aa5bfedbd05bfd89815bf91abb5bf014055bc270205bbb50815bb3a94d5bb0cd915ba06a1b5b97385b5b9611a95b8b2a175b731d695b6b6f535b3b3e7d5b3427b45b2903015b1b94c15ac81fe05ac580655ac3bb815a9a11055a84eab85a8215a05a59043d5a4e85795a4888115a406e1a5a37c8e45a2d6daa5a16375c59f29d385995bb82598c19785967eb30593b19055922d3f75902f39f58d618b258cbfbc058be691a58bcf5af58b2627e58b1e0825896ff2f587e49505838d575583802f0581e5e52581d5d72581bd09258165df25811ff915805be1157ea77e257e65ad757d583bf57d39a7a57d0324557c7fb8157b11adb57798578575ea598
  | 6, 18 => 0x60f9a5d060f091a260ed0ffe60dc312d60c0f6a660a4e2c660a4ded2609ce0a760900cfc608bd9fc60765f1e60675850606494ef603a7e3c6031dd345fede3de5fe61d3f5fdd1fe95fdb33e75fda2a5a5fadafdc5fa331e25f961ae05f8ae2205f8831bc5f7f72e55f38b2975f3816d85f3547d45f0377ab5ed17b905ec3e0e05e7fba655e649cd45e5494cd5e40ae565e1d3bc15dff66935de3b7095de2891c5da9a7c45d8a0a925d73dcfd5d5e94c35d54d1645d463fb65d437b805d3ae48b5d2abf1c5d2670585d24922d5d24019b5d22c0865d2016b25d0b61e25d0b30b75d08bbcb5cd471265ccdf44b5cb17c205c8bc9d75c5a708c5c53777a5c253200
  | 6, 19 => 0x664a243166410be66639032465e4854665d92bb665cf13db65a86aee65a6ffef65a6bfba659c5c57659b1195659236396587c426656314d2654b78e76524e8f7651f03c564b626c36493eac9647421ab6455c6f5644e728164269f086418aaaf64138506640c161563c06a6b63bfceac63b04e17639f831063992f6a63970ae563879ae36368da726350cee86348196b633acc43632692a763104df863104b4a630ea0b762da002762bdad1062b9448162aff3bc62add46962a43d326278830d62605aa56258e99d624252ea62414e976232dd1b62274d926204694861e632e361d782e061ac9ffc61a64f8e619ffbf4618b23bc6136020561188668611283ea
  | 6, 20 => 0x6a6e59816a42936e6a2c774c6a17a6ce6a115ef56a056a6569f6705f69ef03d569eacca669e629e269d21b5769c943fe69c1837a69b1fd1e69b0e70a69adffc76986e781697ed439696a6d2969627dff696130cb695fd36e695edfe8693a07716937694a6920ab05690d90db68e2d31568c7d65568c5164968b6acc4688a95016888aa996879d5bd687815e768400392683f5add683c2a1b6833fd0e6805ade367e925ca67e896fa67d598bb67d4d3ae67b0681167a11ae3678fa3de6787bfe9675f7bb9673eaef2673e40b66730e093672daef4672cd894672a6c8d67289709670ec28a67087b0d66ff74d566e7c01366dd7baa66b22bb7667bdd06665675a0
  | 6, 21 => 0x6f71afdf6f6e24cd6f5735c66f46c2466f088d636efe56aa6edf625f6ed32dde6ed15cb36ec5dc6d6ebf36e66ea58d436e4fad826e3d62146e37b6896e29e6836e08cfe96de92cba6dd977ed6dcdcf1f6dcd06a46dc5b3fb6dbb47a56da44db06da26ba66d8569f86d824c316d7ae03a6d781ac36d5cead86d35ce066d13a5166d06a6246cec10206ceab6616ce1efc86cae36a46bf09d026be4f20d6bd160726bc8ebfb6bc8503c6bbf81436bb7d77f6bac2f7b6baa31a86ba58d7c6b9dbbdd6b8a1b596b8871c46b64fb816b4283396b2366c16b1740d26b1460c96b0e71fb6b04b0e36aef54bb6ae488e56abe27cd6aa8c3956a8cf6cb6a88d2e56a7d7a52
  | 6, 22 => 0x74686549746542b47460289d745e5485743460387414db4d73a48170738b261173833fca737fe317737e003673787ef27376ecc4735fab2c73592e517346e57373416db0732982137322c29c73175e027315dfa672ec2bba72bea28a7290540f728c41b072836d707281a5cf727a716b72775697726296d0724b8acb723c079771fc9e6971f34e3671ee3c3571edefa471e5091771cda52571c9b11a71c9431671784c74716bdba271566daf71512b52714c6be8712a2b3770ea2e1b70d416ba70d3c217709bf3ff7081c929705482cd704da5f4702fa6787029ee017009a78a7004a5936ff4364a6fe685056fdd03de6fc114966fbc030e6fb91e806fad1c28
  | 6, 23 => 0x78e423a378d5644378a0625b788d3b3e788930a87885bbbc7863f656785b5fbc7859c42f78396de2780ab8e077dea5a277d5b5b877cf8bc877c29df977c1c2bf77c1270077b51deb77b27f5277ae239677a8c12177a167c0778d029e775a90f877591a967741fe58773fb5487728d68d76fddac576c0ee6476bd173a76bb4e7876a877bc7697e42c768a166c767469797671a48a766564607651f34b762760c4762154e676161c26760cfd2175fa4aad75f1d27275e5184b759f204d757ac9aa757a5f97756459277561df85755ae868754640d37528e7917527d3e57510745d74e12ddb74c9e51074c5a26a74c2dfc274ad7dd3749c8e40747a07ac746dc322
  | 6, 24 => 0x7deab5bf7ddf92377d98ede17d8dbff47d8aaedb7d7fd4897d67c7347d375dc57d2aed3c7c97f0117c874f0f7c842d6c7c7f58f97c7ac4fa7c7849e37c6c627a7c5f20897c5aa33f7c2fc9777c25868a7bf665cc7bdb26ef7bbb8bfa7ba693b57b93390a7b8590857b3e406e7b35c8217b3215607b14035c7b039c8d7ae100fb7abab28f7a96a9117a9409987a8901417a7fd9697a7c31547a7126837a6d5e627a6021327a5ce6457a571f977a3a6e4e7a2244eb7a0bd23479f35e6e79f26a8079ee14b779ea214b79e9f94979c6eb1679b9cda879b0bb8e799e5a01799aaa3c7980f39b797062d479687ec279653a2d7961b8d2795dcc827914786d78ef8e1a
  | 6, 25 => 0x839860cd8385b40483493ba783303723830aeeab82ec16d582df720f82d5b07b8293e3cf827f0f2c82739efd82734665826703ee824abb49824a97c482356bae823495c68228f5e38213767c820c4d98820b54e981fdfcb281e4e95e81bf0f63817dbbbb815dbfc48129238d80eda90b80d0787a80c2f8ed80b15219808df82f806d7f93806d44fd80626f36805c3692803bd332802fd7668027ea908019201b8012218780111c887ff819c27fea20d77fcdd5647fa94dbf7f99544c7f8671987f7ee0c77f568e887f40abe47f3cdfe37f08d7847eeacfe07eea7f377ede74d37ed573ea7ec292ba7eba63f17e9a5d557e8134d57e67f3587e2e0a3e7df4f501
  | 6, 26 => 0x882a683b8810285587ed5bfa87b5653d87b45fd8879ce9ba879b169c8792a67f87641bbe8759d6f78758ccb9874a5b5b872f975d872956b687160a6d8706031186f9a2e886ed1fa986cfc04b8697f922867c7122866bd6af864c4e9c8639310f8630a17b862516558601badb85e03fe485d6be2685d4c45185b92d5985aae40e85a1fd36859b00f8858930ad857123b6856f0d07855c96b98534646985286c4c851a9262850bf09984f2d12984ea838c84e925c784c2f08f84c2504884b380f184b1b40484a071a1843b71a08431e1628421d46584061a4083dbb8a083db7fef83d534a983d29b6383bfb77183ae815c83add51383a032d6839f55a08399e3df
  | 6, 27 => 0x8cf3051c8ce8db698cbda9d28cbc22d78c9ba4d38c8eb3cb8c7b5b3e8c713b558c6716e38c61547f8c56cda88c52c8298c2305578c2269988be90dbe8bd959118bd17ad98bbf9b508bbec3208b7fe1308b78ce098b5f6b318b5c7c6c8b39697a8b2c8f478b1a695e8b03a3d98af98d7a8af6405c8af444b78aca490c8ab22a918ab065798ab0466a8a8ef0d48a6ffe978a6533618a52f7bc8a50f1ce8a3f5ec58a3472898a1e63218a19318d8a0fd5e989d34dde89d21f7989c47dbf89a6ff2589a63cde89a298088958f41b893ed7c7892c0494891b8e158905ab7188eb1bc888e59c7b88b6b5db888862d78872d989886b457e886337c388607a808845701c
  | 6, 28 => 0x919999a4917e3d899157a60c915424c69141894b913604999130cb6391143b47910620bd90f52a5890d34d7790c5e04b90c4b1f690b5207290b3fa7090aa78e190a99b0a90a6c7da9080bf53906ca92a906bb953904a36e4902a8ed18ff5d7198fdfb2578fc459428f9b280f8f811af18f5d24408f3412ed8f2d80bf8f2d3e678f2d1abb8f2b9c618f0c5e208f0afad48efd679c8ef3cab28ed18f628eafaa738eaf83198ea730838e974aac8e8549dc8e78807e8e7075728e67a81a8e4a2e8c8e2dc9098e2c6e0f8e229ef98e2242268e01f74a8de4549c8da0818f8d9a26348d9708518d63d6798d5d412d8d0b34e08d09a2168cfb9e348cfac2558cf3fc83
  | 6, 29 => 0x972ca0b597263ac896d4429596ae6b14969e3b2a966b79c49667e2d1963d2525962cf1c0962555e19612efa596038c1e95fb232295df663e95d55cfe95ca209395c1896295abd6f495922041957e1d6395796a9b95560687951f43bb94f18ed494c719fa94c4673294b2c0a194a5f08794a0f436948e737c947ec5ac9477156b947709e7945b849e941664b493fe124493eaff9993c6419d93949e4e937dd8659353e1fd9324813f9321b69192f6dbf492eda37992e5f66d92d7547192cef6a592bd72f9929cd4c592932d51927b2470927720c8926fed0a926e9d339257ca5c924d6792924bd7349228375092038a0a91d3906f91c1cf8a91b4f0a591a3276d
  | 6, 30 => 0x9c563b1d9c4b08119c4787cc9c33b7639c31765b9c2ff8809c2e81fe9c2d373c9c0ff1c39c02c74c9bfd516d9bdf80349bdca2fa9bc507429b9aa85d9b93fed39b8804049b4907a39aca19069aae0be09aa740b29a81c4129a6585fe9a3e35759a31a8b79a2a8fa69a2a10f29a1e1ed39a11b5fd9a047cfa99ee1d1599dee28b99cdd6b799af15e299a150f5998e1eb59987df3c9967ced09942220c991d8cdd991b053c98e1bf0298c5543298ac7c989897c97a98968eef9884fd99987220b398716a6c983257b8981e34fc9801e81497f639bb97f5d8d497f0922997bc7ad597a497b2978373f4977f01ba97748cb3976540299762202d9759589097508944
  | 6, 31 => 0xa1817a62a15e007ca15db9f9a1451cffa13254dea1302746a12bce21a128689da1085bcba0b643d0a0aff97ba0a46b93a08c4a56a0898f40a072b362a06b5da1a04509bda04412dea039e282a02c67b6a02b7e01a01167eea00befd79ffff1b69fdc64f19fd9a7f29fd6b8c09fd59ca19fbf80db9fa6ee069f78ee449f70d6819f445b289f1dcf7b9ec9c4839e9599fc9e94c6519e9456bd9e8aad789e7abca19e6edef99e6dd3489e6ae9d89e675c959e6176e69e60e1fe9e5897859e2645099dfe21949dd6013a9dc169589d9ba9289d8e8e9f9d84dcee9d5c6cee9d5afa519d415f1c9d37f8b49d2e2d479d1bbee09ce083079cbbdb819c76cf289c6d1d48
  | 6, 32 => 0xa763e5efa762b50da75d47c6a757155aa74e9837a73fb45aa7398e5ca7316432a7219209a70bc930a6fdd461a6d2c415a6d24613a6c9fb67a6b08934a6941130a66aec5da65ca5c3a64e19b5a6384da8a6240af4a5c84f50a5aa2302a58b7089a58b0c1fa53dc1f8a536aed7a512295aa4fa8afda4d77deaa4cda448a4c2032da4765f29a473f79da47263b1a46dc71da43e2412a42d42d1a40afaa6a3e0d02ea3de394fa3cf5c9aa3af6dd0a39da614a394dc1ca351d710a343782da342dc6ea3419da2a3171190a3135450a2f32c39a2b40b86a2aeec15a2aafe1fa2a5a0b7a2718d5fa2580029a249fd26a239f5bda2369a66a20b9160a1faa739a1f98220
  | 6, 33 => 0xac7c965eac6aa044ac69814aac5ff622ac4cfee3ac4c06e1ac3e8871ac3d38b7ac306c39ac000e3eabff2d08abdfd739abc5291fab9534cfab704444ab6494f8ab51d67dab4cffabab351972ab312a8dab2c2e3cab19e52eab0b292caafd8c7eaabaca83aaaf362faaa41a4baa7a0bf2aa328a0caa0c08e2aa0b8c48a9eb81c1a9bb983ea9adeac6a9a0a671a994d4b3a970c051a954e43ca949be69a93a20e0a931137ca91e6757a914194fa90c9712a8fe3552a8d2d8a2a8c46d42a8c38be6a8aa9f34a89eb05fa88d0c5ea882fe23a86dd3b4a85eec2aa84ab583a82586a5a823a843a80cc73ea808455ca7f92503a7f56a38a7ca3e63a7915ac3a78da566
  | 6, 34 => 0xb24aec61b232480fb1f4df4bb1c3cf91b1be2490b19db863b188a35cb13b0cfeb12f859bb128840db1233814b11a62c6b11245fdb10d711bb10d5bc0b106aefeb1045e8bb0fba376b0edc406b0cccafbb0a958d9b0a74524b08bc575b08768a0b06c7dfeb06b8531b049477bb032b7bdb02c8afbb014cc82b01135b5b009e74aafdcfccbaf933123af6d46dcaf67599eaf577bc1af13466faefd0508aef22655aee990d9ae9cde87ae8f2938ae6e93bbae27c587ae17c869ae11d727adf661bfade49296ada375baad8cc788ad88fa2aad7bdd74ad4d1e78ad415191ad3aa5adad2d4274ad08b2deacce6512acbe7374acb2c220ac8f0446ac8edcc2ac82da6a
  | 6, 35 => 0xb7bb614cb7943fe0b79070d1b7859028b73db9e0b73146b6b6f31d51b6dee16fb6ddde72b6d585b0b6bfdf8db6bfb1c0b6ae3cc4b693add3b68f8beab6783ee4b674253fb6603f27b6209e72b6132aa3b611066eb5f9a6eeb5da5b1bb5b627f7b588f5d0b5841744b557edcab55346d7b540c79fb52a8e73b50ad266b4ff8433b4fa18ffb4f623deb472848fb45c7ed3b4586b8ab4449209b43e88b2b428e372b41e59deb417bc9ab3faac8db3f007feb3c793b7b3bf1c84b3993855b396aca6b34bde5bb34a9367b34637edb321ed6cb3165313b3123929b30fa495b2f3f35bb2b9bc04b2ac295eb29cd382b28adb73b2888b73b26e4f94b255fe46b254840e
  | 6, 36 => 0xbe67abdbbe62a2e2be2e5e41be1bac33be11635abe081ce1be00c2edbdfdf17dbda0d4f6bd5ade83bd56602bbd43272abd0b144cbce7dfc9bcc387aebcc2c722bc200305bc1945acbc16aa8fbc07fd1dbbd64866bb8eefa5bb62b7f0bb5a6852bb59cc93bb551636bb4cdb88bb34ce34bb30218ebb2144f2bad8f386bac95e18bac601ebbaa6728dba8d58a1ba6a4f0dba68e3c2ba5086e0ba371363ba317b47ba2b48b6ba1c9a6cb9cc85efb9c3115cb9c25ccab9b8a67eb9a4d85eb99c38d4b99bce0ab95d063db958f3ebb9414959b92c3b15b91ef155b90c2f02b8deb005b86d422ab857aaf3b85428c5b821181cb8123d71b80e1ec1b807d3a2b7cc7798
  | 6, 37 => 0xc2ad8616c2ad3662c2ac8adfc29e327ec26b113fc254cbf3c240e15ec229f6d0c204bc52c20192dac1fcafddc1e74810c1ddeda0c1db2346c1a51f34c1a41eb1c184ca8dc1622472c15c6eb3c1510d14c138f44ec107e054c0f75908c0ee7669c0e67f34c0e3173fc0e2b03ec0d82eb4c0d46ad9c053958ac046d244c0200eb9c017f284c0164561c0092e4dc00540d0bff42d72bfca4ac0bfc00f4cbfba2dd4bfb9783dbfb05c0abfa9dcccbfa78faabf97d118bf8f834bbf7f91a7bf77c222bf532dcbbf481f4abf348576bf20798bbf1f4f33bf08068dbf0307a4bf023dc2bf0034e9beebc532bed2c884becc2af9beb3ee7fbea091b6be94cda5be845f09
  | 6, 38 => 0xc81ba3f8c818d9c9c803a194c7f10aacc7e64585c7c2f10ac7b7089ac79f92b8c776c8d6c769a0aec76914b7c759977cc729ce81c716ff7bc715b441c6eeefcfc6d3b58bc699c815c69939a2c6614d93c64402cdc634e21ac6209434c606f08ac5e52bcec5bc2100c5bbe2a2c590c833c58e46b4c5587f5cc54897cbc547839cc53a6c39c539562ac5381d0ec52d8bb9c517d291c50e53afc4dbd7d8c497e934c47ca745c47b7de0c46d914ec4681536c446fd64c42533b7c3ff3c47c3e7b935c3e524f0c3dcfa33c3da732cc3d5c7b6c3be4ebcc3baa835c39fc7dfc38cecfec385ec39c37a6c31c3744db8c35e9cb6c34194f1c33abfedc31a16c8c2ae65be
  | 6, 39 => 0xcd1cb868cd077f0fccf90fabccdfed07ccddb328ccd550b3ccd0e741ccc81a27ccbf1767ccba67ebccb9adc1ccb3b0a3cca76a06cc89c60bcc718be5cc66c22bcc64f06ecc5b6655cc567032cc3d4039cbc988f4cbbefbfbcba4683bcba26250cb8c72f8cb83b47bcb806358cb5b081ecb4633b4cb45d301cb1feccecaf80068caf3aa0acaece863cae6be57cae13fb0cac59357cab621d0ca6fe476ca6cc693ca351d3fca2d4d11ca1482f7c9f0a9fdc9e4b2f3c9df6058c9d81071c9c8ba03c989019bc9812aa0c9161579c90c8e69c90929e2c9083609c8cfac41c8c19bf0c867fba5c865d7cbc8552a1ec84f0997c84a6ebbc83b6e23c835fcaec81ff695
  | 6, 40 => 0xd2bb4d8cd28fe004d2620ec0d25144dcd20f064bd1f3c632d1c351fbd1962446d18fe16dd173609cd15e74fcd1513bf1d13171fdd12876d2d10f8b06d10ef96ed10c731fd0fe9ae1d0e1b978d0dbc0e6d0bcb54dd0acab61d0ab5f69d0a7d138d08e5441d0738b86d04bc233d015838fd000b88fcffa3f81cfe3cb54cfd6ac6ccf993ed5cf89650ecf74a037cf63bb5ccf5765cacf4c63e3cf3bd0afcf28693dcf22124ecf1da0a3cf095f93cf071bd7cef74f6aceeed0f6ced3533cced14d4eced05ca1ceca265acec7cd53ceabd4dccea5ecf9ce64a0a2ce3d63aace17478dcdff2ec7cdf6fd91cdb643c8cdb0c09dcd882e63cd5ac845cd417c2fcd235cf6
  | 6, 41 => 0xd87cd887d87a9bf7d8774c93d8752422d7f314f4d7efd8d9d7e0aa9ad7d0b41dd7c24cedd7bdaaded7ba912cd7b9e483d77d21c7d77c5c49d7578254d74fb519d6cf3670d6cc0829d6c53463d69a9974d6962ee7d690e3d8d67e9c00d667d146d662a042d655fe36d62f2a40d6247243d61abd51d606c143d602fc28d5f90d28d5f166fad5b126e3d5b0b5a1d59931b0d52c1244d5262d62d52007abd50de0fcd50b3341d50b2e31d5021c5dd49ba197d47c98e6d47a55f4d43d4ffed431edf8d42fdb27d425cab0d421a34ed3fcc8b0d3e0d43fd3bf8dabd3b420c3d3a2ebfdd38d3abcd38d256cd35c4175d3522e2dd34e0128d33abaf4d338dc11d3039086
  | 6, 42 => 0xdd917ca3dd7bc4d0dd7a29d5dd6ea600dd55e106dd2cd818dd2677dadd0d0452dd0a7177dd013d73dcf5863adcf1c5ecdceecb6adce8b123dce48cc5dcb16296dc9e6787dc848173dc34bac6dc1d31c6dbdc1aecdbda8a41dbd421bfdbc65ec4dbae3367db9233bedb87ac83db77807adb6d38aadb605562db303225db2e55c7db1ce348dafa40c8dac27e4adaa844aedaa6b905da871eb9da7f17bdda7c96a4da64bec7da401716da1407a8da0a1ad6d9ecce56d9da831cd9b500d6d9a8c634d9a2272bd99b8b2cd9968a90d97fe83ad9500084d944d73fd92e69e0d91c8772d8e2a030d8cc1b64d8c53155d8a49346d8924f39d89117a4d88c8d06d87e6dc4
  | 6, 43 => 0xe2c994e7e2c31ba0e2ba43a0e29152afe24f0c1ae243e955e23ccb95e1d27f09e1c6f720e1ac0ad5e1a2b6e8e18d3a74e18c3062e16c73d8e15a3e08e1584940e1415bd6e113e254e108ac9ee1030113e0ff05cce0fe8cb3e0fb1e7ce0e4fbb4e0e068a2e0cb6391e09b99dbe08b6a57e06a9a5ee05a39bce053f409e0417576e03def0ee02cbf02e02b0338e029d98fdf961f2edf788470df5fdf0bdf4cd5f6df3a18ffdf27652cdf25eba5df21aa28df1d8873df1c3a60df109d1edf065b3cdee01a50ded397d4deae0870dea60624de7c44b2de75c58fde6c5faade698e83de49c279de2233aade1f2120ddeeb14bddcf7115ddba2dccdd9deed7dd9de85d
  | 6, 44 => 0xe846cb99e828e3dae8258c09e7e0e76ee7d65cdfe7a63959e79bc707e75523bae7198e47e7187704e708a5d3e707bfeae6f032fbe6e6a190e6e6870de6b9b1abe6b630fce6915680e6626fe0e6307c69e5fac37de5e9d791e5d8667ce5d4d1ace5a8f07be5a0e7b4e5805d76e57604dbe562caa0e54f836ce54cb4d1e546117de54063b1e53a7d4ce533e400e53126ffe530baa2e5092b1ce4d01f07e4cb287ae4b94f6de4ae7a09e495e8dee4888766e4826981e47dc86ce46c2e95e41cbd27e40516a3e3df5f74e38e928ae375f88be37104a0e3694f93e360d3ede3556920e34a516de3488092e344ba83e3427205e323dd2de3210269e3015d41e2f87812
  | 6, 45 => 0xecfe82bcecfb074fecdfa58cecb2bb0deca397e8ec987c48ec8d22beec698cc7ec68ef65ec5c86ccec5b7897ec5a3817ec380ff1ec1d0d03ec194572ec130af2ebed9fa5ebe904b1ebe8248eebd9830eebd7d645ebd2c34aebd07495ebc8ecc0eb966837eb8eab3feb5dc860eb5ae245eb2fc8fceb26d86feb1bfd6deb1b3d53eb19bda1eafeec09eae3c6b6ead849fcead3cb88eacf4f1ceaab2803eaaaf72eea821cf2ea73b234ea41c3dbea3fd1bcea0a2d3ee9fb806de9f1b5b0e9e287b6e9defc12e9d300a2e9d08f7de9bd5c02e96ee756e962b843e962802ee93d83fde92a13d1e8f6baa9e8e6a9b5e8db4f30e8bd4e17e8ad9e51e8504a37e848e9a8
  | 6, 46 => 0xf2b626d5f2989903f2948ac1f274552ef2250849f212d875f202da00f1ee5cd9f1ee029af1e394fef1df3a35f1cfbc26f1c21eb9f1b7befef189e5f4f182252ff17a867bf148a3faf1389834f130ef13f12fe7c7f107d0aaf0e27fb2f0cc6261f0c9390af0aba11df09f41aef087a64df07c6c65f06f81b9f059d0b7f035e9e0f0341feff0232a1bf020f9f5f00ebb0befe60cc5efda5d17efd36f00efd2d021efbbde08efb4293cefb0024fef5b60edef494f0bef40b26bef31b315ef26d5c5ef066049ee46365cee44e6eeee278c31ee1d1523ee1d0052ee02eb20edfda480edb40bc6edaaa001eda2e1efed82d768ed61d1aded3c6a36ed25d37aed07bd8d
  | 6, 47 => 0xf7d14797f7c52682f7a509f1f79f1c5af792244cf78ac9c1f76c32b7f767ec14f75e6df5f739ecadf72c84def71adf58f6dae441f6d928a6f6c9a3e9f6a86b08f6a5368bf671f716f633dc64f5fa79e0f5f7ef85f5cd2dc9f5bb0e7df5b29f32f59a8500f5952d4bf57b729ef5685e20f51ceefbf51684b0f50f2421f4fd4bbcf4fb9128f4f799b0f4f4c889f4f3a952f4de91f7f4d5c7c9f4cb13a9f4c8e16bf4c82b2ef4ba81dff4ab5c20f49dc9faf4814195f475199cf46226e5f45e9d2df45c5b68f44e9c40f3d1461ef38f8b03f37fdc2af37a0570f378e1bcf37281d5f369ec59f302f760f2f65cb4f2ec4846f2e58a00f2e15172f2dba9fdf2bc9a9e
  | 6, 48 => 0xfd362bf6fd35bc32fd200b30fd1c9086fcf75794fcf142f0fcea946ffcc9ebb4fca0a98afc8b2511fc5a4b46fc4837ebfc26d42efbef51ddfbee04a6fbb7dfe1fbb66652fba9805afb8a61c1fb70565bfb4d9513fb3e20c9fb3c670ffb354168fb2ecb3cfb28f183fac92599fa9161eefa8bd168fa894b2cfa6baa68fa6a5631fa65fcd3fa485a8cfa1d860ffa18e56cfa0c91d8f9e9feccf9d3ba98f9ca126af9ac3c6ff931d8fbf9288c6ff9119e9cf902e4e1f8ebec01f8e98bd1f8dd4afdf8d2d481f8d28e00f8af3185f896af0ef89488c5f87063f2f846fa78f8444b92f83fadc7f83744dbf82b7fe5f8291f74f82299caf7fc041bf7e332bbf7d73b23
  | 6, 49 => 0xffda2813ffd4eca0ffd2ff7dffcefaccffc5c142ffaf7a19ffaf1ff4ff8f6566ff727ba7ff64004bff633c68ff6111faff398255ff23415aff026e39fefe16c3fee56048fee51f0afedc8a4bfecf3696fec569e4fe3901fefe37eff6fe37e2b4fe20421cfe1efc30fe12ca44fe018955fdd65cb6fdd566eafd89fcedfd89a514fd856447fd811576fd7f1be3fd7ed07bfd79a843fd6870bafd5af977fd5129a1fd4f4dde
  | 7, 0 => 0xe4c0a2a0e1603c70e133aa20de9a7fb0dcae7860da6195e0d6ccf720d661e470d28548e0cf9f6ed0cbc6fbe0cbb71700bc67ed60bc10a5d0bb22d520b9d58e80b69cbfd0b0c7b9b0ae9d7330a58c4dd09def1be09c45256098e3166092a149008b28aee08820bb10879b4dc0864ff6c0762f6b9072b89b506f9155906ede59606c0c6e506a582a2068c65280668d213059f298c059b4f4c0576f6c2048e2526046488260420173e0342c2d002ed8bfc02e2ea1d02d397d502cf1759027fd6af025bae9b01ed2dc501e7eccc01d8595b01b45e3d01b21275018a260f0185cfb1014a7a550121795000feec3a00d32962007185ff006a36180060eb930021b560
  | 7, 1 => 0x1b12a58c1b0fee131aaee2ce1a7ebe311a5fe4d41a2d118e19b5bf7f19b34f1019b11e9e1947119f19294c441926b878191ad7e41916674519085fa218a853211885bfc8187d334a181f601b181d835d18155cfb181109b717a607fb179526ba178d442317815e69176fb88516fcc00516f7836516c3bd40166a790916548bba1616403a15ee861915afae1a1566d7331548d46214c329fc148f20481472c94f146196bc140c4f7c13e806ad13c2065d13b5c07413b4200f136c7039135525ba133c638612ffbf1e1217a0cf11fcaba511c95acf11c07b6e10fe2c5210d08e3e10b30b1b10b030ca10a41f720f79cb010f74c5d70f2e00960e853a9b0e6e6cc1
  | 7, 2 => 0x29b0e71829aa16fa2988825b29864fa7290d801d28d8125028bb2ac02837fec7282928ad27fd8344277b2c43276c36e027695762273968e226b855ff267d094d264a79f72582a61c257a5bb62561fecc251074a1250dc11e24b45c62249067f62466902823e4c70a23b38e942371cb332353f6a42344e0b423279ace22fb150c227b2a582264e8f1224d627e22421c20221d032f2204d98821f7109721cae8bb21184b1e2105696320f0de1320729fce206484312062b524200abdd91f18e3241e730d151e1b530b1e0e586c1dae65771d4374711d237c271cea0fb51cdbf2e91cd79c7c1c7bfd381bf4f0471bd8a7661bd7bec01bd289581b5d4e211b4b7514
  | 7, 3 => 0x3b204acd3b067d283afad1d43aedc7633ae6fba63a9f61cf3a419c703a39d4c4396ed473393fe219392e7ca838e98db8387fe98137d3070837b6fd4d377e2dc5377653dc36bcfa6f36aea51636839dd835a263293533feec34ca085b34b0aca7347b5b4b33d6a64233cb134533aeb62d332f45793329ab6e32b8f9d532802a4d3279c6a032526d313246228a31f238303190d8d8311f4fc7311ce09330c56c8d30c3ac5030ab0b133087715e306ef0132f984e8e2f6a4aa42f4ccd682efb18432ee7eeda2eb4bf712e3142012defe75b2d4299452d041cbd2c12fe012c04c2362b88cf462b2ecf652b0d2a672af0c2d42ad492e52ac5ff1b2a4fc8b12a3d6999
  | 7, 4 => 0x4736451946d0db1546ba5229467cdfea461e528e46147fc3460f217d45db56744579c71c4566435345439a894537e3254532d40c44905abb44499d61442c7af643ae100043adc455433223d442f148f742eb830a42c9c6e342c4357642b148534256b4df425129f3423b23564213b8c541e27c13417bfcda41703b874118082c40f8c95540f7e83040ca7e2f4092d9eb40855f42407cf32140782f9a4078279440459711401b948c400b93a43fefef233fea11de3fdafa743fbf7edd3f6d98223f51d81b3f2bd4c13f05df303e6eedec3e4f15a73e369a673e0788cd3deb0ef43dc4d7773da9b64f3d7943383d3876043c7e1b693c7df9623c67f16a3c4fb4b1
  | 7, 5 => 0x57ff12d657ea77e257e863ce57b3916257522ef5570a84b456f0167f569cbb68567cd5725667d8de55fb126455325c38551fc25854e7bab654da18fc54d8af4b54c45674549f9718548c95ee5438e88e53d749055394a2eb531072615289686e524c518c52251dfc51729de051569534511dc5ac50d689e950a3256b50725560506cf1034f68bfbb4f25c9d24ee54ed94e9d8c314e7609b74e0e9cee4dcf17ec4daa70104d2da1be4d022fd24ce43ba74c6319034bb855a14baa65444b488e834afde2c84ab799024aae16924a9c6c124a81efd84a78ae224a5ad14f49f2954349e74b614996d3d6491bc8154909ace947ff881147ed324d47e47ccf476f5d4c
  | 7, 6 => 0x6557ed88654b78e76535a85d64dd27ea6413850663ef5036636dcbbf635d743362f04ea762ea5b32629b183f62745bb762570709622f0ffb61eaa01761e632e361b7de44615c016161409b04611283ea60ed0ffe60db211160a80ec2608a15186088844e601998395feaa7ef5fadafdc5f6eb4ff5f0c74985ee587725e10be6d5dcdc2535da9a7c45d5550e95d3ae48b5d3606685d253feb5d18888c5c99647d5c2532005c15823a5c125a8a5bf014055bbd60545bb0cd915b930b675b1b94c15b131c0d5ace82d65a4e85795a37c8e45a305fb059e3a6915986140f59719cc9591cd3de5916efae5910d46458f9f9e758bad5e5589b08b25896ff2f58165df2
  | 7, 7 => 0x7603a546759fab47754f1ae67519e9ce750af46b74b85c1e74af35dd747846d7746dc3227418aa0e73fb433e73afcc3373969be8735fab2c73592e5172e5aa9272e572fb72500c86724daa26723c07977235134771888cee71512b5270ec65c670d82d3a70d3c21770c90b4d70b731c76f5735c66f4f84e26f2174d96e5b6c4b6e29e6836dcadc6c6da70d946d84ce396d45ed516cd303ee6c9e7e9a6baede616b63e8046b5247526a5b52a76992aa5a697764f1696cc46269127123690f839a68e356876805ade367773d526757049c67535c3d674f0a1f6727670b67087b0d66e7c01366e4365b66642923662ed7c76600512e65f0ab1b65e6081165d3e078
  | 7, 8 => 0x85b0887985a1fd3685151167850bf3db84c2f08f84aa2f6384325def841f550f841c3fc983e68587824abb4982356bae8228f5e381edeff481d54cfd81aea0c7819996de8183b48780d354d3809e910d804efc91803a0bdd7fdd987b7fa4c8f37ed80d027e76d0877dff38b07dd1b3ec7d84c3787d68b5b07d1f8e047d066d3d7cf4534e7ccf54337c8f06227c89bdcb7c78605e7c27965d7c1934ee7c012ec57bd41e2c7b92a4b27b584a327b55e0a77b4852fa7b15747d7ad91b177a1a593379653a2d795cf57f7900358778cd8cf078b28798789357fa7890fafd7883594378305c6677a313f477676b33773a0b0f76bd173a7676cfdb76656460764f2eca
  | 7, 9 => 0x94946ca8948f508394802f07945ae3bf93d9e3b493b62742939d87899358bd5e93313f3592e2581492ccc53b928e9d8d927b2470922f682791abf24b9177499b9155e12891143b4790afbdaa9088a7638feec6b18f748f708f569a868f50fb348f2b9c618f1ca2428ef73eac8ea09b808e9b87768e78807e8e4ccc598e4be2ab8e3db9588e071dee8df611258de5e6528de4549c8d95a1098d532b4f8d4589958d2225f88cefb04d8c5ee5198c27d69f8be68c768be4f1568bdeb57b8afeec9e8af06a6d8a894a268a4aa42389b8582d89a29808891b8e158905ab7188a99da687e61a0b87ca18bb876bde8a874a2263865cef9e864c4e9c8644588686372aa0
  | 7, 10 => 0xa6f32cd4a6cd664aa698b772a65eb86aa644cd9da57e8d44a5225baea4c9dc30a4664e35a447d154a436260da3f5332fa3ef107fa394dc1ca374156fa2984d22a249fd26a239d3c3a21c4100a20980a5a1e37178a1817a62a0e8d585a097900ca078947aa02af27aa02393539ff0e93d9fb219959f7655ce9f4c56459ef193419ebb74559d94892c9d84dcee9cbbdb819caee9bd9c728ec29c6bd9609c2d373c9bdc0a2e9b7518b09b4c37439b2ae16d9b0688d89add58b99acc7a769a6f87169a31a8b799ef513698f2804c98f23df4989ca05398968eef986adf489820ad639757089096f5c8459699c0f7963bfb98962b16e195560687950b437394b94444
  | 7, 11 => 0xb61d9954b608e86eb5d2d18bb59a0203b57ce4ebb53ac4ccb4fa18ffb4ba1ca9b4651a56b4162fbab3b3c393b34c8e1db347675ab326c3e5b31e397eb3165313b2fe8821b2ecc8e6b2b9bc04b2b949adb29374bbb2888b73b27e855db244c7bdb218132eb1960c7db1574721b0f78424b05910bdb0131942afd1e5dfafb34f25afa8de3caf0ad189aee1117dae83c796adf05f3eada8fbafad8b8d3aad7e19b7ad085ed5acb82bc6ac865d28ac4da75aabe1408dab312a8daaecf9afaa666391aa28c18faa24c290aa09126ba9ea78cfa9c89e1da99e5e2aa949d0a6a8f0931ba8d51212a86c4392a82a4c57a7f36f87a7e89356a7915ac3a73bb31ea716c4d0
  | 7, 12 => 0xc2b47146c2ac9e9cc1d3afb7c185e566c0f75908c060bb68c046d244c03924ccc0230e03c0200eb9c0185442bfdea051bfd82a30bf97d118bf77c222bf779879bf60a63dbf597697bf2e1efdbf1cb3e5befd6b25be957767be956ce6be845f09be2d2f47bddc8102bddb531bbdbb7c5dbd841c11bd7207bbbd38915abcf614cbbc1afdd3bc1945acbc16aa8fbbe07c67bb606fbcbb551636bafe5ffcbad17945bac95e18ba83965aba40bd96ba317b47ba105abcb9989839b94a928cb90a01a6b82815d3b7bb614cb7b7bf7cb792138eb7847e27b765ce7bb7551e94b701fda5b6ffa53ab6ff6aa4b6c88de3b68159b3b654fcbdb64dc237b6411de2b632280c
  | 7, 13 => 0xd18fd9c9d18a6445d1497a0ed0e2c576d0dbc0e6d0bcb54dd081b7f3cfac0986cfaa2b5bcf90fb10cf85df69cf5a0a54ce73c592ce4f2379ce4d7b2dcd33b8f3ccf90fabccbf1767cc052d13cb9cafcecb6e9395cb6e1edacb38162ecac85890ca7edbecca7ebdf3ca501ccfca1219bac9d429dfc989019bc97ffc8ec97f2d61c9503213c9161579c8f9899ac8e9f003c8c65ceec8c16b70c8be6835c82bbf4bc818ce8ac80d5125c7b644c7c79b4a1bc717921dc706f80fc6cef646c691cd51c689d8d3c6862eb5c61b03a7c6041007c5e2cb1dc5916efdc4f9cdc1c495d490c495a363c44ab8a0c400c27bc3e35a8cc3a262d1c35f94f8c2dd2465c2cf10da
  | 7, 14 => 0xe09db1efe053f409e0279fcfe006d237dfe6cfc4df810702df4cd5f6def111d1deb48495dea8f9c7de8b4aaade7c44b2de7ab98cde527b22de4a4b12de356c77de064cdfddf4dab4dd18caf3dceecb6adc546a8fdc503b07dbf32e5adb08f342db00ffa0da811c4fda7ceaf6da705ef6da40af8bda0392d6d9f2b195d9e501cdd98b9ef3d98551e0d94c8258d9399fc4d900cc65d8ccd6e6d8cc1b64d88ccce0d84c04a0d848828dd821f585d7dc471ad7c5811fd7c42e54d73f8897d70f1fc4d6ea37e8d67f6778d63c0032d602fc28d5f2b9f3d5e1c75ad53f4cc4d4fd9a0cd4f307a5d409790cd3d156b4d3ce6130d37698d3d34e0128d21a29abd191832b
  | 7, 15 => 0xee4d86f3ee0adf15edd43339ed86aa34ed5158d8ed4e4dafed25d37aed2168eded103fdeecbdb36fec9af474ec60240eec1791bfebffa8fbeb5f850eeb18b59beb07d62ceae12bf6eab104b6ea768f59ea017d16e9a9141ce951d5e2e92d6a98e8896cc8e877ca39e865509de8504a37e7453da7e7198e47e711ef1ce70c8576e6c9cd4fe6520a1be650ab5fe58aede3e53126ffe51c827ce5000a99e4888766e3608ab9e34e68eee34a516de344e7c7e3210269e3150011e2fcc5ebe2a37e7ae26254f9e2574ec6e23eb7aee1c35034e1bc7863e1a4cdade19f4ec2e18dd370e17ee410e1415bd6e1107ddae0e1d1a1e0bd4fb7e0bb47dfe0b4727de0b3d74f
  | 7, 16 => 0xfed423aefead3f8cfeaa3fe7fd811576fd7d59c2fd479bc7fd1c9086fcdf86d4fca0a98afbfeb443fbee04a6fbdabd72fbcc5f4efb8f1cc9fb0da387fa86e1dffa77b30afa776340f9f5beacf9d6eef0f9d3ba98f9b63ee7f9aee442f9ac3c6ff97f3c16f905df33f902e4e1f8de225ff8b63aa9f8074116f7fdbfe9f7e332bbf778a4dbf74d6035f700e800f6aa5b09f68ef88bf5b29f32f5a401f3f526f34cf51684b0f4f4c889f4bb795af446d66ef444a891f390a304f37a0570f35a06b3f33ce9def30895eef2e7c284f1d1d9fef155e70ef120c625f113246bf107d0aaf0dcf93af0c9390af0b3a36cf09f41aef021be2eef2ca233ee99f949ee7e4efa
  | 7, 17 => 0xffcdf11dffad2a19ff5750b7ff52dd77ff045afbfefef155
  | 8, 0 => 0xf51684b0e34a516de1c35034bb551636abe1408daa28c18f47364519417bfcda33aeb62d251074a123b38e94181109b7
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x1804010130080202a09884088110480e886090020040202
  | 4, 0 => 0xa0988408c02008090220901d310920260902406003104128262102510c120600180204c120480d8240901b00802026010040544304816826210230040202001902114042480a0862103800c4104001002054430480180401010010010500102207413108100060081510c120000100205494008140040881800c810860100404c020080980401012004020240882406c020080a8262102504c420060902406c1104806826210230481203a0988400c01008080040881800c41010018820941320802886090030481203001002040030440d824090180080102a8082403002008098240901d3109202a098840800000011804010130080202
  | 4, 1 => 0x60902407443048158240901d10c1200a0988409443048180060882d2440200a09884094442480a0040101510c120560902407413108128860902b004020260902406003104040020881b0481203a218240a0040440c0040881d10c1205a62124074430481a8860900510c1201a4082403413108128860902b008020260100405443048169884901000000020008220f443048140000002510c1205609024060000000980401013044120162080401443048158240901d10c120160902406c120480c0064084520c1205001802050431081c004008130481203801004048110480d804010100080102a418240b443048010220901800c0102
  | 4, 2 => 0x60902406c020080a886090280080102a0988409443048010220901b0481203a6212406c120480c0040881d04c4204609024060030040980401012044120360100404c02008098240901d04c420100182201443048150220901d050c200849924088110480e8262102300402020010220ec0200808006088180100105a218240ac02008098240901b0481203a0988408c0200809804010120441203408824074430481698849010004010200000009483048150020101504c4201a098840941310810006088020040202601004048010080980401013048120360902406c020080a8262102504c4204a218240b44304815882010000081103
  | 4, 3 => 0x28860903504c420440882407443048150220901d1081200
  | 5, 0 => 0x1022060000000c00828820008010240900402003044040062080000c810000000000004104080020881d408120000188200004104080080881800c410600102206004304098240901d04c420000000005511008040000000000c11030018020400410418002088180000000a09884020040440c00800828000000300000006000000180082083000c0102000000060020440c0060882b104020000218205502048000060880000c11030000000e0000001400000045350020100000004001004080000004504c42010018220600000005882010000000004a610240150204804006088180080102a4a0040a00310410000000030040202
  | 5, 1 => 0xe0043040800600815350020100188202002004080060880b0481203001002040010440d8240901800000010010220e0030441688609008000000400202206003004080000001000c4105620804015120080000000018000000500100204000000080000001000000080018020541310802a240100800c810500180205413108028262102000c41070018220b41310806826210080000003a4082402000000100000001000c010280a00400003104000000003800c4104001802040000000c00620832048020000100205443048000000002800000020018220a000000180062083800000030000000600000020006208200104106
  | 5, 2 => 0x400848818008010200000002004244129280100000c4106001022060020040800620820008110300000009413108000000002d40812000000000400000014000000300101103002082040010440d8220900d04c4201000822060030040a9820900000801020000000744304800000000100000002a2182401494008040060882534062010000000e004104180082081000000060000000a0020441c0082083000c110500082206002004080000002000c1101601004040040441a826210080000000a098840200100408006208280000000a09884000031040000600812048020000192208002004080040081000c1107
  | 5, 3 => 0x180204c0200808004008100000008001802054d01880400600815150020100182206000000040082882000c1103001822020041041c000000200104106a69004020040440e8860902801011030000000541320802928010000000005001822020030441a12841000000000600000004c120480c0080081000000010010020549100800000000200000006408824060000000c0060081000801020000000800100408000000180000004001022060020040a88609000010010500000000000000040000000d10c120000082203443048040060882800000060020220e00200408000000400000000a0a184000020441c006208080104107
  | 5, 4 => 0xa21824020041041a8860900000c1105a29004020010440c0000001504c420100080200003004080080883801011030020820c000000080000003800c110300182208000000140000002000401000018220e0000001000000018010410200000002c010080a8262100800000040000000f413108100000001800c110300208204812008028860900000c0102001882000031041c0000002000c4107a21024000020040800000010008010200180205443048040000003544402000000000c0020440c0000002424c820000000008003204000000000001011070018220a0030441c0000001000c41060000000a003004080000004504c4200
  | 5, 5 => 0x1822060030440c004008100000002a418240081200800006008100000003001002040020040a0040101000c910100188201501048000020081000c0102a0988409444048000082882000c0102001002040000000c0060883d10c120000000008003044069220100000000040000000e0010440c00820810000000360882403094208000000002d10c1205002082040040041400820810000000384a10402000000100064082d10c120100180204000000180000000000c0102000000060000000e0a8210080000005a0988402c4100800004008100041103a218240a000000080040081000c1100a218240000000002826210000000003
  | 5, 6 => 0x1802040000001c004008100000003001022060000000c0020881b04812030018020400000012826210220441203001882080030440c0000003510c12050000000c0000000e8840900510c1200a6004400852108000060882800c1107a610a40144304800000000443100200a21824020041041e8860903000c410500000003443048140060880d1500205000000020030440e8262100800c110300182206000000140082081000c1103002002040040441c00000028010410200180204003044190240100d10c120500000000000000100040881800c1103002082054d100804006208200080102208804000030440c006008100080102
  | 5, 7 => 0x18820e00104404000000080104102001882000020440c0062082415042000000000c002004080040081504c4201a09884020031041800400810000000600182208003044120280100000c010284a104020030440e9220100d20c120500182202000000080060081000c4106a890040200200408006088300000002a0988408000000000000001800811030020220e0000001c0000001531052000018820e00000014006208280000004a680c4020000000d00201010000000700000009443048040000001000c4107609024060000000288609030000000600200204004104180082083800000040020220c003044140000000000c1101
  | 5, 8 => 0x10000000080062083000c1107001082034430480000620835408120000182209443048140082882000000076090240744204800006208300081103a21824020032041400820833048120300182202000000140000002800c4106001802040010441c0086081000c11070020220e004004080040881b0080202000000040030441c0000002801001020010a2020030440c0060882000000020000000800424408000000100081103a218240a00000020004088180000004001022060020440e826210000000007a218240200000008006208280000008a218240b442048018040101001011070008220600000010004008100101103
  | 5, 9 => 0x20820c0030040aa24010000081103429084020000000c0060881800811030020020a0020040800408838010010400180204000000180000003800c8105609024060030441c000000280000001002082054d400804000000451500201001022060000000c000000200081103001022060042440c00408818010c100001002054c0088000060081000c410000208204000000080000002800c110420880402000000080060882000c41000000000a00000008000000100109102001022074810480292201000000000400200204003104100082081000c41040000000a000000100080082b104020000212208004344040020081000c1103
  | 5, 10 => 0x8220e000000000000001000c11050000000541310804008088300000004a4a004020000000800000020008110300188202000000029060900000000050010220600300408000000280081103000000080040440c000000200000002a09884014d0188040000001000c410000100205501048000080081000c0102000802054c4248080060081510c120000080204000000068262102000c1103000000060020440c0062083000000040000000c0030440c0082882000c410580a00403491008040000001800000064090040000000018000000400080102001802050431081d88201000000000140900402000000140060081000c4104
  | 5, 11 => 0x620804000030440c000000280000007001822020040440c006208200000002001802040000000c0080883800811030000000c0000001000000000000000200102206003044100000001001091020021820501400806826210000041103000000000000000c008608300081107a4a00400002004090a42100800000020021220600000020000000454081201a2182401494008040082083800c0102a40824020000000400000028000000200080205443048000060881d24402010020a20344304804006088180041107000000014430481a88609000008010200000010c0200808008008100100104a0988402002004080040081520c1200
  | 5, 12 => 0x1882080032042282621020000000300000005094208040000004504c42010010220750204804002088180000006000000100020440c000000180109103a890040200000000004088180081107002002040020440e9a401008000000400102206004104098220900b04812030018820a000000140000002540812000018220c00430418004088180000000000000100000000e886090000101107a6004400000000098820100000000060018820a0020040800000010000000600208206003204200000001b0080202a218240000000020008088180000007000000020041041c0040081000c01020000000a852108040000002800c0102
  | 5, 13 => 0x10220600300408004008100000007000000060000001400620800000000060100404000000168262102504c42000018220c0020440c0060882000c11030000000e0000001400400810004010200000004004104080020881d10c12010000000d09420800004088180080102001802040030440c000000000000004000000040020440c00608834150420100000006002004098240901d40c1200a2900400000000169220100000c010200180204001004090020101000000070010220744304800000000280081103001902000031040400808838000000400180204003044140000001000c01020020820d413108040086083000c0102
  | 5, 14 => 0x40020040800200815110120000180204000000180082083000c010200100204003044000000001001041020018020400000004008008100000005a60824000041040a928010000081107000000060041041800000033044120100180204c02008080000000510c120500000006004004140000003510c1200a4a004020042440c008208100000003a8880403413108100042083800000020000000600310410006008100000004001802054430481400200810008110300000008004244080086083000c110300180204002004080062080800c4106a098840200000022826210080041101001822060000000e980110000000003
  | 5, 15 => 0x20820f48104806a0209008004110300180204000000210240100800000080018820000000008008088380109104001822020040441c0000001000000050018220881200802886090000000003001822060030441c006088180000003001802040030040aa04090000040102000000020043040000620808010c1060000000e0031040502401000000000000182206003044000060081504c4200429084020020040a0040101000000060020220e000000180000002d10c1201000802040031041800000008000000600000006003104180060881800c01020018220000424408000000300000004a210240000310412826210080000005
  | 5, 16 => 0x40020440c008208132085200000000040030440c00860830000000600000002002004080040883b04812030000000e000000040064080510812000000000d4c2148000000002800000040020820ec120480d0a4210000109103000000054430480000400810010c1020018820e0000000c0000003000c010200182200003004080020883800000040000000a0000000c0040883c250820100102206000000140062083000811030020020000400416922010000000007000000000030440c006088280104106001802040020440c8220100800000040018220e003004080062080001011060020820c00300408000000400081103
  | 5, 17 => 0xd4430480000608838000000200000000411008020a82100000c01020000000600000010008008100080100002082040010440c006088000000003000000020020440c0082083000000070018820d4420480000000000008010200188201413108000060882800000050000000e0000001800620838000000000212204004304018040101304412010021820c00000010006208242508200001002054c4148000000000000c410000000004c120480c00800810000000400188202004044180040881800c1105000000040041040800620828010410200100204003044129a03100801041070008220600000000008088351081200
  | 5, 18 => 0xa620a40000410408000000280000006001882020042440c006088280000004a098840200304404006008154081200000000060030440400608835148020100080204000000029842900000c1100000000100032040000000018000000100000005443048050a42100204412030000000c0010441c0060881c10c42076088240281200800004088000000002a600440141320800006088030080202001822094d2008040060081000c4105608824020000000c0082083000c1107a2102400c02008080064080000801020020a2080000000e9842900000c110460100405054108050a42100300802020020220e003004080062082000c1105
  | 5, 19 => 0xa09884020000000a9884901800000010000000400000004008288252041200002002040042440c000000300100105001822060030440e928010000000008a4a00400c120480c0000001800c410700080200001004080000002000c11060000000a00300408000000100109104000000100000000e028010000000004001002040020440d8040101000401020000000c0040440e0a8210051500200a0988402000000180000002c0500201a2182400c120480e9a20100800c110500190200003104029a03100d04c4201000000000031041c00400810010110300102206000000040060883000c41056088240200000022128410000000003
  | 5, 20 => 0x30440c000000200109104a60044000010441c0082083000c11000020820e00304400000000400000003a621240400304412886090321484201
  | 6, 0 => 0x60020440400000040010510500000008000000100000002001041060000000800000008006088000000004000000040000000800000028000a10100000005494008040082081000c41070000000a00410408000000180000002000042000000001c00000028000000600000004000000080000001000000060000000a000000129a031008000000400000006000000040060081000000050018820c0000001c00000010000000300188200000000180000003800000050018220e00304400006208380000005000000060000000c004208000000002000000080000001400000010000000500004202002044000000003000c4104
  | 6, 1 => 0x20000000800000000004110700000008000000180000004000c1106001802040000000c0060882000c11070000000000200400004088180000004000000014c0088000000002800c11050000000c002144040000000000000020001c2020000000800000040000000300014200000000140000002800000070000c202000000080000002800c11040000000e000000080000001000000080020220c004104040000002000c110600210202003104000005080000c41070000000c00410418000000000040100001082020020440c00000030008010200000004003104050240100800c1103000000080000001c000000100104100
  | 6, 2 => 0x3104000007080000000050018220a0000000800608808000a100000000060000000ea240100800000040000000e000000180084880800000050000000800000008002088000000005000000060000000c000000280084107000000000020040800000038000000300182206003044040000003000000050018220a000000080000000000000020000000a00000008000000180000005000000040000000800608838000000400000002000284040000001000c11010018820800000014000000300000003000000060000000c0000001800000010018220600100408006208000000002000000040000000c0001080000c1105
  | 6, 3 => 0x60000000c000000280000005000000080000001c0000002d1480201001022060040441800030808000000300000008004244080062082800c11000000000800000018000000100000001001902014d2008040000001000000050020220c00000018008008052440201000000080000001000608818000000400100204004104180000001000c11010000000e00000008000000300000008000000115110080400608830000000600000006000000100000001800c1106a098840200000008000000000100101000000060020440c00828800000000200000004000000080062083800000000000000e0000000c0000000000c1100
  | 6, 4 => 0x800304410000000100000003000822020000000c0082080000000030000000c0000001400408818000000580a004000000001000010808000000300000004000000080042080800c11010000000600214400006088000000002a4a0040200000014000508000104102001822060000001000000020000000600000002411008000000002800000060020a20200000018008008100000007000000060000000c0000001800c010200004200003104100000001000c41010000000a00000002886090080085101000000040000000c0000004000000040018220b501048000060880800c91010008020400000014004008100006101
  | 6, 5 => 0xe0000000c0000000800c01000000000c000000100000004214842000000000e0000000800620828010c1000000000e004044040000001d3440201000000000031440400000020000000000004200001004000060081000000060000000c00000008000000300000007000000040000000800808818000000300000008000000140000003000801020000000200028404004008100000002001822020000000c0000000000000020010220600000008000000400100102000000020000000282621000000000800000010000000100000001800c41000010a2020030440c0000004000000040000000a00028400000000100000003
  | 6, 6 => 0x188208000000080060880800000020000c202000000100000001000c110100102206000000100000003800000000020020a000000140000001800000020000000e00000020000000180000001000000040020040800000028004010000000008001044050240100800000040000000e00000004006088380101100000000060000000800000000010410300000002000000180060883530852000000000400200408000000200109100001022060000000800620800000000300000004000000090a421000000000200188200000000000000000800000020000000c000000140062080000c11070000000400000004006088000000006
  | 6, 7 => 0xe003104000040081000000040000000a00310400000000180000002000000040000000c0040881800000030000000c00000010000000380000003208804020042440c00000040000000300000005502048000000002800c1106000000040030441c0040880000401000000000a00000008000000400000005000000100020441c0000001000000010000000a0010440c0084882800000050000000a00000008006088080000002a6082400000000180040881800000060000000750104804006208353480201001022060000001400000000000000200108202000000180040881800c11030001420200048404000000180000008
  | 6, 8 => 0x3104040009080000c110100000008000000100000002001041070000000a0000000800000010000000200000002001044040060880000000050000000e003044061284100001081010000000a0030440c00620800000a1010000000c000000080000002000000030010a200004004000000003000000050018220f4c414800000000180000006001022060000000c0080081000000050000000a003104000000002800121000020820c0000001c00000020010410784a10400000000140080081000c41000000000400430400006208200000002001002040000000c0000000800000020000000600000008000000100000002
  | 6, 9 => 0xc0010040a8a80100000000020000000c000000140000004000c110600000006000000140062080c15042000018220800000004000000380000005000000040020440c00000020000000500000008002144000000001000c410600182208000000100082083000c110300108203481048000060881800c41060000000c0000000800000018000000582a08400003004080080880a14842010000000e0000000c00000018000000500000006000000180064880800000030000000e0000000c0000002801011070018a2020020440c0000001800c110100000006000000040000000801001000018220000434404000000280000001
  | 6, 10 => 0xe000000080060880000c1103a2202400000000000000001800121010000000a0040441c0000003800c11000000000e0030440c006088200000000000000100000001c00010800000e10100000008000000180000003800c11000000000800000020006088000006101000000040000000c006088080081107001822020000000800000010000000200000000000000140040081000c41000021a20200000008000000200000008000000080000000c0000001000c41000000001000410404004208000000003000000060000001800000008000e101002122020000000400840800000000500000008000000080003080d2041201
  | 6, 11 => 0x82206002004080000001801011060000000c003104100064080000000070000000a0000000c00000030008110300000010000184000000001800000020000000e000000080060880c250820100000010000000080000001000c410000000008000000100060880800c41040000000c0000000c00820830000000500212202000000180000001800000040020820e0000001c00000038000a10000000011491008000000002000c11060020220f5020480400000030000000200000011511008028840900000c4100000000060000000c000000300000006001022060000000692201008000000500000006000000100000001000c1100
  | 6, 12 => 0x212201054108040000001000c0102000000060000000400400810000e1010000000600000008000000100000006000000000000000c00030808000000400000004000000000000003800c41010000000600310404006208380000003000000080000001400400810008410000000010000000040000002801041070000000c004304080084080000000030018220f4c00880000000020000000400000006000000040007080d15002010000000c0020440c0062082000000060000000c004004080003080800000030000000a0000000c00608828000000300000002004304000062083000121010018020400304418000000000000003
  | 6, 13 => 0x80000000c000000100085101002082040030040800000040000a10100182200000000000062080000000040000000c00000018004088180000005001822060030440000000038000000100000006003004000000000800121000018820a00000008000000200041103001882000000000000000038008510100100200003104040007080000000020000000a0043040c0000002000000040020820c0030441400400810000000200000004000084040000002800c41040000000c000000080000001800c41070020820e0031040000000028000000600000007481048040000003800c1101000000040000000c000000180080101
  | 6, 14 => 0x80a0040000000008000000100000004000000040000000c0000003800061000000000a003004080000001000c1107001882000031040000000000000210000000010000000000060881d30022000000000400000014000000080104107000000060000000c000000280000007001822080000001800000010000000000182202000000100000001800000020000000c0000000a8a40100000000040000000a002044040000002800c110400014202000000200000004000000040000000e0000000c000000280000003000000060030040800000030000000200180204003044140064080000c41050000000c00410418008008100101103
  | 6, 15 => 0x182206003044040000002000c11000000000a00000010000000300104106000000040000000c0000000000000020000000e0041041800000018010410100188200c11048040005080800021010000000c000000100082880904402000008220600000014000000100000006001802040000000c0001080000c11040018020400000010000000180101103000000094131080000090808000a100000242020040441c0060880000000030000000a0000001c8220100800000050000c2020000000800620808000000200000002000000168a80100d40412000000000c000084040060881800c41060000000400000014004088000080102
  | 6, 16 => 0x80080883800c11030021220600000018000000200000003001882000000002000828808000210000000006000000080000003000000020000000c000000080040081000000030000000400000020000000180000003001882028521080400408800000000600000006004204040062080d1480201000042020000000000000018004010200000010000000080005080800000030000000a000000180020080800c11070020220c0040441c00868808000a101000000060020440c00000038000000200000006000000180000003800000030000000e00000010000000300000002001082000004840000000018000a100
  | 6, 17 => 0x1882080000000c00030808008110300000006003104100000002000000050000000600404404000000180000002a810240141310800000508000000004000000060000001800000008000000300000004000000100062880800000070018220a002044040000000800000030000000c000000029820900000411010000000d0140080000000020000000200080204000000100000004000c11030020820c0000000400000030010810000192202000000100042080405002010000000c000184000000001000021000000000e0000000c0064880800000000018220c0010440c0000002000c4101a610a40000000020000000400000005
  | 6, 18 => 0xe004104040000001800c41000000000c00000010000000380000000000000080000001c000000100000006000000080000001400820838000000600004200000484040000002800c41040000000400000004008208380104107000000080000840000000018000610000000009501048040000003800c41000020020a0000000c000000300101106000000080004840000000038010410700000004004044180040081000000030018820a00000014006088000000006000000040000000c006208000000002001822080021040400620800000e1000000000c0030040800000018000e1010000000600300408000000400000002
  | 6, 19 => 0xe0000000c0000000800000030000000c0000000800000038000000700000006003104100000001001011060000000c0001840000000010000000300000005452008040060881801081000018820000000008000000200041103000000020000000c0000001000000020000000e0020440c000000180000005000000040000000c0084880801011030000000a0010440c000000200000006000000040041041c0000004000000060000000e0000002000000038000000600102206000000140060081000000070000000400000004006088300000000a620a40000028400000000100000001000000060000001c000000280000007
  | 6, 20 => 0x7512008000000003000000050000000a000000080000002000c010200182200000000040000004000c010200000008003004000062080800021000018820a00324404004208380000005000000100000000c000000100000001000000100000000800000018000000582a0840085210804000000454081200001822080000001c00000018000000800004200812008020280100800000060000000e00304404006088380000003a4082402000000000000001000000050000000600000010000000153002200a81024020000000c00848800000000800182206000000000000000800000030000000600000010000000300012101
  | 6, 21 => 0xe00028404000000300000002000000040000000c0000003000000020000000200028404004008100000006000000020000000c006088080000003a098840200000014004008100000003000000040000000e922010000000004001822000000000800000018010410600108202003044180062082800c8100000000060000000ea220100000c11060000000a000000100040081000000020000000400000008006208000000004000000060031041000000040010410700000004000000180000000800c1103001882020000000c0040081000000030000000e0020440c0000002000000070020220e00200408000000200080102
  | 6, 22 => 0x40000001800000020000000200000008000000140009080000000070010a2034d4008040000004000000060018220c0000000800000018000000300182206000000200000004000000030000000c004244000020880000c410400000009452008000000003800c01020000000e0030441000400810000000300000004002044000000000800c41040000000c0030440c0000000000c4106000042014910080400000020000000100024200000000140000000800000030000000600000008008488200000008000000060000001688609000000210000182202000000140062080800c41070018820800000008000000180080102
  | 6, 23 => 0x4003204000060081544402010000000a003044000080883800000030000000c0000000c0040881d04c420000000000000484040000001000000080021020000000004006008100000003001822000000000800000018000000500180205512008000000003d4081201000000040000000c0000001000000060000000000000014000000300000004000000100000000800000028010c1000000000e0000001c0005080001041020002420151200804000000300000007000000060000001c000000200000005000000060000000692201000000000100000006004244040000001800000040000000600000016128410080000007
  | 6, 24 => 0x60041040c00208808000000600000002003004080000000800801020000000a003044000060882000c110100182206000000100000000000c1101001802000030441c000000200000004000000040000001e028010080000002000000040000000800000038000000300188202000000169020900800c4100a48804000000001e0a82100800000050000000a000000040000003800c110000000006000184040000002800000050000000a00000018000000180000004a4a0040151100800008088000000002002082000000001800800800000000300208204000000150240100800000020000000d49100804000000180081103
  | 6, 25 => 0xa608240150204800000708000109104002022060000000c0040883800000080000000e000000180080082800801000018020400000000000000280000002000000100000001c0060883000000060020820d501048000000002000c410500182202000000140000002000000060000000a0030441400000020000a10100000004004304000000003800000070000000a0000001400000030010c1030018820a0040440000000030000000200000004000000000000001800000050000000400304410000000100000007000000080000001000000040000000200000002000000080000002800000030010820e0030441c0062080000c4100
  | 6, 26 => 0x40000000c00400800000000500208202002044040000001000000020000000e000000080000002000c11010000000c000000000000002800000050018020400204404006008100000006000000060000000c00000020010910000180204000384040040081544802010000000a000000180000003800000040000000a0020040800000008000610142908402000000040000001800000020010220e00310400000000380000002000000080030440400408800010110600000004002044000000003800021002088040000000018008088180041103002082000000001c0000003000000020000000600000004006088280000005
  | 6, 27 => 0x4004104180007080000401000000000f4c214800000000380012101000000000020440c00000010000000800000010003204000000001800000050000000685210800006208200000000000000040000001c0000003800000030000000549400804002008000000003000000060030440000000020010c100a81024020000000800000010000000600182202000000200000003000000050000000c0000001c006208280000004000802040000000e9a03100800c1106001002020000000a9220100800121000000000800000010000000100000001001022060020440ea220100800c410100182202000000080000001000c5101
  | 6, 28 => 0x182202000000140000001000000060018220000300408000000100000005001802040000001000808808000000400000008000000080000000000000020000000e000000100000002800c11030000000400000014000000400105100000000064110080400000010000000300000004000000140060881800000020000000e0000000800860800000e10000000006002004080080883000c110400000004000000100020881800c410100000006003104040000000000c410100000004000000180005080000000030000000e0000000aa020900800c41000000000600410418000000180012101001882000000000c000308000000002
  | 6, 29 => 0x21a203491008000000001800c1100a620a40000000008004288000000002001882000000001c006488080000002000000060030441400000018000000300100204000000080001080800000010000000a00310400000000380000002000000100000000c0042080800c11010018820800000008000000300000007a09884020000000c00000010000000200182206000000000000002000000030000000c0031040400000010000000200000004004204040000001801011000000000a0000000c0062082000000040000000e000000180000000800c110100190200000000080000001000000030020a20200000008000000180000006
  | 6, 30 => 0xe0002840000000020000000300014203443048040062080000000020020220600400404006008100000006000000080000001c002008000000007000000080000000800000020000000400000004002004080000000000c4101000000060030441400808830010410700000010000000080000003000c010000000006004044180000001800000030020820d512008069a401008000a1010000000e00028404000000180000006000000000000001800608820000000700014202004044040000001800000030010220e000000180000001800c11030018820a004104080000000425082000000000685210804000000180000005
  | 6, 31 => 0x600424404000000400000007a2182400003044040000003800000020000000a002104000000004000c41050000c2020003840400400810000a100000000040040441800828820000000300000008001044040042083d04c4201002002000000000d02401008000610120880402003104000000000000000020000000c0000001400000010000000000000008000000100000002800000010020820e00048404000000280000002001002040020440c00620808010c102a40824000000001c00000035404120182a084000000000800010808000000200000002000000140060880000021000008220600000008000000200100102
  | 6, 32 => 0xe000000090a421008000000300100204000000180000001800000000000000000304418000000280000000000000040000000c000000280000002000000060030441400820810000000100000002000000080000002800c4100001822020000001c004088053440201001902000000000c000000180000007000142030942080000000018000000700000006003104040000001800000060000000000400408000000280000003000000000000001c0000001801051000000000f094208040000001000c11000018220a0000000c0000001800c110100000004000384000000002000000040000000a00000014004088180000006
  | 6, 33 => 0x1000000038008110300000002000000080000000000000030020220000000004000000200000003000000000000001000000018000610100100201494008040080883800c1101000000080030441400620808000000300024200000000080000000000000040000000c0000001c006088280000000001882020041041a9020900800c0102000000040000000800000010004010182a08402000000100062083000c01020000000400000010000000100000002002002000030440c00620828000e10000218200000000000000002000000030000000e000284000003080800c11010000000741310804000000154081201
  | 6, 34 => 0x1922020000001400000020010410600182202000184040000003000000020021020000310414000000180000005001822020000001c000000280000002001822060000000c0020881800000070000000e000000180062080000c11060000000e00430400000000153406201000000060000001c0000003800c4105001002040000000c000000300000002000000040031041c0062082800000030000000c0000000c0000000800c410000102202000000080060880800c1101000000060031041c8220100000c41010020020200000020000000100000002000000040000000c0084882000000030018220e00000010004088180000002
  | 6, 35 => 0x80030440c000000100000001000042000000000c00848820000000600102206002004080000001000000030000000e000000100000002000000010020220c000484040062082800c1100000000054c21480000600800000000600000006000000200000001000c410100000004852108000000003000000060000000e0000001400090800000000000000006000000140000002800801020000000600000008000000100000002000000000030440c0000001000000040000000a0000000400050808000000600000003094208069280100000c41000000000000000008000000200000003000000040000000c006088180040102
  | 6, 36 => 0x20a2020000000000000028008110000000006000000200000002000000020000000e0000001c00000018000000300000004003044140000000800c0102001022020000000c000000000000007000000000031041000000018000000800014200000000040000001800c11000001c2000041040c0000002000000030000000a00000008000508000000001000000100030040800408818000000500102200000484040000002800000030000000e000000080000003800c4101a4082402000000140000001800c110582a084020031040000000030000000200080204000000180000000800000050000000400000008006088080006101
  | 6, 37 => 0x6000484000000002510c12010000000600000018006208200000004000000040000000c0084882000841010000000000000004006088280012101000142000000000c0000001800811030018820000000018000000080000006000000000000001c00000040010d101000802000000000400070800000000200000006000000100000003800c0102001882000010440c000000100000002000000074d2008040000002001091000000000400310410000000400000003000000080000000c0062082000000000000000c000084000040881800841000000000a000000080000003800000050000000000000018006088280000002
  | 6, 38 => 0x6004204040000003800c01020008220600000008000000100000002000000100030040a9020900000811000000000c000000000000003800c11050000001109420804000000200000004000000100030440000000020008010200182200000000000000002000c810000000004000000180060880800000070000000c0000000c00000020000000500000008000284040000001000000030000000e00000000000000380000004001802040010040000000010004110300188200000000180084080515002000019220200214404000908000000003a680c4020000001000000028008110100102206000000000040881800c4100
  | 6, 39 => 0x20820400000018000000200000002000242000041041c0000003000c410100188200003044000082083800c410700000010003004080000002800000060002420000000000006088180000006000000040000000c0060883000c1105002082020000000a9a20100800c11010018220200324404006088080081103001882000001840000000040000e1010000000a003004080062082000811030001c202000184040084080000000050000000400310400008288200000003000000040000000c0000000000000060000000e0010440c0000002800c010200218204003104000060882000000060000000600000008000000100000008
  | 6, 40 => 0x60000001400000030010d1010002420200404406886090000000002001002000000000800000030000000200000000003104140000001000000080021a202000000180062080800000020000000a00000008006088000000006000000060000000000000038000000100180204003044040064080000c81000000000a00310404006088000000003000000060030040800600800000000400000010000000080084880800c1104000000060031041c00050800000000600024202000000200060881800c41010020820c000000180040880000c110400182200000000080040080800000030000000400018400000000000000003
  | 6, 41 => 0x18a2020000000c004288080000004001882000000001c00620808001210000000002000000040000001000c110000102200000000080000001000c41050000c2000000001c0000003800c410400182202004244040005080800c110100000004000000100000001a0480200000000080000001c0000001510c1200a218240200000008000000080000003001822000030040800608808000000400182202000000168a8010080000003001882020030441400000030000a1000000000400310400006088080105104000000100000001c00000028000000200000006000000100000001800000040000000400000010000000400000002
  | 6, 42 => 0x60000840000608828000000300102206000000180000002800c11030018820c0004840000208818000a1010000000a000000080000001800121010000000c00000020000000100000001000000060000001c00000010000e1000001c2020004840000000008000000600000004000000128a40100000c11010000000e00018404000000300000000001882020020440c0000004000c010200000004000000040060081000000030000000000000004002088080000005000042020040441c000908080101107000000040000000800820810000610000000004000000100000000000000010018220000000008008488000000002
  | 6, 43 => 0xc000000200000004000000060030040800000028000000740900402000000140000003000811030000000e00008404000000080000002000000040020440c0000004000c1101000000060000001000000020008110300024202000284000000002800000050000000000000008000000100000006000000060031041c00000028000000300182200000000080000004000000020000000400310400000000200040102000000040000001a928010000105104000000080000000a02801000000000100000004003204000062080000c41000000000e000000080042880800c4101000000080000001000000030000a101
  | 6, 44 => 0x2000000080000003800c1101a4a004000042441400000028010810100000006000000080060883800000030000420000310404000000300000003000000080030440682621008000000300218206003044180000002800000030018820c0000001c00848810000000200180204000000040000001000021000000000000000000004008100000002000000040000001c000908000000002001822000031041c00000018000000100188200000000100000001800811030000000200000018000000100000008001802040020440c00608820010c100000000000000000c006088080000004409004000000000c0000000d10c1200
  | 6, 45 => 0xc000000080060882800000020000000e000000040005080000061000010220745200804000000200000005000000000000000c006088180105101001822000030441c0000003d35002010000000c003044140060081000c51010000000b4430480400000020008410100182200000000040000002000021010000000a0000000c0000001001091050000000600000000000000180000002001922020000000c00400810000a1000000000a0000000c000000300000005002122060031041800408818010110300080204000000100000002000000020000000c000284040000004310402000010020400310404000000080000003
  | 6, 46 => 0x4000000140003080000000070021220200000008000000200000005002122000020040800000000000000340900402001044040000003d210120100000000003044000000001000c11070000000e00000008000000100000002000000060031040400000010000000300000008000000140000002800061010000000a000000100000002800c11030000000101400804000000280000005000000060000000c000000100104102000000080000001c00000000000000400000006000000080000002800000000000000a004144040062082000c01020000000e0031041ea0409000000000000000004000000200000002000c0102
  | 6, 47 => 0xc0030440c0000001800811030000000800310400008608000000008001802040030440c000000100000001001802040041041c0040080000000040020220e003044040000003000c01020000000600424404000000000000000000822020000000c0040081000000070000000a000000040060881800000040000000a00000000000000000012100000000074940080000000028000000500014200000000040007080000c41060000000a000000100000001800c41000000000a0000002000000038000000300000006000000169280100800000030000000c000000040060882800000020000420200314404006088180000004
  | 6, 48 => 0xa000000080040880800c1101a2a00400000000180000001800c4104000000060000000aa240100000000020000000400310418000000100000002000000020000000c00000028000000600000008003004080000001000000010020220000000020006088200000002000000080000000c00000028000000200000002003104000000001800c1101000000080020440c00000018000000400000006000000080060880001041000000000400000010008208380000008000242020042440400000018000000200000006000000180062080800000030000c202000000140000002000000030010220600310404000000180000008
  | 6, 49 => 0xa1000019020149100800000000000000008000000060000000d024010000000008a21824000041041a9a8010080000008000000095110080000000038010d1010000000c00000022a040900800000010000000400000004004088180000003409004000000000800000040000000300000010000000140000002000000060000000a0000000c0000001504c420000000004002004000000001800c4101
  | 7, 0 => 0x18220000000000006008000000002002122020000000400000040000000200000002000000040000001001001010000000c0000000c0000000800000010000000400000014000000000000003001082000001840000000008000a101000000000021040400200808000000400000006003044040000001000000010000000c004044040000000800000050018a2020000000c000000100000004000000060000001800000018000000000000002000000180000004000c9101000000040000000400000040000000100000002000000040000001800c4100000000100000001c0000001800000000000000a0000001c000000080000003
  | 7, 1 => 0x180200000000180000001800c110100000004004044040000000800000070000000c000000080000001000000030000000a0000000c008288000000002000000080021040400000018000e1000000000600000000000000180000001000000080000001c000000180000000000000080000000c0000000800811000000000a000000180000001000061010000000c00000004000000380000006000000060000001400000018000000700000008000000040000000000000040000000c0000000c00000028000000700000004000000040000001000121010000000c000000180060880800000060000000e00000010006208000000000
  | 7, 2 => 0x2000000140000002800000030000c200000484000000000800000000000000e0000000c0009080800000060000000400000018000000300000003001082000000001400000000000610100000000000000080000001000000050000000c0000000400000000000000500102200000000080000001000000030000000e000000140084080000000020000000000000010004088080000004000000000000001c000000080000002000000000000000c000000280000003000000020000000c0000001800000070000000400000004000000100000003000000060000001800000028001210000000000000000000000001800c1100
  | 7, 3 => 0x80000000c00000040000e101000000040000000800000020000610100000004000000200001080000000030000000c0000001c0060880000c0100000242020000000c006408000000000000000040000000000000018010010000000004000000000009080000000010000c2000000001800000008000000100000000000000000000001800811010021a202000000200000000001091000000000400000004000000180040100000142020000000c008408000000002000802020000000c0000001801081010010020000000004000000080000003000000100000001c0000003800c41000020a20200018400000000080000002
  | 7, 4 => 0x20000000c0000003000000020000000c0000001800000010000000600102202000000080000003000021000000000e00000014000000080000003001902000010440000000030000000100014202000284000000001800000020000000e000000040000001000000010000000a000000000000003000c9101000042000000001400090800000000000000002000000000000001800000040000000c0000001c0000000000000030000001000000010004088000012101000000000000001c000000000080101001022000002840000000018010810100212200000000040000000000000010001420000000000008488080000003
  | 7, 5 => 0xe000000000000001000c4100000000040000000c00000010000000300208200000000080000000800000070000000e0000000c0020880800000040020820000324404000000180000000000000080000001c0000001000000040000000200008404008408080000001000000020000000c00000020000000600000006000484040000001000000000000000400000000000000080105100000142020000001800000010000e100002122020000001800000040000000100024202000000140000000000000010000000c0000000000010808000000000000000000000080000000000000000000000a00310404000000080000005
  | 7, 6 => 0x1000000008002008000080101000000020000000c000000100000004000242020000001400000018000000600102202000184000000000800000000000000000038404000000200000007000000060000000800030808000000500000008003204000084880800000020000000c000000080000001000000070000000c000000080000003000000060000000c0000001c0000003000000020000000400000004000000380000003000000000000000c000000180000001000000060000000c0000000800000000000000c000384000000000001051010000000400304404000000300000006000000000000000c000000200000007
  | 7, 7 => 0xc000284000000000001001010000000c000000100007080800000070000000e00028404000308080000000000000000000000800000028000000200014200000084000000002000000030008020000028404000000080000007000802020000000c0001080800000010000000c000000000000004000c410100000006000000080000000800000000000000600000008006088080000001000000020043440400000018000000000200200004144040000000000851000000000400000018000000300085100000000020000001800000008000000000000008000000000000004000000020000000800410404000508000000001
  | 7, 8 => 0xe00000014008008080000006001822020000000000000000000000200004202000000080000000000000040000000e000000180000001800c410100000008000284040020080800000030000000800000004000000100000002000000040000000c000000200000000000000060000001400808800000000300000006001044000000002800000080000000c00000010000000000000002000000020000000c00000030000000300082202004304000000004000021000000000e00000004000000300000002000000020000840400000018008510100000004000000180000000000000060000000e0040040000000020000e100
  | 7, 9 => 0x6000000200000000000000030000000e00000008000000280000003000000060000001800000018000000200000008000000080000003000000020000000800000014004208000000006000000020000000c00000020000a10000000004003104000042080000401000008220200000018000000000101101000000040000000000000038010410000000004000000040000001800c51010000000e00000014000000300000002000000040000000c0003080800000040000000e000000040000001800000020000000400000010000000100000001000000040000001800050808000a1000000000000000010000000180000000
  | 7, 10 => 0x200404000000300000002000000040000000c000000180000001000000100000000c0000001000061000000000c000000000000003000061010000000800000008000000100000002000000040000000c0000000800000040010a2000000000400420808000000500208202000000040000002800851010000000800018400000000100000002000000040000000c0000001000000020000c2000000000c000000000080100000000000000001c0000001000000020000000600000000000000180000002002002020000001800000008000000600000010000184000000001000000040000000800310400000508080000000
  | 7, 11 => 0x21020000028404000000100000002000000000000000000000038000000700210200000084000062880800000020001c2020000000c000000100000001000000020000001c0000000000021010000c2020000000800860800008510100000006001044000000000800000010000000400000018000000280000004000242000000000800010800000000400024200000000040000001000000040000c20200000000000000280000006000000000030440400000028000a100000000000000000800000030010d1010000000e0000001800000010000000800000006002044000040080000000030000000800000008000000300002100
  | 7, 12 => 0x4202004104000000000800000020000000200018400006208080000006000000000000000800000010000000500000000000000080000001800000030000000600028404000000300012101000000020000000c0000000800c110100000006000000040000001000000000000000600434404002088080000006000000060000000c000000000002100000000040000000400000038000000300000006000084040000001800000050000000c002044040000000000000030000000200000010000000000000000000000020002840000000028000000300000004000000140040080800000060000000200000018008088000000000
  | 7, 13 => 0x6000000140000000000c4100000000040000001400010800010410000000000000000000000000800000020000000e004104040000002800411010000000800310400000000100000003000000020000001c000000080000004001902000000840400400808000000500000010000000080000000000000000000000400000000000000180000001000000020000001800648808000000100000010004044040000001800121000000000c00314404000708080084101000000040000001400000018000a101000242000042040400000000008010000212200000000040000003000c41000000000c00000014008488000000005
  | 7, 14 => 0xa0000000c0000001000811010020a200000000040000001000000000000000400000018000000080000002000000060000000400820808000000800004202000000080000000800000050000000c0000000800000030000000200082200000000200000001800000000000000a0000000c0000000800841010001420200304400006008000000000000000060000000c0000002000000030000420000000020000000000000004000000020000000000000018001210100000004000000000001080800000030000000a0000001800428800000610000000006004244040005080000000030000c20200000008000000200000002
  | 7, 15 => 0x2000000040000003000000080000000c00310400000000200000004000000040000000c0000001000000000000000c0000001800000018000000100202200000000180000000000000060000000000000000000000100000006000000080000001c00000010000000100218200000000180009080000000060000c2020000000c0000002800000060000000c000000080000001000000010000000e00000004000000000000007000000060000000800000028000000300000004000000000000001800000010000000c000000080082880000811000000000000000008000000280085101001822020000000c000708000000007
  | 7, 16 => 0x60000000c0042880000000050000000e00000008006088080084100000000060042440000000010000000100000004004004000000000000000070000000e0000000c000000380000002000000060002840000000038000000300000004000000080000001000121010000000400404400000508000000003000000000010040000000000010110100108202000000000000000000000050000000200000000000000180000006002182000000001400000028008110100000006000000040000000800000030000000c0000000c0082880800000020010a2020000000c0000000000000020000000600324404000000080000000
  | 7, 17 => 0x3000000020000000800420404000908000000007
  | 8, 0 => 0x20000000000000008000000100000000000000000000000800000000000000200000000000000080000000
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
  | 2 => 3
  | 3 => 65
  | 4 => 207
  | 5 => 538
  | 6 => 1131
  | 7 => 509
  | 8 => 35
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 6
  | 4 => 198
  | 5 => 1295
  | 6 => 3177
  | 7 => 1094
  | 8 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction2.dom, Restriction2.roots, Restriction2.goal, 7), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 6), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 365, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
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
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 312 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_312 : ∀ i, 312 ≤ i → i < 324 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 336 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 348 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_348 : ∀ i, 348 ≤ i → i < 360 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 365 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 360 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 365 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split (range_split tagChecked_84 tagChecked_96) (range_split tagChecked_108 tagChecked_120)) (range_split (range_split tagChecked_132 tagChecked_144) (range_split tagChecked_156 tagChecked_168)))) (range_split (range_split (range_split (range_split tagChecked_180 tagChecked_192) (range_split tagChecked_204 tagChecked_216)) (range_split (range_split tagChecked_228 tagChecked_240) (range_split tagChecked_252 tagChecked_264))) (range_split (range_split (range_split tagChecked_276 tagChecked_288) (range_split tagChecked_300 tagChecked_312)) (range_split (range_split tagChecked_324 tagChecked_336) (range_split tagChecked_348 tagChecked_360)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_60 : ∀ i, 60 ≤ i → i < 65 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 5 60 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 65 → dat.check 3 i = true := (range_split (range_split z3_0 (range_split z3_12 z3_24)) (range_split z3_36 (range_split z3_48 z3_60)))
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
private theorem z4_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_204 : ∀ i, 204 ≤ i → i < 207 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 204 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 207 → dat.check 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 (range_split z4_84 z4_96)))) (range_split (range_split (range_split z4_108 z4_120) (range_split z4_132 z4_144)) (range_split (range_split z4_156 z4_168) (range_split z4_180 (range_split z4_192 z4_204)))))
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 300 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_300 : ∀ i, 300 ≤ i → i < 312 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 300 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_312 : ∀ i, 312 ≤ i → i < 324 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_324 : ∀ i, 324 ≤ i → i < 336 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 324 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 348 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_348 : ∀ i, 348 ≤ i → i < 360 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 348 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 538 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 528 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 538 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 (range_split z5_72 z5_84)) (range_split z5_96 (range_split z5_108 z5_120)))) (range_split (range_split (range_split z5_132 z5_144) (range_split z5_156 (range_split z5_168 z5_180))) (range_split (range_split z5_192 (range_split z5_204 z5_216)) (range_split z5_228 (range_split z5_240 z5_252))))) (range_split (range_split (range_split (range_split z5_264 z5_276) (range_split z5_288 (range_split z5_300 z5_312))) (range_split (range_split z5_324 (range_split z5_336 z5_348)) (range_split z5_360 (range_split z5_372 z5_384)))) (range_split (range_split (range_split z5_396 (range_split z5_408 z5_420)) (range_split z5_432 (range_split z5_444 z5_456))) (range_split (range_split z5_468 (range_split z5_480 z5_492)) (range_split z5_504 (range_split z5_516 z5_528))))))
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
private theorem z6_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_744 : ∀ i, 744 ≤ i → i < 756 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_756 : ∀ i, 756 ≤ i → i < 768 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 756 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 780 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_780 : ∀ i, 780 ≤ i → i < 792 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 780 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_792 : ∀ i, 792 ≤ i → i < 804 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_804 : ∀ i, 804 ≤ i → i < 816 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 804 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 828 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_828 : ∀ i, 828 ≤ i → i < 840 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 828 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_840 : ∀ i, 840 ≤ i → i < 852 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_852 : ∀ i, 852 ≤ i → i < 864 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 852 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 876 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_876 : ∀ i, 876 ≤ i → i < 888 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 876 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_888 : ∀ i, 888 ≤ i → i < 900 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_900 : ∀ i, 900 ≤ i → i < 912 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 900 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 924 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_924 : ∀ i, 924 ≤ i → i < 936 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 924 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_936 : ∀ i, 936 ≤ i → i < 948 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_948 : ∀ i, 948 ≤ i → i < 960 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 948 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 972 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_972 : ∀ i, 972 ≤ i → i < 984 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 972 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_984 : ∀ i, 984 ≤ i → i < 996 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_996 : ∀ i, 996 ≤ i → i < 1008 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 996 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1020 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1020 : ∀ i, 1020 ≤ i → i < 1032 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1020 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1032 : ∀ i, 1032 ≤ i → i < 1044 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1044 : ∀ i, 1044 ≤ i → i < 1056 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1044 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1068 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1068 : ∀ i, 1068 ≤ i → i < 1080 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1068 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1080 : ∀ i, 1080 ≤ i → i < 1092 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1092 : ∀ i, 1092 ≤ i → i < 1104 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1092 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1116 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1116 : ∀ i, 1116 ≤ i → i < 1128 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1116 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1128 : ∀ i, 1128 ≤ i → i < 1131 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 3 1128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1131 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48))) (range_split (range_split z6_60 (range_split z6_72 z6_84)) (range_split z6_96 (range_split z6_108 z6_120)))) (range_split (range_split (range_split z6_132 (range_split z6_144 z6_156)) (range_split z6_168 (range_split z6_180 z6_192))) (range_split (range_split z6_204 (range_split z6_216 z6_228)) (range_split z6_240 (range_split z6_252 z6_264))))) (range_split (range_split (range_split (range_split z6_276 (range_split z6_288 z6_300)) (range_split z6_312 (range_split z6_324 z6_336))) (range_split (range_split z6_348 (range_split z6_360 z6_372)) (range_split z6_384 (range_split z6_396 z6_408)))) (range_split (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split z6_456 (range_split z6_468 z6_480))) (range_split (range_split z6_492 (range_split z6_504 z6_516)) (range_split z6_528 (range_split z6_540 z6_552)))))) (range_split (range_split (range_split (range_split (range_split z6_564 (range_split z6_576 z6_588)) (range_split z6_600 (range_split z6_612 z6_624))) (range_split (range_split z6_636 (range_split z6_648 z6_660)) (range_split z6_672 (range_split z6_684 z6_696)))) (range_split (range_split (range_split z6_708 (range_split z6_720 z6_732)) (range_split z6_744 (range_split z6_756 z6_768))) (range_split (range_split z6_780 (range_split z6_792 z6_804)) (range_split z6_816 (range_split z6_828 z6_840))))) (range_split (range_split (range_split (range_split z6_852 (range_split z6_864 z6_876)) (range_split z6_888 (range_split z6_900 z6_912))) (range_split (range_split z6_924 (range_split z6_936 z6_948)) (range_split z6_960 (range_split z6_972 z6_984)))) (range_split (range_split (range_split z6_996 (range_split z6_1008 z6_1020)) (range_split z6_1032 (range_split z6_1044 z6_1056))) (range_split (range_split z6_1068 (range_split z6_1080 z6_1092)) (range_split z6_1104 (range_split z6_1116 z6_1128)))))))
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
private theorem z7_360 : ∀ i, 360 ≤ i → i < 372 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_372 : ∀ i, 372 ≤ i → i < 384 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 396 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_396 : ∀ i, 396 ≤ i → i < 408 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_408 : ∀ i, 408 ≤ i → i < 420 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_420 : ∀ i, 420 ≤ i → i < 432 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 444 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_444 : ∀ i, 444 ≤ i → i < 456 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_456 : ∀ i, 456 ≤ i → i < 468 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_468 : ∀ i, 468 ≤ i → i < 480 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 492 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_492 : ∀ i, 492 ≤ i → i < 504 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_504 : ∀ i, 504 ≤ i → i < 509 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 504 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 509 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 z7_72) (range_split z7_84 (range_split z7_96 z7_108)))) (range_split (range_split (range_split z7_120 z7_132) (range_split z7_144 (range_split z7_156 z7_168))) (range_split (range_split z7_180 (range_split z7_192 z7_204)) (range_split z7_216 (range_split z7_228 z7_240))))) (range_split (range_split (range_split (range_split z7_252 z7_264) (range_split z7_276 (range_split z7_288 z7_300))) (range_split (range_split z7_312 (range_split z7_324 z7_336)) (range_split z7_348 (range_split z7_360 z7_372)))) (range_split (range_split (range_split z7_384 z7_396) (range_split z7_408 (range_split z7_420 z7_432))) (range_split (range_split z7_444 (range_split z7_456 z7_468)) (range_split z7_480 (range_split z7_492 z7_504))))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 11 24 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 35 → dat.check 8 i = true := (range_split z8_0 (range_split z8_12 z8_24))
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
end Restriction19
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0eae0eae0aaa0ece0a8a0e8e0a8a0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958311018522360492699998064329424640, 3, 11)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (317524101396768534278626126781850101920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [6, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115181

theorem PEqualNP.Outside.L_meta_115181 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524101396768534278626126781850101920 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524101396768534278626126781850101920 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524101396768534278626126781850101920 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524101396768534278626126781850101920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115181.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
