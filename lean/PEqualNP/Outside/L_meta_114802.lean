import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114802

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
def dom : Nat := 0xa0a00000a0a00000a0a00000a0a0000
def goal : Nat := 0xa0800000a0000000a00000008000000
def roots : List Nat := [272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (19, 27), (25, 27), (25, 57), (25, 89), (49, 57), (51, 59), (51, 115), (81, 89), (83, 91), (83, 115), (113, 115), (113, 121),
  (17, 27), (17, 57), (17, 59), (17, 89), (17, 91), (17, 115), (17, 121), (19, 123), (25, 123), (49, 123), (51, 123), (81, 123),
  (83, 123), (113, 123), (17, 123)]
def dictW : Nat → Nat
  | 0 => 0x8080000080800000000000000000000808000008000000080800000800000080800000000000008080000000000008000000080000000800000008000000202000002020000020200000202000000a0000000a0000000a0000000a000000000000a0a0000000000000a0a00000000000000000000a0a00000a0a0000
  | 1 => 0xa0800000a0800000000000000000000a080000080800000a08000008080000a080000000000000a08000000000000a0000000a0000000a0000000a000000a0000000a0000000000000000000000a000000000000000a0000000000000080800000808000008080000080800008080000080800000800000008000000
  | 2 => 0xa0a00000a0000000000000000000000a0a0000080800000a0a000008080000a0a0000080000000a0a000008000000a0a0000000000000a0a000000000000a0a0000000000000a00000000000000a0a0000000000000000000000000000a0800000a0800000a0800000a080000a0800000a0800000808000008080000
  | 3 => 0xa0a00000a0a00000a0a000000000000a0a00000a0a00000a0000000a000000a0a00000a0a00000a00000000000000a0a00000a0a00000808000008080000a0a00000a0a00000800000008000000a0a00000a0a00000000000000000000a0a00000a0000000a0a00000a000000a0a00000a0000000a0a000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xd6ff93dfbfffc6cff9c7c7ff07f
  | 1 => 0x200060010001802000300000000
  | 2 => 0xa401b09000300
  | 3 => 0x20006005200d84200030010000e
  | 4 => 0x40018008003000ac01b79480361
  | 5 => 0x4001800da03dc53006382600c70
  | 6 => 0x7001f00e003e0138063f2600c70
  | 7 => 0x7c01fe0e403e39c007c03c80fe1
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x95138008190000c8c58007037
  | 1 => 0xff60e81fed5d8ffd23307f95123
  | 2 => 0xffb1311ff1a0d3fdabb1ffb5763
  | 3 => 0xfff1f91ffdfddfff373a7fdf9bf
  | 4 => 0xffcdce9ff83903fffffffffdfeb
  | 5 => 0xfff1f91ffdfddfffbfbbffe6e74
  | 6 => 0xfffbfd7ffe3f23fffffffffeffc
  | 7 => 0xfffdff9ffffffffff7fe7ffdfeb
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xd4d894d65494f51694d51894ed1894a3d894d51864bd1894d55894d520c4d61894d59854fc9894d52244e51874d51cc4d51884dd1894d35894
  | 4, 0 => 0xd31214d518b4aea8c52541aa31280d51834d51890aea9262579aa312bed51895d5a8c4aff546257546240a0a3120406a89126b346257548b12baa31235d518922ea8c489754624ebaa31255
  | 5, 0 => 0xd51894
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xebb41218e8a0320bdf0423dfddf3f21fdb15fab0d9df6b43c4852c45bb39238abaa22cf6ba0fd3a496a5d0028cc8d86a85b81fcc80e848d372cd9ca363f5dd7a578c74fc48e6f69c1326db49
  | 4, 0 => 0xfeea872ced11c523e64503deddf3f21fd0567c69bf1131edbc96f124a1c3b45c9704cedd80c62db0761d6da5746c598a658ab76d62e7463358b2a6f251025d99270545c51cc5829a1b242218148e45df00cc10f6
  | 5, 0 => 0xddf3f21f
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
  ⟨dom, goal, roots, pairs, 32, 5, 124, widthAt, 1, 32, 0,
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
end Restriction1
namespace Restriction2
def dom : Nat := 0xaaaa000000000000aaaa00000000
def goal : Nat := 0xa888000000000000a88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909461935190179840, 35, 99)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xaaaa000000000000aaaa0000
def goal : Nat := 0xaa80000000000000a8800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xaaaa0000aaaa0000
def goal : Nat := 0xaa800000a8800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000
def goal : Nat := 0xaa880000aa800000aa800000a8800000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (19, 23), (19, 27), (21, 23), (21, 29), (25, 27), (25, 29), (25, 57), (25, 89), (49, 57), (51, 55), (51, 59), (51, 115),
  (53, 55), (53, 61), (81, 89), (83, 87), (83, 91), (83, 115), (85, 87), (85, 93), (113, 115), (113, 121), (117, 119), (117, 125),
  (17, 23), (17, 27), (17, 29), (17, 55), (17, 57), (17, 59), (17, 61), (17, 87), (17, 89), (17, 91), (17, 93), (17, 115),
  (17, 119), (17, 121), (17, 125), (19, 127), (21, 127), (25, 127), (49, 127), (51, 127), (53, 127), (81, 127), (83, 127), (85, 127),
  (113, 127), (117, 127), (17, 127)]
def dictW : Nat → Nat
  | 0 => 0xaa000000aa000000aa000000aa0000008800000088000000880000008800000022000000220000002200000022000000000000aaaa000000000000aaaa00000000000000000000aaaa0000aaaa000000000000000000002222000022220000000000000000000000aa000000aa0000000000000000000000000000aaaa0000
  | 1 => 0x888800008888000088880000888800008888000088880000888800000000000088880000888800008800000088000000888800008800000088880000880000008800000088000000880000008800000022aa000022aa000022aa000022aa00002222000022220000222200002222000022000000220000002200000022000000
  | 2 => 0xaa000000aa000000aa000000aa000000aa000000aa000000aa00000000000000aa000000aa0000008800000088000000aa00000088000000aa00000088000000a8a00000a8a00000a8a00000a8a00000a0a20000a0a20000a0a20000a0a20000a0a00000a0a00000a0a00000a0a0000088aa000088aa000088aa000088aa0000
  | 3 => 0xaaa00000aaa00000aaa00000a0a00000aaa00000aaa00000a8a00000a8a00000aaa00000a8a00000aaa00000a8a00000aa880000aa880000aa880000aa880000aa880000aa880000aa88000088880000aa880000aa8800000000000000000000aa88000000000000aa88000000000000aa220000aa220000aa220000aa220000
  | 4 => 0xaaaa0000aa000000aaaa0000aa000000aaaa0000aa0000000000000000000000aaaa0000a8a00000aaaa0000a8a00000aaaa0000a0a00000aaa00000a0a00000aaaa000088880000aaaa000088880000aaaa000088000000aaaa000088000000aaaa000000220000aaaa000000220000aaaa000000000000aaaa000000000000
  | 5 => 0xaaaa0000aaaa0000aa00000088000000aaaa0000aaaa0000a8a00000a8a00000aaaa0000aaaa00008888000088880000aaaa0000aaaa00008800000088000000aaaa0000aaaa00002222000022220000aaaa0000aaaa000000aa000000aa0000aaaa0000aaaa00000000000000aa0000aaaa0000aaaa00000000000000000000
  | 6 => 0xaaaa0000aaaa0000aaaa0000aa000000aaaa0000aaaa0000aaaa000088880000aaaa0000aaaa0000aaaa000000000000aaaa0000aaaa0000aa880000aa880000aaaa0000aaaa0000aa000000aa000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x83ffffe007fff05dfffc00c7f20effff801f87c03ffff0000ff
  | 1 => 0xffbfffffffe1e12200000e380fdabffffe38864e3ffff0fc0ff
  | 2 => 0x1fffffffffffffdbbffffe38fe00200000000f0
  | 3 => 0x910000071c0612000000e380020000001c0000080000000e00
  | 4 => 0x5220001986019ed5fffff1c4314880006618067fdffffffff0f
  | 5 => 0x400000001e000000000000000000000000000000000000000
  | 6 => 0x910000071c0610000000e00000400000007007b77ffffc71fc
  | 7 => 0x5220001986018a44000330c03148800066180604a8000038ef3
  | 8 => 0x6b90001e77e06c700003c0fc03debffffe3f8631c0000f03f00
  | 9 => 0x63c0001e07fe0c000003c00001ce80007e1f863910000fc300c
  | 10 => 0xfeeffffffe3f9ff7fffffffc3ff0ffffffe007be00000ffc000
  | 11 => 0x7c00001ff8000fc40003ffc031f440007fe701be00000ffc000
  | 12 => 0x7f90001fffe06ff00003fffc01f540007fe779be20000ffc0f0
  | 13 => 0x3fe0000fffff0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xfe006efe00001500085a0000004800902800000700003f
  | 1 => 0x3112ad340a00062255a681400000000000000007870dc0bf
  | 2 => 0xfff0444020824001f777fbefb40032aa5430f40006554a861e8
  | 3 => 0xfff3556af3c2fffe6aa15e7803ffcd512bc6097ff9a2a531e12
  | 4 => 0xfffaddf9b6c7ffff533732c8b7ffea66e65916fff9aab579e17
  | 5 => 0xfffceed52cbf5fff9dc2a59703fff39154a2497ffe272a12552
  | 6 => 0xffffff7ffffafffffe03ff2203fffc3c791fa07ffe776a965fa
  | 7 => 0xfffeffbdbefdbfffdfbfb7dafffffb7ff6dbbffffffffffffff
  | 8 => 0xffff5f7ef7eaffffe9ebccfd4bfffc3c791fa07fff878f23f40
  | 9 => 0xffffefdf6fff5ffffc03ed2203ffff7fffdfbfffffcfdfebf6d
  | 10 => 0xfffffa9ffd3d1ffffe27ff6a17ffffc0ffe442fffff80ffc880
  | 11 => 0xfffffe5ffdba5fffffbffffaffffffd5ffef4bfffffa2ffcc92
  | 12 => 0xffffff7ffffaffffffe3ffff03ffffffffffffffffff6ffedfa
  | 13 => 0x7fffffefffffa
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x2e95c3
  | 3, 0 => 0xba55cf4b22711481c6934b207134ba07134a2075c4
  | 4, 0 => 0x2c89744f5a207174d6881c4cb5a205d23d6871944b502881c4d3081644f5a207d73d6e8174cf5a605d13d6885744f5a207973d6881c4cf5a22717456f81744f5a227112d5a65744f5a235d1316881b5d15c289173d689d444f5a2071545688974cf5
  | 5, 0 => 0xce881744f6c2d81744f6a205d140f6a2381c5d16a2071744b69e681744f6d2881744f6b2881744f6a205d13c86a1c65744f60288112475ae881744f602889744f50285d12445a205d444f6a205d33cb6aa881744f6a205d13c0602044f1c35b205d13cb601744f1035cb081744f602881c44b5a205d13c56a205d644f6c6881744f6a205d13cd6a205d13c66a205d13ca6a207113cb6a205d13c26a205d13c16
  | 5, 1 => 0x288174cf5a2061744f6a205d13ce6
  | 6, 0 => 0xa2381744f6a205d13cb60288113c75ca881744f6a2071744f60288174495a2781744f60205d13c35a205d13c96a205d13c76
  | 7, 0 => 0x2881744f5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x4568b6c5
  | 3, 0 => 0xb8eea54d88c91a9524e41a832191abb3059e344b041561a7
  | 4, 0 => 0xfc4f091df6524be6def13a60dc54f6708711377d86ef04bb834bd83b7e7ed980792422d372d2ec1c6894a4de68181ac463a71c6e5d89bac85304acc54628a942408a062835921b3733e0027821df96df1d4212dc0a5778a405d541b5
  | 5, 0 => 0xfa74f343ecafed4ae4145eafe32a8cdbbecfd39bbd2aec97ae924d30aa2ba1fb8c51b69889f4400c88d02877863dfe327b2a60b665d90eab6419f9a461ac62255de8c3c05537c0a9527728e8526f23cc4abb17554a7d536148f0f050428d08763d54023f3ac85ad033279c7f2ff58bdd2c28f1452ab9093a2936871228e2bbcd178072831563f95c0e98d6b1
  | 6, 0 => 0xb2b4f48dae4e4958921d6ced7a9a6eb62ee184092a07b571282cd5050eabfa2706bfcd240180b418
  | 7, 0 => 0x564c13b3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xfda8ceedc58e8f063fd4c6ca102d660e
  | 4, 0 => 0xc1aa423ac1a4186b8fa38d827a33d23b76722da274d9196968bf862d61ac62255ecb23d0564c13b3444c2855407ff7ed3a13bf3b325d72252976d7ca2245b9871ee7d7111eb91b071de7e258121b94d201e4887b
  | 5, 0 => 0xffd4dca4f59024cff510341ddede4065dd2dfb1dd6f74e89d2511258ce389092b8244d5fb7423e54b5c36b73b50a1a32b3f0b4a3a42a6910a294f0609e4bae4790a8cc5684e5892076f98b9f6f0940b4697a479a68896f0f66bdb2bf60cb64735e6770375cd8af665c092e3e59653eae57fee0ce5789ba82564c13b356240062559655454fab8d184e850e1a4d496b2f4d2dc95c4cfbce0b3d9bd7bd3d0818543c2934b035c66cf834b6f8812f77df752caeec7e2a0d6b6f2837f4942715f7b924a049f61e05fde01056a6960ee3d4230c48fb4406bfcd2402fc97030180b418
  | 6, 0 => 0xdb19f5e6d2f70b8583e9b95f564c13b33b28326524a049f61c24acdc1a4f360116c212501304517a117811f507eb3eac062e3e5f047f1f07
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x20880401013208060a64101414c8201
  | 4, 0 => 0x1044020000190203091008000000000000c1101001822024110080212201001044020000000000000000080000000800000000019020308104800000000080000001000000020000000a122010000000002
  | 5, 0 => 0xc5100000000000010440000200800000000100014200003044000020880000000000000000200000004000000080081100000000020000000000030800000a10000080200000000040000001000000020000000400104400000000100041100000042000000000400000000008510000004200000184000000000000061000010a200000000080000000800000010008220000324400000108000006100000000000030440000000010000000200000002003244000000001000021000000000200008400000000080006100
  | 6, 0 => 0x40000000000000000000000100000000000000040000000000000000000000000000000000000080000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 23
  | 5 => 35
  | 6 => 10
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 4
  | 4 => 21
  | 5 => 56
  | 6 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 53, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 53 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 53 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 1 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 6 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_12 : ∀ i, 12 ≤ i → i < 23 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 12 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → dat.check 4 i = true := (range_split z4_0 z4_12)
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
private theorem z5_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 11 24 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → dat.check 5 i = true := (range_split z5_0 (range_split z5_12 z5_24))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 10 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → dat.check 6 i = true := z6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_4 : ∀ i, 4 ≤ i → i < 8 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 4 = true)
private theorem rootChecked : ∀ i, 4 ≤ i → i < 8 → dat.root i = true := rootChecked_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 8 :=
  dat.lower 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction5
namespace Restriction6
def dom : Nat := 0xf0f00000f0f00000f0f00000f0f0000
def goal : Nat := 0xa0800000a0000000a00000008000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(13344202929541446362456363235405332480, 26, 27)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xf000f000f000f000f000f000f000f0, 4), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000ea000000ea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction7.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeac0000000000000e8c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(52817969058963148645776097280, 26, 27)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction3.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeac00000e8c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff0000000000000000000000000000
def goal : Nat := 0xeac80000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (112, 115), (112, 118), (112, 119), (112, 121), (112, 123), (112, 125), (112, 126), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127),
  (122, 127), (124, 127), (112, 127)]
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeac8000000000000eac0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 51, 115)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeac80000eac000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeac80000eac00000eac00000e8c00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (18, 22), (19, 23), (19, 27), (20, 22), (21, 23), (21, 29), (25, 27), (25, 29), (25, 57), (25, 89), (26, 27), (26, 30),
  (28, 29), (28, 30), (49, 57), (50, 54), (51, 55), (51, 59), (51, 115), (52, 54), (53, 55), (53, 61), (56, 57), (58, 59),
  (58, 62), (60, 61), (60, 62), (81, 89), (82, 86), (83, 87), (83, 91), (83, 115), (84, 86), (85, 87), (85, 93), (88, 89),
  (90, 91), (90, 94), (92, 93), (92, 94), (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (16, 22), (16, 23), (16, 27), (16, 29), (16, 30), (16, 54), (16, 55), (16, 57),
  (16, 59), (16, 61), (16, 62), (16, 86), (16, 87), (16, 89), (16, 91), (16, 93), (16, 94), (16, 115), (16, 118), (16, 119),
  (16, 121), (16, 123), (16, 125), (16, 126), (18, 127), (19, 127), (20, 127), (21, 127), (25, 127), (26, 127), (28, 127), (49, 127),
  (50, 127), (51, 127), (52, 127), (53, 127), (56, 127), (58, 127), (60, 127), (81, 127), (82, 127), (83, 127), (84, 127), (85, 127),
  (88, 127), (90, 127), (92, 127), (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (16, 127)]
def dictW : Nat → Nat
  | 0 => 0xffcc0000ffcc00000000000000000000ff000000ff0000000000000000000000cccc0000cccc0000000000000000000033ff000033ff00000000000000000000333300003333000000000000000000000f0f00000f0f0000000000000000000000ff0000ffff0000000000000000000000000000ffff0000
  | 1 => 0xcccc000000000000cccc00000000000033330000333300003333000000000000333300000000000033330000000000000f0f00000f0f00000f0f0000000000000f0f0000000000000f0f00000000000000000000ffff0000ffff00000000000000000000ffff0000ff0000000000000000000000ffff000000000000
  | 2 => 0xff00000fff000000ff00000fff000000ff000000ff00000fff00000fff000000ff000000ff000000ff0000ffff000000ff000000ff000000ff000000ff000000330000333300000033000033330000000f00000f0f0000000f00000f0f000000000000ffff000000000000ffff000000000000ffff000000000000f0f00000
  | 3 => 0xf0f0000000000000f0f0000000000000f0c00000f0c00000f0c00000f0c000003ff000003ff000003ff000003ff0000030f0000030f0000030f0000030f000003030000030300000f0f00000f0f0000030300000303000003030000030300000300000003000000030000000300000000ff000033ff000000ff000033ff0000
  | 4 => 0x333300003333000033330000000000003333000033330000330000003300000033330000333300003030000030300000333300003333000000000000000000003333000030300000333300003030000033300000333000003330000033300000330000003300000033000000330000000f0f00000f0f00000f0f00000f0f0000
  | 5 => 0x33ff00000000000033ff00000000000033cc000033cc000033cc000033cc0000333f0000333f0000333f0000333f0000333300003f3f0000333300003f3f00003333000033ff00003333000033ff000033330000333300003f3f00003f3f0000333300003333000033330000ffff000033330000333300003333000033330000
  | 6 => 0x8888000088880000880000008800000088880000880000008888000088000000557700005577000055770000557700005555000055ff00005555000055ff0000555500005555000055ff000055ff000033ff000033ff000033ff000033ff000033ff000033ff000030f0000030f0000033ff000033ff00000000000000000000
  | 7 => 0xaa000000aa000000aa00000000000000aa000000aa000000a0000000a0000000aa000000aa0000008800000088000000aa000000aa0000000000000000000000aa000000a0000000aa000000a0000000aa00000088000000aa00000088000000a0a00000a0a00000a0000000a0000000a0a00000a0000000a0a00000a0000000
  | 8 => 0xaaa80000aaa80000aaa80000aaa80000aaa80000a0a00000aaa80000a0a00000aa880000aa880000aa880000aa880000aa880000aa880000a0800000a0800000aa880000aa8800000000000000000000aa880000a0800000aa880000a0800000aa88000000000000aa88000000000000aa000000aa000000aa000000aa000000
  | 9 => 0xaaaa0000a0a00000a0a00000a0a00000aaaa000088880000aaaa000088880000aaaa000088800000aaaa000088800000aaaa000088000000aaaa000088000000aaaa000000000000aaaa000088880000aaaa000000000000aaaa000000000000aaaa000000000000aaa0000000000000aaaa000000000000aa00000000000000
  | 10 => 0xaaaa0000aa000000aa000000aa000000aaaa0000aa000000a0a00000a0000000aaaa0000aa0000000000000000000000aaaa0000a8a80000aaaa0000a8a80000aaaa0000a8a00000aaaa0000a8a00000aaaa0000a8000000aaaa0000a8000000aaaa0000a0a00000aaaa0000a0a00000aaaa0000a0a00000aa000000a0000000
  | 11 => 0xaaaa0000aaa00000aaaa0000a0a00000aaaa0000aaa00000a0a00000a0a00000aaaa0000aaa000000000000000000000aaaa0000aa000000aaaa0000aa000000aaaa0000aa000000aaaa0000a8000000aaaa0000aa000000aaaa0000a0000000aaaa0000aa000000aaaa000088000000aaaa0000aa000000aaaa000000000000
  | 12 => 0xaaaa0000aaaa0000a8a00000a8a00000aaaa0000aaaa0000a8000000a8000000aaaa0000aaaa0000a0a00000a0a00000aaaa0000aaaa0000a0000000a0000000aaaa0000aaaa00008888000088880000aaaa0000aaaa00008800000088000000aaaa0000aaaa00000000000000000000aaaa0000aaa00000aaaa0000aaa00000
  | 13 => 0xaaaa0000aaaa0000aaaa000000000000aaaa0000aaaa0000aaa00000aaa00000aaaa0000aaaa0000aaa00000a0a00000aaaa0000aaaa0000aa000000aa000000aaaa0000aaaa0000aa000000a8000000aaaa0000aaaa0000aa000000a0000000aaaa0000aaaa0000aa00000000000000aaaa0000aaaa0000a8a80000a8a80000
  | 14 => 0xc8c80000c8c80000c8c80000c8c80000c8c80000c8c80000c8c00000c8c00000c8c80000c8c00000c8c80000c8c00000c0cc0000c0cc0000c0cc0000c0cc0000c0c00000c0c00000c0c00000c0c00000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000a0a00000aaaa0000aaaa0000aaaa000088880000
  | 15 => 0xcccc000000cc0000cccc000000cc0000cccc000000000000cccc000000000000ccc00000ccc00000ccc00000ccc00000ccc00000ccc00000c0c00000c0c00000cc000000cc000000cc000000cc000000cc000000cc000000cc00000000000000cc000000cc000000c0000000c0000000cc000000cc0000000000000000000000
  | 16 => 0xcccc0000cccc0000c0c00000c0c00000cccc0000cccc00003333000033330000cccc0000cccc00000000000000000000cccc0000ccc00000cccc0000ccc00000cccc0000cc000000cccc0000cc000000cccc0000cc000000cccc000000000000cccc0000c0c00000cccc0000c0c00000cccc0000c0c00000c0c00000c0c00000
  | 17 => 0xcccc0000ffcc0000cccc0000ffcc0000cccc0000cfcf0000cccc0000cfcf0000cccc0000cccc0000cccc0000ffff0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000c0c00000cccc0000cccc0000cccc000000000000cccc0000cccc0000ccc00000ccc00000cccc0000cccc0000cc000000cc000000
  | 18 => 0xeecc0000eecc0000cccc0000cccc0000eecc0000cccc0000eecc0000cccc0000eeaa0000eeaa0000cc000000cc000000eaea0000eaea0000eac00000eac00000eac80000eac80000eac80000eac80000e0e00000e0c00000e0e00000e0c00000ccff0000ccff0000ccff0000ccff0000ccff000000ff0000ccff000000ff0000
  | 19 => 0xf0f00000f0f00000f0f00000ffff0000f0f00000f0f00000f0f00000f0f00000f0f00000f0f000000000000000000000eeee0000eeee0000eecc0000eecc0000eeee0000eecc0000eeee0000eecc0000eeee0000eecc00000000000000000000eecc0000eecc0000eecc0000eecc0000eecc0000eecc0000eecc0000cccc0000
  | 20 => 0xf3f00000f3f00000f3f00000f3f00000f3000000f3000000f3000000f3000000f0ff0000f0ff0000f0ff0000f0ff0000f0f00000ffff0000f0f00000ffff0000f0f00000fff00000f0f00000fff00000f0f00000fcfc0000f0f00000fcfc0000f0f00000f0f00000ffff0000ffff0000f0f00000f0f00000f3f30000f3f30000
  | 21 => 0xfaf80000faf800000000000000000000faf00000faf00000faf00000faf00000faf00000faf00000faf00000f0f00000f3ff0000f3ff0000f3ff0000f3ff0000f3f30000f3f30000f3f30000f3f30000f3f30000f3f30000f3f30000f0f00000f3f30000f3f30000f0f00000f0f00000f3f30000f0f00000f3f30000f0f00000
  | 22 => 0xfafa0000faf00000fafa0000f0f00000fafa0000faf00000f0f00000f0f00000fafa0000faf000000000000000000000fafa0000f8f00000fafa0000f8f00000fafa0000f0f00000fafa0000f0f00000fafa0000f0f00000faf00000f0f00000faf80000faf80000faf80000faf80000faf80000faf80000f0f00000f0f00000
  | 23 => 0xfc000000fc000000f0000000f0000000fafa0000fafa0000fafa0000fafa0000fafa0000fafa0000fafa0000f0f00000fafa0000fafa0000fafa000000000000fafa0000fafa0000faf00000faf00000fafa0000fafa0000faf00000f0f00000fafa0000fafa0000f0f00000f0f00000fafa0000faf00000fafa0000faf00000
  | 24 => 0xfcfc0000fcfc0000fcfc000000000000fcfc0000fcfc0000fcf00000fcf00000fcfc0000fcfc0000f0f00000f0f00000fcfc0000fcfc00000000000000000000fcfc0000fc000000fcfc0000fc000000fcfc0000f0f00000fcfc0000f0f00000fcf00000fcf00000fcf00000fcf00000fc000000fc000000fc000000fc000000
  | 25 => 0xff000000f0000000f0000000f0000000ff000000cc000000ff000000cc000000ff000000cc000000ff00000000000000ff000000cc000000cc000000cc000000ff00000000000000ff00000000000000fcff0000fcff0000fcff0000fcff0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000fcfc0000f0f00000
  | 26 => 0xff000000ff000000f0000000f0000000ff000000ff000000cc000000cc000000ff000000ff000000aa00000000000000ff000000ff0000003300000033000000ff000000ff0000000000000000000000ff000000fc000000ff000000fc000000ff000000fa000000ff000000f0000000ff000000f0000000ff000000f0000000
  | 27 => 0xff55000055ff0000ff55000055ff0000ff330000ff330000ff330000ff330000ff33000033330000ff33000033330000ff000000ff000000ff000000ff000000ff000000ff000000ff000000f0000000ff000000ff000000ff000000cc000000ff000000ff000000ff00000000000000ff000000ff000000fc000000fc000000
  | 28 => 0xffcc0000ffcc00000000000000000000ffcc0000ff000000cccc000000000000ffcc0000fccc0000ffcc0000fccc0000ffcc0000f0c00000ffcc0000f0c00000ffcc0000cccc0000ffcc0000cccc0000ffcc0000cccc0000ff00000000000000ffcc000000000000ffcc000000000000ffc00000c0c00000ffc00000c0c00000
  | 29 => 0xfff00000f0f00000fff00000f0f00000fff00000ccc00000fff00000ccc00000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000ffcc0000cccc0000ffcc0000ffcc0000ffcc000000000000ffcc0000ffcc0000fccc0000fccc0000ffcc0000ffcc0000f0c00000f0c00000ffcc0000ffcc0000cccc0000cccc0000
  | 30 => 0xfffc0000fcfc0000fffc0000fcfc0000fffc0000f0f00000fffc0000f0f00000fff00000fff00000fff00000fff00000fff00000fff00000fff00000f0f00000fff00000fff00000fff0000000000000fff00000fff00000fcf00000fcf00000fff00000fff00000f0f00000f0f00000fff00000fff00000ccc00000ccc00000
  | 31 => 0xffff000000000000f0f0000000000000ffff000000000000cccc000000000000ffff0000000000003333000000000000ffff00000000000000000000ffff0000ffff0000000000000000000000000000fffc0000fffc0000fffc0000fffc0000fffc0000fffc0000f0f00000f0f00000fffc0000fffc00000000000000000000
  | 32 => 0xffff0000333300003333000000000000ffff0000333300000000000000000000ffff000000ff0000ffff000000ff0000ffff000000ff000000ff000000ff0000ffff000000000000ffff0000cccc0000ffff000000000000ffff000000000000ffff000000000000fff0000000000000ffff000000000000ff00000000000000
  | 33 => 0xffff0000aa000000ffff000000000000ffff0000aa000000aa000000aa000000ffff0000aa000000aa00000000000000ffff000055770000ffff000055770000ffff000055550000ffff000055ff0000ffff000033330000ffff000033330000ffff000033330000ffff000000000000ffff0000333300003333000033330000
  | 34 => 0xffff0000ccc00000ffff0000ccc00000ffff0000cc000000ffff0000cc000000ffff0000cc000000ffff000000000000ffff0000cc000000cc000000cc000000ffff0000cc0000000000000000000000ffff0000aaaa0000ffff0000aa000000ffff0000aa880000ffff0000aa880000ffff0000aa8800000000000000000000
  | 35 => 0xffff0000f0f000003333000030300000ffff0000f0f000000000000000000000ffff0000cccc0000ffff0000cccc0000ffff0000cccc0000ffff0000c0c00000ffff0000cccc0000ffff000000000000ffff0000cccc0000f0f00000c0c00000ffff0000cccc0000cccc0000cccc0000ffff0000cccc00000000000000000000
  | 36 => 0xffff0000fcfc0000cccc0000cccc0000ffff0000fcf00000ffff0000fcf00000ffff0000fc000000ffff0000fc000000ffff0000faf00000ffff0000f0f00000ffff0000f0f00000ffff0000f0f00000ffff0000f0f00000fff00000f0f00000ffff0000f0f00000ff000000f0000000ffff0000f0f00000f0f00000f0f00000
  | 37 => 0xffff0000ff000000ffff000000000000ffff0000ff000000ff000000ff000000ffff0000ff000000f0f00000f0000000ffff0000ff000000f0f0000000000000ffff0000ff000000cccc0000cc000000ffff0000ff0000000000000000000000ffff0000fcfc0000ffff0000fcfc0000ffff0000fcfc0000fcfc0000fcfc0000
  | 38 => 0xffff0000fff00000ffff0000fff00000ffff0000fff00000ffff0000f0f00000ffff0000fff00000f0f00000f0f00000ffff0000fff000000000000000000000ffff0000ff000000ffff0000ff000000ffff0000ff000000ffff0000fc000000ffff0000ff000000ffff0000f0000000ffff0000ff000000ffff0000cc000000
  | 39 => 0xffff0000ffff00005555000055ff0000ffff0000ffff00003333000033330000ffff0000ffff00003333000030300000ffff0000ffff00003333000000000000ffff0000ffff000000ff000000ff0000ffff0000ffff000000000000cccc0000ffff0000ffff0000000000000f0f0000ffff0000ffff00000000000000000000
  | 40 => 0xffff0000ffff0000cccc000000000000ffff0000ffff0000ccc00000ccc00000ffff0000ffff0000cc000000cc000000ffff0000ffff0000cc000000c0000000ffff0000ffff0000c0c00000c0c00000ffff0000ffff0000aaaa0000aa000000ffff0000ffff0000aa880000aa880000ffff0000ffff0000a0a00000a0000000
  | 41 => 0xffff0000ffff0000ff000000f0000000ffff0000ffff0000ff000000cc000000ffff0000ffff0000ff00000000000000ffff0000ffff0000fcfc0000fcfc0000ffff0000ffff0000fcf00000fcf00000ffff0000ffff0000fc000000fc000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000cccc0000cccc0000
  | 42 => 0xffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffff0000cccc0000ffff0000ffff0000ffff000000000000ffff0000ffff0000fff00000fff00000ffff0000ffff0000ff000000ff000000ffff0000ffff0000ff000000fc000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8000b9b9fffffe000000cf0e7f10000cecffffffc00000071f3f1e00007ffffffff80000001fffffc000007fffffff0000000003fff
  | 1 => 0xe6e6000000000000f8f7f8e0001c1c0000000000001f00ff0000011918000000000000c3c603c0005fdfffffff00000067ff3ff
  | 2 => 0x80670067fffffe00071f0001f8f0001fffffffffc000001ffffffc0003ff80000000000003ffffe000007f800000000000007ffc000
  | 3 => 0x46004600000000061e000180f01737373fffffc0033c39e1cfe202e402e7fffff80067840019fc4033b3b3ffffff00038f9c7cfc7
  | 4 => 0x8db919b9fffffe0e79e1070e7f106ce0ecffffffc03ce3e01f3f1e03fc03fffffff8007ffc001fff807f804c000000000fff8003038
  | 5 => 0x8f7f1f7ffffffe0fe7ff07f9fff1e3efefffffffc1fc1fe7ff3ffe3c7c7ffffffff83f83fc1fffffc78f8f8fffffff07f07f83fc03f
  | 6 => 0x91216767fffffe10610138f9f8f22424243fffffc20c2021010f00408080800000004004002001e047df8fdfffffff07fcff83ff3ff
  | 7 => 0x3300670000000071e00038f800064cccccc000000e30e3c71e3f1e7cfcfcfffffff87f87fc3fe1ffc9939393ffffff08f08f847c3c7
  | 8 => 0x5d98b9980000019e78e0cf0e070b97171700000033c33c19e0cfe1428282800000064064032019e059b3b3b3ffffff38f38f9c7cfc7
  | 9 => 0x5db9b9000000019e79e1cf08000bb7341400000033cf3c3900cf0176e6626000000679e7871c181c2edc8000000000cf3cf08000000
  | 10 => 0xddbfb9bfffffff9e79ffcf0e7ffbb73ffffffffff3cf3c3fffffff76e6e7fffffffe79e7873c3fffeedcdcdcffffffcf3cf0e7873f8
  | 11 => 0x5f00bf000000019fe000cff8000a54d4d4c00000323323d91ecf1f7efefefffffffe7fe7ff3ff9ffeeffdcffffffffcf3fffe787fff
  | 12 => 0xf6eaffdffffffff39f22ffff87fbf7f7f7fffffff3ff3ff9ffcffd7efe62600000067fe7ff1c181c2fdf8000000000cffcff8000000
  | 13 => 0x4000000000000001c00000000000080000000000000001c0003ffefef6fffffffffff8ffc7e1cfb7ff56ffffffff9cffffc8bc3f
  | 14 => 0x20400000000000300300000000040008000000000600000300000
  | 15 => 0x0
  | 16 => 0x4000000000000001c00000000000080000000000000001c0000000010000000000000000380000000001000000000000000003c0
  | 17 => 0x81414340000000c00dc06e07ec102028200000001801800dc00c0001010900000000000700381e30002000000000000000e0000000
  | 18 => 0x90015040000000c600006e800c12002a0000000018c0000dd000024004000000000318000180000048000000000000630000000000
  | 19 => 0x91010100000000c60c0060006012082a0800000018c0380dd0018240054000000003180001ba00004800a800000000630000374000
  | 20 => 0x91015100000000c60c006e806012002a0000000018c0000dd0000244054400000003183001ba018048800000000000630600000000
  | 21 => 0x90000200000000c600000007801200200000000018c0000c0000024000000000000318000000000048a0a8a00000006306e0374036
  | 22 => 0x90015000000000c600006e800012002a0000000018c0000dd0000240054000000003180001ba00004800a800000000630000374000
  | 23 => 0x91015100000000c60c006e80601220202000000018c1800c000c02440000000000031830000000004800a9000000006300003743c0
  | 24 => 0x91504040000000c60dd00e000c122a000000000018c1ba00000002454000000000031837400000004880a9800000006306003743f0
  | 25 => 0x91510100000000c60dd0600060122a000000000018c1ba000000024544040000000318374180018048a800000000006306e8000000
  | 26 => 0x91500000000000c60dd0000000122a000000000018c1ba000000024540000000000318374000000048a8a0a00000006306e8370036
  | 27 => 0x91515000000000c60dd06e8000122a206000000018c1ba0c00fc024544040000000318374180018048a801000000006306e80003c0
  | 28 => 0x122a2a6800000018c1ba0dd0fd8245454400000003183741ba018048a8a8200000006306e8374006
  | 29 => 0x4040400000000001c00e000c000800000000000000380000000000010000000000000000380000103030300000000c00f0078007
  | 30 => 0x20404040000000600600300180040808000000000c00c00600000081000000000001801800000000102000000000003003000000000
  | 31 => 0x2206460600000061801e30f000e44008c00000000c3000061e000081010100000001801800c00600102000000000003003000000000
  | 32 => 0x2240464000000061860030f180044808c00000000c30c0061e000088011800000001860000c3c0001100000000000030c0000000000
  | 33 => 0x2246000000000061861e0000001448d7373fffffcc30c3d9e1cfe0891800000000018618780000001120232000000030c3001878c00
  | 34 => 0x2246460000000061861e30f0000448c8c00000000c30c3c61e000089190100000001861878c006001123202000000030c30f1800c00
  | 35 => 0x22e646e6000000619f1e30f7f8f44ce8ccffffffcc30e3e61e3f1e89191bfffffff9861878c3dfff9123232300000030c30f1878c07
  | 36 => 0x4042400000000001c00e078c100020000000001800000c00002bd7d7d7ffffff9bf9bfcdfe61fd78faf8fffffff37f07f9bfc03f
  | 37 => 0x2246464600000061861e30f180e448c8c8c000000c30c3c61e301ca5550100000001b19b74c00600048a801000000006306e80003c0
  | 38 => 0x2b4657660000006de61e36f9f8e568c0000000000dbcc3c000000089191998000001861878c3c7e39123232300000030c30f1878c07
  | 39 => 0xcc9898ffffffff8e18e0c707ffe993131300000031c31c18e0c0e13260000000000638638000000015aba33300000036f36f9878fc7
  | 40 => 0x4cf898f80000018e1fe0c707ff099bd31bc0000031c3dfd8e0f0ff3263fffffffffe386383ffffffe64c5cdcffffffc70c7067873f8
  | 41 => 0x5cb8b8b80000019e19e0cf067f0a1414140000003203201900cf033e7e7e7ffffffe3fe3ff1ff81fe67fcc7fffffffc70fffe383fff
  | 42 => 0xddb9b9b9ffffff9e79e1cf0e7f0bb7373300000033cf3c39e1c0e176e6626000000679e7871c181c2ecc5ccc000000cf3c706787038
  | 43 => 0x4c9c00000000018e18fc0000000993131700000031c31c18e0cfe1326262600000063863831c181c6fdfdfdfffffffcffcffe7ff3ff
  | 44 => 0x4d989d980000018e78e0c7ee0709b3131300000031cf1c18e0c0e1327272f00000063863f31f99ff264e4c4c000000c70c7e6383038
  | 45 => 0x4d989d980000018e78e0c7ee0709b3131300000031cf1c18e0c0e13660000000000639e38000000026cc4ecc000000c73c7063f7038
  | 46 => 0x4d9d98b80000018e78fdc7067f09b3b31300000031cf1fb8e0c0e13676626000000639e3f71c181c26cc4edc000000c73c7063f73f8
  | 47 => 0x60c08080000001e01e00c0060009b3b3b780000031cf1fb8fdcff93676766000000639e3f71fb81c26cece80000000c73c7ee3f4000
  | 48 => 0x6ec0dec0000001ef9e00f7f7800dd31bd30000003df31c1efec0e1b3636360000007b87b83dc1e1c30606060000000f00f007803c00
  | 49 => 0x6edede00000001ef9efef7f0000ddbdb1b0000003df3dfdee0f0e1bb7a6260000007be7bfb1c181c376f0000000000f7cf7f0000000
  | 50 => 0x7000e000000001f00000f800001dfbfbfbfffffffdffdffefff0fdbb7b7b78000007be7bfbdfde1fb76f6f4c000000f7cf7f7bfb038
  | 51 => 0x70808080000001f01800c006000e081c080000003e00c01f003001c1038000000007c01803e0000038202020000000f803001800c00
  | 52 => 0x70e00000000001f01f000000000e181c180000003e03c01f00f001c2038200000007c06003e0180038407040000000f80c007c03000
  | 53 => 0x70e08080000001f01f00c006000e1c08080000003e03e006003001c3800000000007c07c0000000038705050000000f80f8064033c0
  | 54 => 0x70e0e080000001f01f00f806000e1c1c080000003e03e01f003001c3838000000007c07c03e0000038706060000000f80f807803c00
  | 55 => 0xf6ffeadffffffff39ffff91787ffbf3f3f3fffffffcffc3fe1ffe3f6e7e6e7fffffff9e787fc39fc38707070000000f80f807c03fc0
  | 56 => 0x7246e646000001f1861ef8f180ee48dc000000003e30c3df000001c8039800000007c60003e3c00038007000000000f800007c00000
  | 57 => 0x72e60000000001f19f1e0000000e5c08c00000003e33e0061e0001cb1b9b18000007c6787be3de03b9407340000000f8cc007c7b000
  | 58 => 0x72e6e600000001f19f1ef8f0000e5cd8d8c000003e33e3de1ef01dcb9a0200000007c67c7b00180039732323000000f8cf8f1878c07
  | 59 => 0x7c98f898000001fe18e0ff06070f881f080000003fc0c01fe03001cb9b9b98000007c67c7be3dfe3b9737323000000f8cf8f7c78c07
  | 60 => 0x7cf8f800000001fe1fe0ff00000f9f1b1b0000003fc3fc1ee0f0e1f3e26260000007f87f831c181c3e7c2020000000ff0ff01800c00
  | 61 => 0x7edefede000001ff9efefff787efd31fd30000003ff31c1ffec0e1f3e3e3e0000007f87f83fc1ffc3e7c7c4c000000ff0ff07f83038
  | 62 => 0x7f000000000001ffe0000000000fdfdfdfc000003ff3ffdffefffdfbfa6260000007fe7ffb1c181c3f7f0000000000ffcfff0000000
  | 63 => 0x7f009800000001ffe000c700000fe008c00000003ffc00061e0001fc02e400000007ff80033c20007f80007ffffffffff0000003fff
  | 64 => 0x7f00ff46000001ffe000fff980efe01fe00000003ffc001fff0001fc03e000000007ff8003fc00003f807000000000fff0007c00000
  | 65 => 0x7fb9b900000001fff9e1cf08000ff720000000003fff3c20000003fc7ffc7fffffffff83ffffe01fff8f8f8ffffffffff07f83fc03f
  | 66 => 0xffeaffdfffffffffff22ffff87fff73ff73fffffffff3c3fffcfe1fee7fc00000007ffe787ffe0007fdcdcdcfffffffffcf0e7873f8
  | 67 => 0x7f00ff00000001ffe000fff8000fe000040000003ffc0000000f01fc000000000007ff80000000007ffdffedfffffffffff1ffffc39
  | 68 => 0x7f400000000001ffe6000000000fe2bfe40000003ffc1bbfff0f01fc13fc90000007ff8073ffe1e33f820000000000fff00e0000000
  | 69 => 0x7f40ff40000001ffe600fff9800fe81fe80000003ffcc01fff3001fd03fc00000007ff9803ffe0003fa02020000000fff3001800c00
  | 70 => 0x7f46ff00000001ffe61efff8000fe8d3000000003ffcc3d8e00001fd191918000007ff9878c3c603bfa30000000000fff30f0000000
  | 71 => 0x7f98b998000001fff8e0cf0e070ff300000000003fff1c00000001fd1bfd18000007ff987bffe603bfa37f80000000fff30f7ffc000
  | 72 => 0x7f98ff98000001fff8e0fffe070ff31f130000003fff1c1fe0c0e1fe638200000007ffe383e018003fcc4c4c000000fffc706383038
  | 73 => 0x7fde4646000001fffefe30f180effb1ffb0000003fffdc1ffff0e1ff03ff00000007fff803fffe003fcc7fcc000000fffc707fff038
  | 74 => 0x7fe04640000001ffff0030f1800ffc00000000003fffe000000001ff7bff78000007fffbfbfffe1fbfef6f6f000000ffff7f7bfbc3f
  | 75 => 0x7fe0ff00000001ffff00fff8000ffc1c1c0000003fffe01f00ff01ff826200000007fffc031c18003ff04c00000000ffff806380000
  | 76 => 0x7fe0ffe0000001ffff00fffff80ffc1ff80000003fffe01ffff001ff83fe00000007fffc03fff8003ff07fa0000000ffff807ffcc00
  | 77 => 0x7ff8fff8000001ffffe0ffffff0fff1ff30000003ffffc1fffc0e1ffe26260000007ffff831c181c3ffc0000000000fffff00000000
  | 78 => 0xffff1f1fffffffffffff07f807efffe008c000003fffffe000301ffffc019ffffffffffffc0007e3bfff8000000000ffffff8000000
  | 79 => 0xffffeadffffffffffffff91787fffff7373ffffffffffff9e1cfe1fffee660000007ffffff3c381c3fffdc80000000ffffffe784000
  | 80 => 0x7fff0000000001ffffff0000000fffe2a40000003fffffe0dd0f01fffc1090000007fffffc0381e33fff8800000000ffffff8300000
  | 81 => 0x7fff4600000001ffffff30f0000fffe8080000003fffffe6003001fffd0100000007fffffcc006003fffa000000000ffffff9800000
  | 82 => 0x7fffd8d8000001fffffff707870ffff8180000003ffffffe00f001fffe6260000007ffffff1c181c3fffa323000000ffffff9878c07
  | 83 => 0x7fffe080000001fffffff806000ffffc080000003fffffff003001ffff8000000007ffffffe000003fffef6f000000fffffffbfbc3f
  | 84 => 0x7fffff00000001fffffffff8000fffff1f0000003fffffffe0ffe1ffff8380000007ffffffe01fe03ffff060000000fffffffc03c00
  | 85 => 0x1fffffe60000007fffffffff81c3fffffa3000000fffffffffcc07
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x5100000004c0a340000000000006100000003091510000000000003f80000000cde7f8000000000001f0000000003cff
  | 1 => 0xffe000000ff7fbfe00000000001e70000001f89f79000000000002bb8000002cdd62f800000000002eb000000279d1bb
  | 2 => 0xc0080003090000c8800000000001ffc000001feff7fc00000000003fe0000003fdfef2000000000007e00000007fbc100
  | 3 => 0x2b02e00166e00058be00000000028a200013029814e8000000000050040002604000950000000000061840001848c24744
  | 4 => 0x140100009810002540000000000980100146320101910000000000fc0f8007fbc001f7f8000000001f81b000ff78003abb
  | 5 => 0x1cf0ce07a37f03b0cbe0000000038679c0f40ec37f157c0000000070c3f81e81d80ede7f800000000e186303d03b01d801b
  | 6 => 0x2043081041011848e88000000004082002082021010c0000000000810400410404202180000000000eb86b03d4fb81d92bb
  | 7 => 0x64030030e01018c820000000000c9861061c6323191d1000000000f1c7185f85dc2ee18d800000001220800870888444300
  | 8 => 0xa105109848804c0a34000000001428a213093029814e80000000028514426126053029d00000000032618418718c8c64744
  | 9 => 0xa145009849814c0860000000001428a213093029814e80000000028510426126051009500000000050a0004c24c08000200
  | 10 => 0xa175169849e74c0a77600000001428e31309302b895f90000000028514fa612605303fff8000000050a2884c24c0a6053a0
  | 11 => 0xbc05c09fe0104fb8200000000017aebad3fd3ee9f74eec0000000295144263a6453229d00000000050e28c4c25c4a6057e4
  | 12 => 0x10a18e7431422a335036000000017aebad3fd3ee9f74eec00000002f5d35a7fa7dd1ec95d800000005eb8004ff4fb8040200
  | 13 => 0xfffffffe54a20824a25c10c0889fffffffca9051049443025c11100000000428618d0c508a84540480000000851c33a18a33508a81b
  | 14 => 0xfffffffee10710b848805c4a341fffffffdc10e11708410b891513fffffffa4490423023111008507fffffff48824846044023110a0
  | 15 => 0xfffffffee1c700b84b895c48601fffffffdc388217097128804a83fffffffb870822e12e244103227fffffff70e0005c25c48000200
  | 16 => 0xfffffffef5e000bcebdd0080401fffffffdea4f2979d1a8bdd46cbfffffffbd01e02f380417ba0807fffffff70e38c5c25c4ae257e4
  | 17 => 0xfffffffef5e79cbcebdd5eeafedfffffffdea4f2979d1a8bdd46cbfffffffbd79e72f3af757babfb7fffffff7af24a5e75eea3512b2
  | 18 => 0xfffffffef4078cbce0105ee8aadfffffffde80f0179c020bdd0403fffffffbd01e02f380417ba0807fffffff7a03805e70082e64100
  | 19 => 0xfffffffef52494bce8d446a2165fffffffde94f1979c4b8bdd155bfffffffbd29e32f389717ba2ab7fffffff7a43c45e710c2f74544
  | 20 => 0xfffffffef5a79cbceadc5eeabedfffffffdeb0f3179d530bdd5793fffffffbd49e52f3a3517ba8d97fffffff7a93885e746a2e651a0
  | 21 => 0xfffffffef5c718bceb995ccafc9fffffffdeb892179d7328d44a83fffffffbd70002f3ae640201007fffffff7ad3ce5e756e2f755f6
  | 22 => 0xfffffffef5c798bceb995eeafc9fffffffdeb8f2179d732bdd4e83fffffffbd71e22f3ae657ba3a27fffffff7ae3c05e75ccaf74300
  | 23 => 0xfffffffef5e794bcebdd5eea765fffffffdebc92979d7ba8d44acbfffffffbd78002f3af740201007fffffff7ae3cc5e75ccaf757e4
  | 24 => 0xfffffffef5e28cbcebdd12e0cadfffffffdebc41179d7ba2181913fffffffbd78002f3af740201007fffffff7af3ce5e75eeaf757f6
  | 25 => 0xfffffffef5e69cbcebdd56e2dedfffffffdebcc3179d7baa985b93fffffffbd79252f3af751a89597fffffff7af2085e75eea2412a0
  | 26 => 0xfffffffef5e718bcebdd5ccafc9fffffffdebce2179d7bab994e83fffffffbd79c02f3af757321807fffffff7af34e5e75eeab716f6
  | 27 => 0xfffffffef5e780bcebdd5ee8601fffffffdebcf3979d7babdd5fdbfffffffbd79e52f3af757ba9d97fffffff7af38c5e75eeae657e4
  | 28 => 0xffffffff1a38e7471466a335037fffffffdebcf3979d7babdd5fdbfffffffbd79e52f3af757ba9d97fffffff7af3c65e75eeaf74756
  | 29 => 0xffffffff5ebaef67b67eb3f58bffffffffebd75decf6cfd67eb17ffffffffd7aebbd9ed9facfd62fffffffff8f1c73a3da3b51da81b
  | 30 => 0xffffffff428a29601608b045889fffffffe851402c02c116080003fffffffd0a20858058228014007fffffffa14000b00b040000000
  | 31 => 0xffffffff5c3ac767a076b3f0037fffffffeb81582cf402167e0003fffffffd6aebbd9c59bacdd62fffffffffad5c73b38b37519a81b
  | 32 => 0xffffffff5e8ae967b618b3f5889fffffffebd1582cf6c3167e0003fffffffd78eb9d9ed1dacfd40dffffffffaf1c73b3da3b51da81b
  | 33 => 0xffffffff5eb8e767b67ea3b5037fffffffebd6a22cf6cfc9914683fffffffd7ac0059ed9f80200007fffffffaf5d77b3db3f59fac5f
  | 34 => 0xffffffff5ebae767b67eb3f5037fffffffebd7582cf6cfd67e0003fffffffd7aebbd9ed9facfd62fffffffffaf5d14b3db3f5862c44
  | 35 => 0xffffffff5ffaff67bfffb3f7dfffffffffebdf5decf6eff67eb97ffffffffd7aebfd9ed9facfde7fffffffffaf5d77b3db3f59fac5f
  | 36 => 0xfffffffffffffffffffffffffffffffffff3679ef9e39cdce6e2effffffffd7aebbd9ed9facfd62fffffffffae1d63b3d03b59f801b
  | 37 => 0xfffffffffffaefffffffb3f5cbffffffffffd7fdfffecfdfffb57fffffffffdfa8a7f3ff76c317227ffffffffffffffffffffffffff
  | 38 => 0xfffffffffffffffffffffffffffffffffffffe003fffffe0100803fffffffffffffffffffffffffffffffffffffff7fffffffffef5f
  | 39 => 0xffffffff9b3cffcf1ce6e7379ffffffffff3679ef9e39cdce6e2effffffffe6cc0073c73980000007ffffffffffffffffffffffffff
  | 40 => 0xffffffff9bfcffcf1fefe737dffffffffff3779ff9e3dddce6f3fffffffffe6cffff3c739bfdfeffffffffffcd9efbe78e73779f9bb
  | 41 => 0xffffffffbb7df7df5de7ef3f777ffffffff469a63b0bb03d81ee83fffffffe7cf3df3ef3db9edc5dffffffffcdfe7fe78ff7f39beff
  | 42 => 0xffffffffbb7df7df5de7ef3f777ffffffff76fbefbebbcfde7eeeffffffffeedf3df7d779f9cdd5dffffffffdd9efbefae73779f9bb
  | 43 => 0xfffffffffff001ffffff0080401fffffffff7fffffebfdffefffffffffffffefffdffd7fbffdfdddffffffffdfbefbeffefbf7dfbbb
  | 44 => 0xffffffffff3ff7fffcf6ffff377fffffffffe7feffff9edfffe6effffffffffffffffffffffffffffffffffffffe7bfffffff3dbabb
  | 45 => 0xfffffffffffff7ffffffffff777fffffffffff9efffffffcf6eaefffffffffffc007fffffc0201007fffffffffdfffffff7f7fffdff
  | 46 => 0xfffffffffffffffffffffffffffffffffffffffeffffffffffeeeffffffffffff3dfffffff9edd5dfffffffffffffffffffffffffff
  | 47 => 0xffffffffc38c31e81e88e407141fffffffffffffffffffffffffffffffffffffffdffffffffffdddffffffffffffe0fffffffffc300
  | 48 => 0xffffffffdf8ef9efbe98f7f79c9ffffffffbe7defdf79edefee2efffffffff6efbffbc7bbbddde7fffffffffe1c71cf40f447a23ce4
  | 49 => 0xffffffffdfbec1efbefef7f0001ffffffffbf7dffdf7dfdefef3ffffffffff7ef3dfbefbfb9edc5dffffffffefd800f7df7f0040000
  | 50 => 0xffffffffe00f01f84000fc48201ffffffffbf7dffdf7dfdefef3ffffffffff7efbffbefbfbdfde7fffffffffefdf7bf7df7f7bfb8bb
  | 51 => 0xffffffffe30c31f85c80e407141ffffffffc51e53f0ac11f89b513ffffffff8a3c07e15823f120807ffffffff14514fc2b045822c44
  | 52 => 0xffffffffe3c001f85f890000401ffffffffc71e73f0bd11f89f793ffffffff8f3cc7e17e27f13dd07ffffffff18798fc2e407e279a0
  | 53 => 0xffffffffe3cc31f85f89e407541ffffffffc79453f0bf13608b913ffffffff8f1c07e17e257121807ffffffff1e288fc2fc4a6053a0
  | 54 => 0xffffffffe3cf31f85f89fc4f741ffffffffc79e53f0bf13f89bd13ffffffff8f3c07e17e27f121807ffffffff1e71cfc2fc4fa23ee4
  | 55 => 0xffffffffea3f67fb5466fd5d237ffffffffc79e73f0bf13f89ff93ffffffff853c47e12607f129d07ffffffff1e79cfc2fc4fe27fe4
  | 56 => 0xfffffffffebfeffff67efffdabffffffffffd7e03ffecfdf990403fffffffff03f07ff8043ffe0807ffffffffd1ff3ffaa337fbe91b
  | 57 => 0xfffffffffff001ffffff0080401ffffffffff9583ffff3367e0803fffffffffefffffffbfbfffeffffffffffff9ffbfffe7b7fff9bb
  | 58 => 0xffffffffffffc1fffffffff8601fffffffffffdffffffffefefbfffffffffffff3dfffffff9edd5dfffffffffffd77ffffffd9fae5f
  | 59 => 0xfffffffffb3ff7ff5ce6ff7f377fffffffff57fdffeacddfefb57ffffffffffffffffffffffffffffffffffffffff7fffffffffef5f
  | 60 => 0xfffffffffbffc1ff5fefff78601fffffffff7fdfffebfdfeeefbffffffffffeff3dffd7fbf9cdd5dfffffffffdfd77ffaff7d9bae5f
  | 61 => 0xffffffffffbffffffefeffffbfffffffffffe7feffff9edfffe6efffffffffeffffffd7fbffdfffffffffffffdfffbffaff7ffbfbbb
  | 62 => 0xfffffffffc0001ffe0100080001ffffffffffffffffffffffffffffffffffffff3dfffffff9edd5dfffffffffff800ffffff8040200
  | 63 => 0xfffffffffc0cc1ffe010e7b0001fffffffff81583ffc02167e0003fffffffff01407ff80413220807ffffffffe001ffff0080043cff
  | 64 => 0xfffffffffc0fefffe010fffdabffffffffff81f83ffc021fff0403fffffffff03f07ff8043ffe0807ffffffffe0780fff0087e64100
  | 65 => 0xfffffffffd4501ffe9914c88601fffffffffa8003ffd3220100803fffffffff0ff1fff81dbffe08dfffffffffe1863fff03b01d801b
  | 66 => 0xfffffffffe1fe7fff432fffd237fffffffffa9fa3ffd323fff4e83fffffffff53f07ffa647ffe1807ffffffffea288fff4c8a6453a0
  | 67 => 0xfffffffffdcfc1ffeb99fff8601fffffffffb8e33ffd732b995f93fffffffff71c07ffae657321807fffffffff0ff1fffa197ffe909
  | 68 => 0xfffffffffe8001fff6180080001fffffffffbdfb3ffd7bbfff5f93fffffffff7bf77ffaf77ffebfb7ffffffffef000fff5ee8040200
  | 69 => 0xfffffffffebfeffff67efffdabffffffffffd1fd3ffec31fffb513fffffffffa3f07ffd863ffe0807fffffffff4514fffb0c5862c44
  | 70 => 0xfffffffffebfc1fff67efff8201fffffffffd79cfffecfdcf6a06ffffffffffaebbfffd9facfd62fffffffffff5800fffb3f0040000
  | 71 => 0xffffffffff3511fffcf64c8a341fffffffffe6003fff9ec0100003fffffffffaffbfffd9fbfff6afffffffffff5ff3fffb3f7ffe91b
  | 72 => 0xffffffffff3ff7fffcf6ffff377fffffffffe7feffff9edfffe6effffffffffcfcc7fff3dbf33cd07fffffffff9e7bfffe7b73db8bb
  | 73 => 0xffffffffffbaeffffefeb3f58bfffffffffff7ffffffdfdffff7fffffffffffe3fe7fffa63fffef27ffffffffffffbffffffffffbbb
  | 74 => 0xffffffffffcae9ffff99b3f5c89ffffffffff8003ffff320100803fffffffffefffffffbfbfffeffffffffffffdf7fffff7f7bfbcff
  | 75 => 0xffffffffffcfc1ffff99fff8601ffffffffff9e73ffff33f99ff93ffffffffff33c7fffe679edd507fffffffffe660ffffccf3d8200
  | 76 => 0xffffffffffcff9ffff99fffffc9ffffffffff9ff3ffff33fffff93ffffffffff3fc7fffe67fffdd07fffffffffe7f4ffffccfffef44
  | 77 => 0xfffffffffffffffffffffffffffffffffffffffeffffffffffeeeffffffffffff3dfffffff9edd5dfffffffffff800ffffff8040200
  | 78 => 0xfffffffffff0c7ffffff03b0437ffffffffffe05ffffffe010b97fffffffffffc027fffffc0203227ffffffffff800ffffff8040200
  | 79 => 0xfffffffffff867ffffffa195437ffffffffffea23fffffe9914e83ffffffffffd447fffffd3229d07ffffffffffa80ffffffa644300
  | 80 => 0xfffffffffff8e7ffffffa3b5437ffffffffffef33fffffebdd5f93ffffffffffde77fffffd7babfb7ffffffffffa48ffffffa3512a0
  | 81 => 0xfffffffffffac1ffffffb3f0401fffffffffff5dfffffff67eb97fffffffffffe8a7fffffec317227ffffffffffd10ffffffd862a00
  | 82 => 0xfffffffffffefffffffff7f7dfffffffffffffc73ffffffe98fb93fffffffffff3dfffffff9edd5dfffffffffffd77ffffffd9fae5f
  | 83 => 0xffffffffffff31fffffffccf741fffffffffffe53fffffff99bd13fffffffffffc07fffffff321807fffffffffff7ffffffffbfbeff
  | 84 => 0xffffffffffffc1fffffffff8601ffffffffffffffffffffffffffffffffffffffce7fffffff33ff27fffffffffff9cfffffffe67fe4
  | 85 => 0x3ffffffffffffdffffffffffdddfffffffffffff7fffffffffef5f
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x27930573
  | 3, 0 => 0x7b2e518404672d9185c469aed185048eae50240491b4cec6c46cad9185c4682d918604a9c80ee40490ae51840491b4d288c459230d83c4a4ad11840497279307246e2cd18674a4c08ea4046aac9186c49c488ee404a4acd124046e2790e5b4a32cd18404902f5184049aacd184046e2d11865468ad9185c4902f118404a2a79324c46e2cd0e684a4add184046bac9186c4932e5184049c2b91842474acd18404
  | 3, 1 => 0x9c40982934a62cd0e4046bacd186e4
  | 4, 0 => 0x6ca79186c252cd604dc3b9c95b89e40984a8b4a4f23094405a2c593c99392c8d3c8c351016a7205f23080b4b6e2cd1872565ad53c8c2e2d25dab33d9c960edc4f230e4b37682e518725aa3713c80392c75b8b646171662d74f230dcb4f4f230944059c32d248c2e2c75b8b9409c9686cb4f230b8b025b230b8405a4a791858202c0996b6461716009e4619480b024f230d83e569ac9186c242c893c8c309016709e4616480b3891aed18405983713c87392ce1a08c399715aa9e461b090acb5b279185c5
  | 4, 1 => 0xa032d3c8c2e2bed3c8c38101646dc4f230d6ad74f230dc495a5a79184a202c59da9e4a9c9684cb4f230aab214f230c240591b4d768c362b4d3c8c3607d5b29e461b090adc4f230c253572371728c392c753c83309016a0dc4f204e4b024f230cc40581371708c2b2d21969e429715ecdc5ca30e4b4965a75185c591a791862202b713c8c30949646d94f230d8b3865a79363659c279184b202b393c8c2e15568a9e4614480b4967279185c591a790861202ce1a08c39981693026e1d4b8b536e2f9184f5
  | 4, 2 => 0xa2c593c8c22ad4db8b6461715ae9e461b894ad94f230fc6c58134d3c94462c093c893290162edc5ca30e4b0b69a79186c591b4d1873362c753c81309016709e4095080b3881278ec4050034d648c3623e53c8c251016709e461707eb3870279185c598b5d3c8c362c09b8be46179646dc5d230e4b236e2d9185c5a63716687392b2d3c8c2e1596549e4613880b38722b9187259c3893c8c2e2d25568c251016689e4614480b2d67279187259ac097c8c202b716c8c2e12965adc59a30e4b386fa79185c5
  | 4, 3 => 0x873653c8c392c093c8c2f1015ce9e4614480b384f2308c4059c409807323ac093c8c221015f6dc4f260e4b246e2d9185c59c2791850202c09a69e3b1b1670cb5c23070b206e2f1187256b279186c252b2d3c9a4617161adc4f230e4ae44f230c24058f2791871202ce13c8c2f90153c8c2190480afb4f230e2405a2a79184c202ce13c8c2e0e9670cb5b230b8ad04f230c25c591b5d3c8c372d4d3c8c27901692dc59230dcb3881300e6455a62790e4a202ce13c81271016709e4614c80b314f230ca405
  | 4, 4 => 0x7db715a8c392d4e40dc3b9c9692dc5a230e4b0f6e2d9185c5983593c8c362bedb8aa461c9692db4f230b8b066e2a118725a4b716689392cbd3c8c32901670ab4614480b3881304e64559c279185a202d393c8c25101693023d9cc8ab484f214a240590279186f202b713c8c329315ae9e461b090b384f230c03b59c279184d202c5d3c8c30901640dc5ea30e4b356e2cd1872591b71608c22ac8dae9e461b1604d3649ccd8ad34f230d8515
  | 5, 0 => 0x81371ac9e439c9a55234f230e4406813713c873918da62dc4f2310e726a2c99b89e461c9a711576a78f6726a0c09b89e4610daa6dc4f230d848600409b89e431c9652dc4f204e46169c48d3c8c3d915a04dc6c2790e726a34093c8c391018013865a78b828588409b89e46115a71166e2790e7268ec09a69e461b1a93336ca7918726813713c8c391799cedc4f230e4516a4c75b89e419c9a70dc4f230e4466a4c593c8c39101aa7236e279186c6a4489b89e461c9a92dc4f2308a4169c32d3c8c2e081a93026e29d18726813713c8c39111a711f6e279187269ac093c8c39101aa7146e27918726
  | 5, 1 => 0x525969e46171604d35da79186c69c3913c8c39101a90dc4f214e4516a9bedda9e3d9c9a40dc4f230e46f69c4d93c8c39101a04dc4f230d8626a2bb53c7b39129aa9206e27918726a2cc1b89e461c9a70f64f230e44069c3b53c7b39145a710c6e279184569fc09b89e46171aa3236b27918726a4cc53c8c39101a71236e281187269c3713c8c39135a711d6e2790072680b713c8c39195a9b0a6e2791872600409ae9e461b962edc4f230e4616a8b593c8c39129a69234f230e4406a4c093c8939101a04f06e2790a7269c32d3c8c2e0d1a70d04f230e45c69c371648c36121a70e56e27902726
  | 5, 2 => 0x7eb713c8c390918010269a79183359c409b89e4b915a70cb4f275185c6813713c8c39159aa6fb6e27918456a9c21b89e461c9aa2d34f230e4516933713c8c39185aa2d74f230e44a681279187b2290da9d236e2791872697b713c8c39195a70dc55a30e4516a7475b89e3f1c9a04dc4f230e46d69b4d5b89e461c9a70ed67278fc7267db71b69e461c9a60dc4f2310a726813713c8c3919da9b166e27918726a2c8dda9e3d9c9a70cb64a79185c6813a1b89e439c9a2cdc4f230e46269c3713c8c39169a9f216e279187267dbd1b89e461c9800cb4f230b85559c409b89e3a971a9cdc4f230e44a6
  | 5, 3 => 0x87b713c8c2e155a46ed4f1ece4616a8c093c8c390f5a92dc4f230d84868134d3c8c399b1a71236e2ed186c6a4c59b89e439c9a4adc4f230e46167fb713c8c391c59f6eb6e279187268134d3c8c36121a04d34f230d811690371b29e461c9a9f024f230e4406a94093c8c390f9a71294f204e4406a7c79b89e461c9a5f2c6e27918726a9b713c8c3f1b19b89e4611486416a44cd969e429c9a91216e2791872691c09a69e461b1a04dc5b279185c69c3653c8c39171801026b279186c59c4099c9e46115a6adc4f230e44a69c3413c8c39181a90dc4f220e44a6a7b713c8c39145a3cdc6da7918726
  | 5, 4 => 0x813713c8c390c5a92dc4f230e45a6a4b713c8c39131a5edc4f2310e7269c3713c8439145a89236e279187269c32d3c8c42971a46e74f230e44069c4993c8c39101801386e2c9186c59c3393c8c39171a04ed4f1ece43069c409b89e4e0dda04d34f230d8286a345db89e461c9aa3306b27918726a9b713c8c401c9a71334f230e43f69c3713c9622905a46dc55a30e4616813713c8c22911a71226e2f918726813716a9e46171a9f376827918726803713c8c3918da7133712791872600409ae9e461b1695024f230e4406aa3ed3c8c39101a3ae76e278fc726a4b713c8939129a7d026e2a518726
  | 5, 5 => 0x91b713c8c30175aa7206e2f918726813713c8c2e159a04d34f271186c6a2c55b89e461c9aab496e279185c6a2c593c8c39101a90dc4f230d84869c409b8aa461c9a9edc4f230e44a6a4c09568c39101aab216e27918726a4c753c7e39101a71304f230e4406a4cbd3c8c39101a8b1676a7918726a4b713c8c39161a75024f230e4406a1409b89e46155a91026e2790a456a448db89e461b1a00dc4f230e46567db653c8c391018010269a30d8205813713c8c361a5a8b024f230f64569c3b53c7b39131a7b236e2791872691b4d3c8c391b1a91026e2790a5c69c3713c8c39165a04d34f230d8376
  | 5, 6 => 0x9c3713c8139151a04dc4f269185c67cb713c8c39129a71024f1ece6456004e1b29e4617168b1676a78f67269c409b8b646171a91024f21ce44069c409809e461159f6dc4f230e42767db713c8c391c1a42dc4f230e4616aac793c8c39101a66d94f230e461689409a69e461b1a04dc4f230e4666aa3713c853f1c9a712676a78f6726aabed3c8c39101a04dc582791845696c093c8c39101a70dc4f230e44b6a2b713c8c391459f6f36e27918726a8c093c8c390f9a62dc4f2310a726813713c8c36191a04dc57a791845699b653c8c429c9aa3236da7918726a2c09da9e3c1c99b89e461c8602f6
  | 5, 7 => 0x2710260a7918456a2b713c8c390bd9f6dc4f230e43f69c4093c7b390b99c8dc4f230e46169f425b89e461c99f6dc4f230e47167dbb1b89e461c9a8b1d6e278fc726a8cc5ae9e461c9a97266e279187267db71b49e461c9aa6dc4f230e44f6954753c8c39101a93326e27918726a5495b89e461c9a711d4f20ce44069c409809e4611d800cb4f230b80a59bb413c8c39185aa7204f230e4406003f1b89e461c96a7216e279187268eb713c8139185a04d34f230d8396
  | 6, 0 => 0x4e25e9e461c828d388bb713c8c3e9c9c010276a78f6720534e246dc4f204f6727004e1b89e461b022d518134d3c8c3f1c9e71026e2791872133ce204dc4f230e41379c409b89e47230e4f51a448db89e461c9e71026e29d3c8c393ce22cfb6e27918727a4409b89e429ece4e00953713c8c39045a8538813713c8c2e3d2604dc4f231167279c409b89e461f88af026e279187b390c1c0148812790a720a300269236e279187269c385b89e461c814e00a4c09b89e449c9a930276a79187b393802a30269a30e4206aac09b89e46214e4e004f230e41408829a71026e2c53c8c22b80271026e2308a206004e246dc4f230d8d388ebd5b89e3f1c9e71026e2791a8c393ce25edc4f230fc727
  | 6, 1 => 0x9c409b8c64f230e4f4d813713c8c390a1e7121813713c8c393ce204f26e279187279cce246dc4f230e4f49813713c8c39085e9338813b53c7b3938023adc4f1f8e40a6003713c8c3904404c009c4cd969e390a180138723713c8c39352604ea6e279187279c4a5b89e461f8e4e009c4d9b89e461c9a04fb6e3593c8c393ce204dc4f230e42a79c409b89e4611482f498eb713c8c3f1c9e71026e2790e7b39380270f66e279187269c429b8cb4f230e4f45813713c8c429c9e71026e2813c8c39380293316e27918726aad25b89e461f8e4f3895c09b89e461c9e712f6e279187b393ce204ed60a79187279c49e46dc4f230e4f3898371ac9e461c9c013e813713c7212300270dc4f230d8486
  | 6, 2 => 0x9c46a04dc4f230e4f49813713c8c39059c014d81371187210352671026e2ad187279c409ccdc4f230e4f537db71929e461c9e93026e36d3c8c39380204e76e278e42869c409b89e461c82af38813713c8c3a1c9c0148813713c8c36300271026e230e41e6a4ce23adc4f1f8e4f537db71b29e461c9e913899b2d3c8c393ce22cdc6727918727a5409b8c04f230e4f388b371969e461c9c01026e2790a7201b54df6dc4f230e41479c409b89e46170aaf499c409b89e46171e71026eb713c8c393ce246dc4f230e42c79c409b89e461706cf49813713c8c39095e04dc69a79188739380293024f1c8501469c48db89e461c80af3881371949e461c9e711d813713c8c36380204dc4f2308a0a6
  | 6, 3 => 0x9c401b89e461c850e009c385b88c39081a71026e2791882393ce22cdc4f2310a7270052666cb4f230e4d49813713c8c39041e71026e27918720ebd4df6dc4f23114727a4c09c6dc4f230e4e00a7c09b89e461c9a8b23813713c8c393d2615026e279187279c459b89e4620ce4e009c4a5b89e409c9a71026e2791872063ce204e36e278f67279c409b89e461c81cf498cc09b89e461c9e71026e2791872113d2637026e279187279c409b8bf4f230e4f45813713c8c3c1c9e04fb6e35d3c8c393ce23adc69a78fc727004e1b8721408022d3890475b89e461c9e8b388b3713c8c393d3204dc62279187279c385b89e461c850f53813713c8c441c9e71026e2791879393d2671026e27918457
  | 6, 4 => 0x9c371a09e46204e4f388b44db89e461c9ea6fb76b713c8c393d1e04dc4f2310a727004e200dc461c840d539c371849e461c9e9316813713c8c393d3e71236e279187270052a04dc4f230e4c00aa3edb89e461c9800dc4f1c8501105352604dc4f230e432781371ac9e46214e4f38933713c8c3d9c9c01388bb713c8c39300204dc4f230e40769c409b89e461fce4f38813713e9e461c9e77027db713c8c393ce26cf16e279187279c409b8cf4f230e4e0091b713c7214029a71026e2ed3c8c363ce204dc6a27918727a6409b89e4621ce4f45813713c8c39045e71026e279187216bce204dc4f230e42b7004e13c721405022d3881371449e461c9e713365b253c8c393d2604dc55a30e4287
  | 6, 5 => 0xa4409b8c54f230e4f3881371469e461c9e7111813713c8c22bd3604dc69a79187279c459b89e461e0e4f489c48db89e409c9e71026e2791e8c393d3e04dc6827918727004e204dc541c850d38813b5829e3d9c9c0138813713c451434e204dc692791872700385b89e461c814d026e2791872190c1e9d1d813713c8c393ce204dc61a79187279c45204dc4f230e4e00813713c8c39025a7116813b53c7b393d22710276a78f6727a4c7204dc4f230e4f38813b59c9e461c9e710279b713c8c39380271026e27918336004e25edc4f1c850d38813b53c7b390c9e712371b713c8c39380271026e278b8286a4409b89e4621ce4f0273b71929e461c9eab5191b713c8c39380279026e278e4286
  | 6, 6 => 0x9c4093c8c3d9c842f38813b9b89e461c9e7102723713c8c393d2204dc4f214e4147a9d25b89e461f8e4f3891b713c8c421c9e710276b253c7b393ce204dc4f230e4277004e204ed4f1c864d3891b713c8e461c9e71026e2a51872143802930276a78f6726a6ce246dc4f230e4f38813713c90461c9e71026e279187214bd1604dc4f230e4287a44e204dc4f2308af458b3713c8c3d9c9e04dc6ba791885393ce246dc4f230e4037a4ce1c2dc4f230e4e00a4a7918720a045a71026e279186c08bce204f54f230e42170048dcedc4f230e4d4981371b29e461c9c0138933713c8c3934e204f76e27918727a44e23adc4f1f8e4f3894409b89e461c9c010250a7918720a34e204dc4f230b8347
  | 6, 7 => 0x9c409b89e429f4e4e00a2c093c8c39051801026e279187202352604dc4f24518727005162cdc4f230e4d388eb713c8c419c9e71026e3253c8c22bce204fb76a78f67279c409b8c955a30e4f3891c85b89e461c9e3b0273b713c8c39380293026e279184569c4bdb8c94f230e4e00a4c09b8ab461c980151813653c8c3934ee04dc4f2310a7279c409b8c84f230e4f3881371929e46171e712f6e3653c8c393ce204e56e279187270051604dc461c840c00a4c75b89e3f1c9aa7336e2791885393d2604dc4f23114727a4c09b89e461e4e4f498d409b89e461c9c0138983713c8c393002932f6e27918726004ea04dc4f230e4d4881371929e429c9e93026e2791888393801f6dc6ca7918726
  | 6, 8 => 0x52604dc559c850c009c401b89e390a1a04ff6e35d3c8c393ce252fb6e2791872700555f6dc4f230e4c00a8b4d3c8c39045a712f6e2791882393ce204dc4f230fc6c7a4c75f6dc4f230e4f3893371829e461c9e0d026e2791872143d2a04dc64a7918727004b604dc4f230e4d38813713c8c3908dc013881371186c10352204ed6e2790a727aa4e1b89e461f8e4f55813713c8c439c9e71026e279187a393d2604dc67279187270040918721005014c009c3713c8c2e045a8b0276a79187b393ce204fb6e279184579c42204dc4f230e4f38813713c8c39061e9305813713c8c393d2267026e2790a7279c409b89e461c836e009c48db89e46171a71026e279186c143ce246dc4f23110727
  | 6, 9 => 0xa4409fcdc4f214e4f3881371989e461c9e9f236e3413c8c393ce1b8d94f230fc7279c409b89e461146af38813713c8c39071c01166e27918720534e246dc6927918727004e266d04f230e4c009c48db89e46181801036e279187205300291026e2790e7269c409da9e429ece4e0000409a69e461b16713365a79187205380204dc4f230e40169c409b8c94f2308ee009c27918720a02daa75191b713c8c393ce204ec6e279187279c409b89e4e230d8f388ec09b89e439c9e71236e3393c8c393802a7386e279185c69c4a63cdc4f230e4e00aac79b89e461c9801528135d3c8c3934e23adc67278fc7279c409b8da4f230e4e009c489b89e461c9801026e2853c721434e204dc4f230e4197
  | 6, 10 => 0x9c409b89e4622ce4e00a9bed3c8c39051a710276a78f672053c09f0dc64a79187270054e40dc4f230e4d4581371829e461c9c01386e291187205b4e266cb4f230e4287a4475f6dc4f230e4f45813713c8c390c9e710276b013c8c393d4df6f56e279187279c409da9e3d9e0e4f388b371a69e461c9c01537db71187210300271024f230f64569c41204dc4f230e4f3e813713c8c39091e71026f279187210b8027102390a0401469c455b89e461ece4e00a2c09b89e390a1a71236e2791872033ce200dc64a79187270052600dc4f230e4d38813713c8c3e1c9e930274b713c8c393d4df6dc4f230e42879c409b89e46200e4f388eb713c853f1c9e71026e3353c8c39380204dc4f2308a436
  | 6, 11 => 0x9c409b8a64f230e4f48813713c85390a1e931d7fb713c8c393d4e71026e279184579c409b8ac4f230e4f536e27918853f1c9e710276a78f6721438028b236e279187269c409b89e461c82ef38813718e9e461c9e91388b3713c8c393ce204dc6da79187270041a04dc4f1c850d38813d1b89e461c9e04e76e279187e393801f6dc4f230e4006a9ce204ed4f1ece4e00a2c09da9e3d9c9aa7026e279188739380270dc4f1c8500b6a2c09b8c94f230e4f38813713c8c22829ea3238134d3c8c393802a3026b27918726a2c8db89e461ece4e0095475b89e461c980138813713c8c1ab52204dc4f214e4117a4ce262dc4f230e4e006e2913c8c39029801388eb713c8339354df6dc4f230f6727
  | 6, 12 => 0x2a6fb6e278e42869c409d6dc4f230e4e00a4409b88539081a71027d3013c8c393801b88c39080220a69c409b89e4611450e009c409da7b39081a71026e2791872093cf204dc4f230e4287
  | 7, 0 => 0x9c48e04dc4f231027289f4e204dc4f230e4288004e204dc4f1c8502470000246dc4f230e40a6004e1b89e461ece411700002709e461c828116004e204dc6ca79187279c409dadc4f230fc7280052604dc4f2310e727004e215026e278e4287004e204ed6e230e4207004e246dc4f230f6727a4ce204dc4f230e41489c409f6dc4f230f67280000271234f230e4146004e204fb4f230e4147004e1eadc4f230e41179c47604dc4f230e42889c409b8cb4f230e4288004e241026e27918727a8ce204dc4f230e42889c47631026e279187280000270dc461c840116004e267026e230e42079c409b8c9622791872800409b8c94f230e40a70053671026e27918727004e246dc4f230fc727004e204dc60a791872700409b89e461c8280a79c409dadc4f230e42889c409f6f56e27918728
  | 7, 1 => 0x54604dc4f230e40a7004e204dc46214e420700002a30269a79187260000271026e279184560052670dc4f230e4117a4ce267026e279187289c47604dc4f230f67289c409b8cb4f230f672800409dadc4f230e40a7004e23b024f230e4147004e204dc4f23114727004e204cb4f230e414700002712f6e279187269c409b89e461c8220a80000271026e279185c60052271026e278e4287004e204dc4f23110727004e20b024f230e41470054e70dc4f230fc7270000291026e2790a7269c409b89e46214e428800001b89e461c8220a69c48e04dc4f230e40a8004ce04dc4f230e40a79c47604f56e279187289c409b8d364a791872800002710276a78f6726a8ce204dc4f230fc728004e23b026e230e4207004e204dc65a30e4207004e2049e48a30e41470052604dc69a7918727
  | 7, 2 => 0x9c47604dc69a79187289c409b8d365a7918728004e246dc6827918727a44e204dc4f230e4148004e204dc4f230e40f70054ea3026e279187270052691026e279187279c48e04dc4f230e4288004e204dc67279187270055671026e279187279c409b89e46214f6728a4ce23b026e27918728a4ce204dc65a7918728004e20b026e27918727004e2049e46214e4147004e204dc64a78e42879c409b8ab4f230e4288a64e204dc64a7918728004e204dc4f1c8501470000293026e278e42860053293026e27918727a4ce204ed6e27918728004e204dc4f24518727a2ce204dc4f230f67289c409b89e46214fc7289c409eadc4f2310a728004e204de6e278e42870047604dc4f230e40a700409b8cb4f230e40a7004e204ef6e27918727004e246dc69a79187270054a93026e27918727
  | 7, 3 => 0x52604fb6e27918727004e204dc52a7918727a44e204ed6e279187289c409b89e461ece40a8004e204dc65a78e4287004e2049e461c8280a79c48e04dc4f230f6728a44e267026e279187280000270e16e27918726a9ce204dc4f230e4288004e247024f230e4147004e204ed6e278e4287004e204dc4f230e40679c409b8c94f230e41489c409b89e461ecf07289c409b89e461f8e40a89c409eadc4f230e40a80052271236e279187270052604dc4f230e4147004e246dc4f230e40b7004e204dc461c8400a70000270dc4f1c850116004e267026e278e4287004e2671d6e27918727004e204a54f230e4147004fa71026e2791872700409b89e461c814067004e204fb6e278e42870051671026e27918727004e23afb6e279187279c409b89e461c8500a8a44e204dc64a7918728
  | 7, 4 => 0x9c409b89e461ece4288004e2471e6e27918727004e2049e461c850147004e253026e27918727a4ce204ff6e279187289c409b8d34f230e41180054e04dc4f230e40a70055693026e279187270054693026e279187279c409dadc64a79187280051e71026e279187279c409eadc4f230e42880052604ed6e27918727a9ce204dc4f230f67280051604dc4f230f67270054e71024f230e4147004e204dc461c850207004e204dc4f214e4287004e204dc4f231027279c4ce04dc64a7918728004e204dc4f230e4027004e204dc4f230e41a70052667026e27918727a44e23b026e27918728004e204dc55a7918727a9ce204f56e279187280000204dc50a79187269c409f6dc64a791872800409b89e461c8220a70000271006e279187260054e71026e230e42079c409f6dc4f230e4148
  | 7, 5 => 0x9c409f4dc64a79187289c409b8c94f230e41a89c409b8d34f230fc7280054e71026e278e42870000270dc4f230e40b6004e204dc6027918727004e204dc4f230e40d7a44e204dc4f230e4118a4ce204dc4f230fc728004e246dc4f2310a727a44e204dc6b279187289c409b89e461c850218004e2049e461ece4147004e1b89e461c8220f7004e204dc4f230fa72700409b89e461f8e40a7004e204dc4f1c8500a7004e23adc4f230e41179c409b8c94f2310a728004e247026e278e428700409b89e461c8140879c409b89e46214e4148004e204dc461ece4207000027102461c840146004e204dc6ba7918727004e204dc55a78e4287004e204e86e27918727000028b026e2791872600409b89e461c8500a7004e204dc4f230e40079c409f6ed6e27918728a4ce204dc6ba7918728
  | 7, 6 => 0x55271026e279187279c409f6dc4f230e4288004e204dc461c8401479c409b8c14f230f6728004e233026e279187279c409b89e461ece4328a9ce204dc4f231147289c409b8c94f230e42889c409dadc4f230e40a89c409b89e461c8501480052604dc4f230e428700002a6fb6e27918726004e204dc4f1ece42870000271024f1c8501469c409bcdc4f230e42889c4ce04dc4f230e40a8004e204dc4f230e4217a9ce204dc64a7918728a9ce204dc6ca7918728a9ce204dc4f230e41480054e93026e27918727004e204dc6127918727004e204f56e278e42870000271026e1c8502060052204dc4f2310a727004e204ed4f230f67279c47604dc4f2310a7289c409b89e461c8502489c409b8c94f230e40a80052604dc4f230e41179c409b89e461c8280a80052604dc4f230e40a7
  | 7, 7 => 0x4e204fb6e230e42079c409b8c94f230f6728004e204dc4f230e4327004e204c94f230e4147004e204dc4f1c8502179c409b8c96027918728a9ce204ed6e27918728
  | 8, 0 => 0x9c409b89e390a1a71026e279187b39380271024f230e41469c409eadc4f230e4e009c409b88c39081a71026e2791872143d4e71026e279187279c409b89e461c814f3891c09b89e461c9e71026e2791885393ce23b026e279187279c409b8cb4f230e4f38813b5b89e461c9c01386e279187208b4e267026e279187279c409f6dc4f230e4f3881371929e461c9e71026e27918720a380293026e27918726
  | 9, 0 => 0x271026e27918726
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x515747d7
  | 3, 0 => 0xe53ec849e182a16cdb8c1b66c6a4b716bc8366e3b3edbdbca2a9f8af9f6642be91d14452902174898b21110f80deb7b076cca3a1769836ac7534777b6ecd4d1a6d06fb0e67b9709b5d8d78235c57a077578e991a54cbb34049c3159b4146b4c040a964712c653dcf1f56578d1e8a60fc14d0726a1487e9c4113e04180fedfbef0c5817e70887419601c24221
  | 4, 0 => 0x3e820fa23e2424d33cb8ef373c8fe9d83be31f6a3af9f1043acb815f3aae49b338d9563f386ee7f2377d1fc83748a3e5373f152236f2644334e130963479dafc3421c5533409991332f52fcb32aec18a325dc7203030d49a2e18d9cb2b8a699129e5556728cace6528a144ff280369d82800e4a226a2d50b263149ea262d2617253fc46c24d7b20c2333a57f20b50d531d82b1c51c7e24de1bc116291b1240d71ad6682a1acc67be19ce0d3319c61a9b18f94bbb18a0cdf917cfb5e6110fe6670fbadc190efa71640ba660f50b4e5e760abdb6870995df78082a34e10411e7d3030cd892028141800261d536024d000c021d277f01a1e0b400a4d8dc008c9188
  | 4, 1 => 0xa17219aa9a6c95b29a5e9ff09a125de999e735dc9651ceca961df38294efee178f32829d8d5337f78b7692b08adad9b18811ac8b87433f1584f163dd84be2e708212e79e7ab1aa66791ffd3e78ff95d878d5952f77a00395761e06a9734306217186880d70e7a3ac707d0d266f637b376ea3f8b46ccdcd6b6c79858b6bfb795e6b009cfd695cc9d268ad72ae6782d7ab64b998da61f7b703612abc345e7982755ca650ee5c798ab25864872556c6e1c4565c55425640eba7525dcec9525d95e64fea44844fb2181d4e70ee2b4e1073884dd31a214bd2749d4bac16dc4a5e4afe49eae8b149d6b46349cbb51049a1504849273e7145375e294533f046424c1580
  | 4, 2 => 0xfa9aa7b8f77189c4e184f030e14dbd12d069c1fecc65a63dca2bb301c5fe52bcc3df11cfc37402d7c36d2f42c27e37d1bdcb5816bbead823ba36e9e3b9807cf5b8c87321b4d09c95b3055ca8b2c423eab266e98caea9d582ad972d75acf9dd26ac9efdc0a9a116aba2bd0576a26258e1
  | 5, 0 => 0x27f4a22f26c64b78263f88cb25d0f5aa258c767f2518ebd6240bfb012364e35d23237df422d491e9221dd4e521f5a374218439e52175b130217260b4216e901f211b2bbf203ddec11eb762411e7549d81b8d6f6e1b8906521b5b8af81afa4e3718957ac017322ce517176964166b65e114cfff1314c4607c13b29bb1137137f4124c7fba1248d40d123d56b511f990d4110b5e93110222c90f6698640f08a5480da349700cf5a41b0b47be350b27a3d7094be5e5092157b207dece7f07c7a69007c10aad077bf56c06bd0e6706af18a506a059fe0662d69e0652159c05a45f4b059bbbec03b4eccf03ae13790396693402a2477f02468573003234bb0001bb94
  | 5, 1 => 0x4d9524944d69575f4cfb911f4baefc7d4a934627497f195e495d29f348aa6e2747001d5446c747ba4694f639441b4a4543d1fe1843775f6942b1e2b9422685c140b8bf903f0eb1393f0e5d2b3e4c85913e3447383dc8c41f3d30b03c3bfd68c13b75249c3abfc4d53a43d5b73a1b346e39c554d339729421388c5d5e368b4f253658df0335e60652359628fe35313075351beb3c350ac79b336fd88132e627163278229f314bcf813149dd45311466372fc47b8c2fbda7f72f48c04b2e0d82922dc3ca4b2dc263792d77fd5f2d63d8e82c8fcb582c007b722bfc93532bb30bf92aa37cac2a2e578b2a1bd0cb292c9e0628eff1de28bc06bc28b3b8d5283b50d8
  | 5, 2 => 0x88335b1588118ede87434bd684860e84846fa69881c81d008187d48a7f1b812e7e7817487d605f1c7c3e2d657aa13872790657fa78bb7a977893b53877fc6b5a770e2f3c76d6a60a763c5898762f1f5075b73b31747aad96740679a8731b754872f6209f71e8037171b88a15708d88746fc8d0b66f7a704c6eb24deb6e5168706cc14ff86bb1542e69f04ef669721a4d686c3fdd68294ac16819cc8f67c517c567a90445670218616627472d65fce89e65eb8a4565b8e75f62fcb05160ed90335e9a19d25c887cee5bb8f9d05ba2c5715b7e571d59481e4656473f6355c3883c546c40cc541596d653761996531c865553090d79529089d65100691750238413
  | 5, 3 => 0xfef99271fa09a836f73f9c8af1ccb780f10ea725e875a48ae5500e8de3e137cbe0d32ee5e06e12b9df793740decb383add381c61dcd92e7edc841046da7d70b1d873be9ed662907cd5eea4efd395ac9ed2cc0c73ce3023bccdb5e839c8ca0367c6a0656fc4b4ffdac2b4164ec291645cbcb958cebbbbc3e4b77cab09b18edde2ae8781dcabded5d7ab414e51aa749d88a6fec268a59641ffa41e7866a1b84347a0ca53b1a0469c3a9d9ddac49c82f0399a8bf2f9986c47db9635ce1c94f1bdb494b8fc6b9495b608942e06ad9413a47e8efc237d8df7b85d8b7713ba8b3180938a34fa96
  | 6, 0 => 0x1760392b1629db1d15e7fc491573675915562e721552f95714453ebf139772b7136bacc9134c05d712d6a0c812c918131145c8d810a312fe1090ba020f6313a40f40a9aa0eafab870eaf0d040e8cbb710e86fd430e2e857f0e2ad3fa0db243bc0c56f7990c349b4a0c27c5110bf560ce0bea15520b2be7f80a4e9cf20a19791a0a180fb8095726280895da1008941dd8079fcd26071e7c5106b58f3a06a5ae700699e534063b09660618d81f060be0d805e58af105ca861305c031fa05860827053ae03c0531a55b03d5d59803c944e203c87abb03ae816103ae12e0039f437d033dbf9502d07892025d449d01bba76800b5331d00a6a566004e69d8004b8505
  | 6, 1 => 0x341ff05233c68f8833839f76330e57f9321f505431844e7731135dd73065938f3054c9ee300e77662fc0150f2f92f8b72f0ccf702ebd9dbe2eb82f022e3f863a2c3f76c32c21269f2c10df382aebde792aa99dc32a663d5029470ec32905f00c28b767ce2850900627c853f6271a872d2664019f25200c1523de967923c38fdb23bd60d4239ac234238c6906227eacd121eccae72182a52a211ff1cd20f36b931fd0b8ce1fb795ee1f8c3e1c1f6e31141f46d7661f3625421f353c741f0d3a0c1f082e481efe72631edbb55b1eabdd0b1dd645641d0ee0d71c78741b1c3653981bd85c561b4d99221a83695e1a83179a1a640f9f19ff306c1866cdcc18142b2c
  | 6, 2 => 0x4fed961e4fa90c854f773d274f536a1f4f460fca4ead121c4d0dc7b64c65208b4c46e0724b75a07d4b46ddef4aa7486a4a1f134c492a6f2748c600e6486f62a04833cfa4482821b747d2a8f647b1c37047a1cda7473fa41446cb6d76468bc971465782b8459198f844ea43a044922eeb4430d56943851fda43137db942ca3751421e49fb42086d95420695f8419f430841827e3b414124c6400a6dd73fe2dbea3fb39e523fa025763f0feb923dc95dd93d9331233cd297813cc247da3c8c97143b5f040b3afd1bac3acf92243ab9e7c639fd601e38255189376c0e9736e895fa36b4c54336aaaf183630ac49360d420136032b5535f1257c35ddba1e34a9b9d8
  | 6, 3 => 0x74e5e5ec72f69da272035f3e7163acc56e1eec876e1d122b6dd892366dbe8a8f6c93af2c6c12f95e6c0dca716a1a286c68e936ff68d545626871aaeb67d20945675de12e6723e332669cb7176664681965aada1b659d6ff765833ddd6574f460657419dc6552e43765529294652acd35636dbe0762a6fcdf61c6634a609d91a56055920b601f8c985ff7e1065fd034c05f6ba7605f2b928a5e5a411a5d53bf5c5cff1db95cc4e2495b5370135a9bd7505a29cb2b598adc4a596459e558484c325730148c56b167c6564985e45607a7ac55ce77fb54d675d254c10d645461cf9e545c2fc25445861354401c42534287e752b35c1750519f22504c1d705040d64c
  | 6, 4 => 0xa3266056a2a45880a2901da0a244fda5a1cae14fa132bf7ca0e33059a0d2457f9f35ade99cfbe7719c4843469b1e99d99ac101b099e472e999c2ba8399282374985c4cdb963beae196282d8095f3a8d6952bd1a393f92989938d225693474964925b160d922d59fc9216147c91c17c6a90dda9459099b3d88c8b90708be065c78b977e488b0db4c28af71d8a8947c447891a0836877dd83c877053dd8740713b86b1a6f686af68d28517f54f85078b7f85035fd884ec615183c13867832aedad81479176810949bc7f5182eb7ef7a8a47ef1e3d37ee58d237ee3d1ce7d3cdbab7ba1ec917b65b14279ae65d079a51e717985bfe977faf31a765eaa7e765bdcfc
  | 6, 5 => 0xea7cfb88e9278428e861b5bde71d38a6e6db4d9fe5e76a51e4dac863e29ed4d1e18d9322e04ac203dfff19b9df8a6e6adc05b9bfdb0262e9dae76de0d8ceea5cd79ee78ad5d1963ed41df983d27b5de1d1c7c4e9d1bd929bcdb47e71cb43930acb315010c970467bc93570f9c789e70ec75bab2bc50e3465c50ad69bc4c1333cc3f084c4c2b17de3c23f417fc04d9053bf632470bee3244cbe988bc2bc5e4167ba1e2ba7b8ff1cc7b8daa434b8cd70cfb6f8b981b651adaeb565ba5cb51cc120b4ff91f3b360d882b2c8b1b4b2249696b036df86af3610a2ae4f66dfad9f6909a9e0ff3fa980774ba921153aa8032c73a6cc2de2a5c29a57a59d457da4b1c12e
  | 6, 6 => 0xfef0f0e3f8d9b8c5f68a1211f6767269f584b50bf459197ff23d564cec7a79d4ebdc72e1
  | 7, 0 => 0x2a9d8a602a9a458d2a68411e2884a50927fd175b27398efc2617a86e25e5d8d7250ff9892407f31523df70fd23d6237e239549d223185a5921cff60521163dd42030dfe71e9ba8531dd623fd1d530fb21d37b7a41c4db2ac1c2dc0501b8a2a4d1a23e60119fa8610190653ed17c43f7016bc2f8e168a5ff71650ef48163c1c4616351e6715caf9c6157e88f2156318a31550a7c81340f26f12b002b01236ae9910c450b810bfae3a0eb775c50e660dbf0d64a54b0cf3474c0c5658660ae391f3095ce55b0959a1a50927d20e0795388006e278b30621bcb105f52ee80531a68904e87c6c048c08bb03fece160289cdb30217e1fb01b5409c0154e7dc00ff84df
  | 7, 1 => 0x65f64f70650f6d24642be2e96173fe3c6015967e5f6448e35b874dfd5aa613ad5a8f8d295a159d7e597798a45842ac4c582469ca5779a7a6562d763e5597be3055803bcf547f020353bb3ddc5305624e5218855c4f80656f4ebcdd104cb5fbb04b92330a49f6855047b3efed472304f3461d3f2b451c239344b5f77343a7f21b428330a742516110422a3ba540d129fc40cd81c63ffd306b3fe988513ec947343d6225413b2c794139f5be6d38c418013892486a3818e26d37e6091437bebb7e372c28c3362be1f534e7f35f340051b4326d782b30bf5e382fce29622eafba6a2e197e612e01fc002d7069392d14b3522ce2e3bb2b3d75ae2ad195f82abfb451
  | 7, 2 => 0xb8702ec8b4620435b15cd416b10361eeafb924fbaefd2561a9ebc447a88adc4aa79dbb70a78e4043a42d5a529f91ea6a9ebdd6909de318e49c3d73b99bee56c19ba3bbe39a9ac44d96b7305b95b70ba494e333d793e0683c917213098f625db08e383f908e19ed338dd8e7c18c73d7bc8b0c90048ae15b678a38aa0889772a62840f8520839f1ae881ffcfc781b0cde3814fc5a67edd703f7dd0af2b7cc1fca47ca387a07ad46093798dfcb4781bc2b37715f6c976d3a447750652fb74c3eeee74b40c4074257c1472e8e114714e91576fff7d1a6f0e17086d90278d6c309cb26b57b44d6adfe1da69c9578a69b4b93a696ef2ea684b7bdc67782b6766ddf11b
  | 7, 3 => 0xfd97ce6cfd8efdd7fc33da76fb7f487ef67faedaf451128ef4190703f1b29681f0354083eb5cbcd8eaaa5d3aea8ba33ce4c655b5e278049ae0d0f70edeb960f8ddfa2eefdd128d44dc2eb7fddafd4990d8ed9437d682a4c9d53391bcd3bd75f4d3951635d148964dd0be4e16cfd6ac6bcfc9d167cf098723cba1d0b0c6654b42c2188f7dbf3fdaf2be90c482be35702abb74f02abb5ea80bba770660
  | 8, 0 => 0xf26ace51b83b10aab62b5b51ac474e3da8df97ca9b7d09e18e41290878e182fd72f4d2be5163432e3d852d2f3d535d98358073662cbe2c892bfaa42a2460cc0d14fc82981225ba79113e18ce
  | 9, 0 => 0xcfa8956b
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xff7b6dc4bcff6bf386bf84da6e112ce7616582725a28f4aa565c554224bf2b3d22d5e3c31fcfff0f1bd6e5fa093c1a85
  | 4, 0 => 0xf00ce89fdf79e946d92d60cccfeef622c9cf9b2abc909163bc8b7d0ebc0a52deb9cad5bfb77a91d2b5250397a4ba8d6f9e1ec3c199e472e997cf661497c37dc3968c717d8c2077c48c147b2d8aa8d3017db3dd297d6ff1357bca5e3772a9d77e715c0dcd6cf13f4d6c5376d76c3bf7f26bcbe6796869a9616702186163e7f15d6398049c47d5a5714683dd53429a986d41e6dad83b81cbe938d9a34937e967dc35b035f03573ec832fb5ac3a2bda911d2bc4074d1fcfff0f1f76a1521ea04acb1b3c48f819af9765186efe62172c5805104b51680e790e390dba21330d77791f0bbe897006384fe3062756f7047ce32b03890e2f02fa6e7a01b0f9f6
  | 5, 0 => 0x141b581413f5d1f013f3aabf13db14da1399d4ad13723b7e12eacfaf12d6a0c812854007126fd1931244b13612102df611fe4dac11213c67110b062410c543c710a312fe1008a0060fcb954b0ef429990ee598a30e8cbb710db243bc0d9be72f0d9bbdc60d8b549a0d52d4a70d1744ac0d0f6e080c1355e90bf408000bcc8ed90ba8650f0b6854870b383ca40a84b4d30a5c3f6e0a3027e209f9dded0992c861091655e808bbf17c086ee900082f59e2078fe0c90709c53a070833b00575cfec0569895f040d277d03ae8161031f4edc0302ef9a0289d978027a1f2c0269da2801f6685b01af63ce0186c6e2015a35630114915c00d36c6c00abcf19006161c7
  | 5, 1 => 0x2bfa05602bf4f46d2aa888922a68411e29e90d79299ef5ec2984a78c293a05fa2896814b2884a509266691ca263d6df1262f49d325561ad8254b08aa24fbab67248c7b86246b1177244a23d1239549d2238667be23431f732336147f231acfab22b037ea21cff605215f74dc20f0500e207e77eb205427cc200b20d12007fe6b1e4409c21dd5ab541da8753d1d82611d1d530fb21c9f2a1c1b4704eb1b21f5e41ab5ef901ab557771a80bdfe1a790b581a628b5f190653ed18e4c93e186c6317184327da180dd2a317b6230c170e99f716fd355516c72d47169a75ca1677e02f1606534315a56a381538028514ff697a14b446e914a1ab611444806a141e1b20
  | 5, 2 => 0x4b2bb3524ae485644a1421574963b1ab488c30df480430434737876f472eb9b546999a2b45f69db6459ecc52450350c7446de8784414189e42f449cd42bff5344268459d424ab68041f3ff0f409343454032999d3fc470bd3fb39e523fa025763f6025603f3f45e73e5eec1e3de5ccb53d30bc4a3cd96faf3cc247da3c578b583bb83dd93b7f98033a24e4e039e0825c39df817f394ceb3d38b3a14938aa3a0a387aacc138573d1737eed74237d6d87d37c5123d37a56dca36f329a4355d9cfb354c16a534dd267b3340d3ab32f5261f32c8856c32c0d4e1315d3796300e77662f23c2cc2ebd9dbe2eada5dc2e8684122da892082cd853462c6ddc5f2c27806d
  | 5, 3 => 0x706025d270578f52705321216d4c140d6d31be926cfa4f996cf308546c4e74a96b62beb169b0e36b69819c1868d545626871aaeb684b7bdc68307a70657354826555f6ab65529294652acd3564fa815963e6797b636dbe07622c65d461f4873161bc174c610bf0085fee59e55d7147975d07c1a95c345f4a5bf386a85be0f23b5b74ded05a8f8d2959d97e7659602da858b69a5b576ba6165760f7ed56b093f6560888ba55ec3543556e1523550c5090547b69d1545c2fc2544a7e3954401c425405b01b525c50155256e07752389661521d712250420b7b50223ed44f4ed0544f35b5c14e6e2c5b4d5eeeec4d5218fc4c0dfaf74c09cf264bc9ddda4b6b3dcc
  | 5, 4 => 0x9674ebce966f2c9b9652c83f96414978960bbfab95de9b6795d59fa595ca9193954c6a4995474a6593bcbcb99216147c91f8039e9099b3d89023d7c28fa2db608e7d2b6c8e0521df8c73d7bc8c1112aa8bc8c99d8b63db1d8af0c38089e7e4aa88f1cd1887d460bb87b65dd68713f88085035fd884ecaac184ec527e84e7a35084867d0f83d235b3836d7de682b2abfa80140a8e7fafa4a17f621b007dd4f9be7d83106f7d39f3ee7cb9a8927c918edf7c6de07c7c5f49947ba309c37b239c617af9a3267a5457817a4924ac784207737837739775dd46fa7515e26d74d447c77456b2d37449de36741c247673f37a65739327b272ca273171240e697066477d
  | 5, 5 => 0xcd080c54cc776611cb8f9caccb43930ac8594d30c732b840c71de2a9c61a4452c5750d7ac50ad69bc41eb727c0d6fd32c07ae586c0452581bff1437fbf877764bedb8868be1849afbdc3c0f6bd79e2f8b9fb17c9b998bb1cb94380d9b81aa931b7de38afb6e470f3b4ffefc0b3a017e5b38063d6b377e6eeb17ec5abb0c6d465b0b7611eb064cf74af7078beaeeb1122acd7f285ac4a7f42abb7e296ab81ba4fa8d95331a8705fcca7888a36a6df2fe7a6b03167a6743807a661edbca5b504a6a52919e3a4aafcaba40c209ba200aea5a1604b1fa12f484b9eb631449e9b1bfc9e421b0e9db9ee449b547eae9b1e99d99ac635e297edb93397aafb37969908e1
  | 5, 6 => 0xfd08b6fcfbf24a85fb1a245ef864f3e2f802015af7e57edaf5b0e926f0ef26b1ef30ed78eac4c578eabe8216e9695b01e5074a8ae3684356e34f8a29e29ed4d1dfce4569df8538dbdc2eb7fdd9ea619cd88127f8d82d3434d7ffd8c0d704952bd6b1095cd4ba2216d23450e7d1cbbcc5d017e023cfe87d51cfa8956bcf7a062e
  | 6, 0 => 0x528227605235ddb051b7e840510eef90506fdb404c6648504a851ed049e14f50497cdcc048ab3680479898e0440dccb0406d2f5040397f903fece1603f888e503ca9b7903b10bd303a7fd61034e06d2032f36250327beef0326905402d4a9780289cdb30285fcdf027afe0f024f8b0202446033023ff2f102356745022caa2f02282e8e0217e1fb0217775a01ff198201fcee8701d662b101d1892601cd502f0194e3600186c6e201665d57015d3c04015be5340138589e01280e1a00e3650200c0044700a5be94008f278e008077bd007d130000525923004d618500470b34003402a4002ce9a80025bbdf001d0909001c84cc0016c15c00153b9d000c31af
  | 6, 1 => 0xdc61ea20da5b8f50d472d010d3d76c70d397c100d3754130d2852360d1236e70cc09e420c8464ae0c8112c00c4fca250be87ff40babc5f80b97b92f0b95c47a0b3e60670af78f690ae92b480ae322ee0ab1c8cd0aae30530aa9618c0a8336a80a69b9ad0a6271440a33146b0a275d1009fa2b4309e2b7c009df784709757c0b096fb6090955dfdb094f0201093548c8090aca9a09099c5508edfa4408c6d7e008adbfcd0852bbeb084113700829506c07fa4e8907c8ee1607bffd9207b98b74079bc42f072c977b072058d10719d7cb06f0d24e06dc44c706d1eae6062607d5060c4a4405ce95ed0574c74e05584b310549e1bb054530ac053cf46e053cbcbc
  | 6, 2 => 0x148b17d81440f97714252133141b5b1213f4a65913ba086313b732f81345929a132f9c971324cff51307b2471300aa1c12fabc5d12b002b012825338126fd193124f57db124d3dea122c16d9122aba1412280ee11225ba7912057d5b11f038d711ddd27711ae748b119a1ab0118afa401184696e11766eab115f54ca113e18ce1117204810ed46d210d870bd10c450b810a20375108190fd10621403105aa93e1051234110434d3c102c67cd1016ebf00fad46660fa07e110f9cc2790f6a77330f5ce4520f2a92b10f17d3e70f076aef0ef429990edc993a0eb8ccda0e8ed9e10e8cccf00e7ddbf00e725ccb0e2b2be90e1586fb0e062fbf0e0597310dd8c19e
  | 6, 3 => 0x1af49f1b1aded1081aa3a0711a4d2fcc1a47d8751a46f9141a2c42541a1cd06a1a0fcc0f1a08f06c19ed7d3319e31cfa19bcadaa199dd3a11978ea2819714e5b19647f9e195e16eb193e0097192820c6191046c818fdb16018fa4f1a18f3b86618b9e91118a3e86d189622f018858df6184685851834fe35181a14bf1818362017a82fff1774483c1767b619174b2b9d172b88311727f312171431a51703bfef16f640c616dc16e8169186b9166e7b2316699f56165fb7221650e8ca163d0442163c1c4615f2b5b615efa4da15a116761580c9fe15466e111512992c14fc829814fbff2c14f845ed14b4468c14a97a2114a1ab61149ccbe71498a05d148baf26
  | 6, 4 => 0x239549d22392b5b8235429f022c10538229fee802295c1f62263462e223185bc21fce82a21e0d1312172c18e215ce55a210f5daa210c939220f0500e20ddec9620b6f16120ad974120811cef206d9d462034bafe2030dfe7202160a91ff3cf731ff3551f1fc8264b1fa27b301f8f24841f3041fa1ed434a41e4409c21e2fa2df1e2be16d1e0457651e002e0c1de76d211dd623fd1dd15b4c1da944821d912c961d301ce41d2894211d1faaa91d1bb91d1d1725761d06da9d1ce213361cb919081cb548291cb22e151c9f2a1c1c8f92011c81116d1c80b50b1c60db7c1c5005eb1c0ecfa91bc63f1a1b9a2b9e1b9406511b80275a1b7e70131afe4d061afe2083
  | 6, 5 => 0x2c01be8c2bfaa42a2be1ed4e2bacc6ad2b99c1022b819e392b4a04172b3d75ae2b033d762aee020d2abfb4512aa0b7f92a6f9cb82a6ec42e2a6474fa2a196c6e2a128dcf29a5044929898d812949c03e292e1a0f28e7b6f428cc00a628934d4a285acb93283d75c0282e8bad281ec06f280bd11a2800597927cd779527b2b7a627a8a9e2279a66d5277e1a5227694fc3273df232272ec92d270de750270ba1da270a3e8826e6ffb026df849926cdd1c326b80a6a26402a13263f7bed2618eab32601a98025f8c00825f84bf425ccb0a925c2553a25a7a4f62571b310256a30712559ca6a24e0059c2460cc0d24554588242d38bb2429289023df70fd239b4717
  | 6, 6 => 0x3579974f3578abd93538de0834d621d834d336b734c51d0534bc029534b6da5b34966333347eccf734788a223451d36f343d3f27342c2add3407b6413399c7ea33805f0a334819e433402fc7333d8a5932d46c1232cd014e32c12f7032b7086032b1eb813292bc68326d782b326bac3e3216de5731cbf566319b695c318849e3313f0c00313d68ab30c743d630bbf7b530a4495b305ba68e30198d562fce29622fb69aaf2fa17f0b2eb7a1322e8fa8672decd2b92dcddb432dc2c8ad2db86bcc2d94c1f32d82a8812d7bf5c82d741dd32d4a26312d3c8f212d395e9a2d2774362cdeb2052cdca2302cbe2c892cbae2a62c97d6102c6645892c44e3cb2c09c1ee
  | 6, 7 => 0x3c6d8d5b3c64a3e33c60b2573c112e413bed8d0c3b9be10b3b54ed963b4d841c3b463bb73ae26b743ad6ae233aa2045f3a6e442f3a576e813a4e802c3a3d1ea83a3ca5a239c4a6ed399f37ea395ee34e39512646391db19638ed5e4338dd82e038d1fc4338c7d06438c7938638963a623887e11e387f2556387178bc385e44713829d5e43818e26d37eb573b37dd8af237d8e90d37b33d48379cd69c377e612d375e5156374859003747a4dc3745c85c372e9dda372e45fb3716c8233700d55d36fe31d536f992f636b50cbd36a842cc36876e4f3677fdb0365c70273655489a363aa8fc35f203cb35acc54e35aabf193596bf16358c73d135848fde35807366
  | 6, 8 => 0x43e9dca143ad655e43aa5f39434773814337116543220868430059e942c36fa54281eb3c427ee67f426ba3d442597df4422a3ba541e47f6341abf14241a50f8e4165ebcc41505c584112530f4111a1cf40ea476940e43e7f40cd81c640ae57bb406b11934045f65440279af13ff446f33fa3e73c3f94ef243f81582b3f5d10c83f5bde9a3f552e033f1eeab23f047e373edbbe7a3ed40dcd3eba710f3e982afe3e83bf313e826f0f3e78ec023e6fe89c3e5905f33e4210e33e3a7dfb3e3117003e29dc7e3e289c543e15d5b13e11ba523dfe595e3de9e73c3ddec6c43dd466f63db9d4d83d852d2f3d84081e3d70af193d6225413d535d983d22aafa3c866c2b
  | 6, 9 => 0x4b0c6b594af0b55e4a7d88f74a5d47c24a2c4cef49fb5bc049f6855049d696d349c2e39a49a96e3449994cc2498fbaaa4985c22c49828f52496b430c492abbe34924fd6b48e74d2148d84768486517114814080647b29bd3478ef12f478ab24b476939b7474bf1224749b0ee473c7bb647227bc3471c62374702f1dd46b34cf54688bdeb46838239464f8f21464c22f04642d24446349d08462bf0254625440a461d3f2b4609b30b45d6602e45d399b645d1439045cb99de45a87d8c459eb930459451794588858f45283d93451c23934512c66a4503938f44ea34ae44e47a8744e2a66b44d2b6d64487e8594472abe8446a2cdb4428726944259e86441f5116
  | 6, 10 => 0x549fe789543669c954185e6053c3239a53bb3ddc53b9f12c5371382c5366186e535270545305624e52e9694f527ca0e25240b95551ec5d0b51bde7715163432e5158056951568e1350e6186650ddf71b50cb0d4450b028dc50721c9d504962e5503461b84ffb91224fea67484fa226004f75ee884f69c9b14f2dfeec4eee906d4ee5b17e4ece41c24ec3b2ce4e9561444e46e9ad4e2f75594dfda5c24df4aa364debdbc94dd8d5ba4dc031c74d8724de4d66f44f4d461d654d2e924d4cff873b4ce4e7a34cc066284c43b3b64c3af7664c1ead344c1240d74c012c484bff3d104bd5b1904bad94104b91ff284b8c01bf4b81ca704b79a3a94b40bc224b0d7762
  | 6, 11 => 0x601ee3b3600db4d56001ea665f8d90a15efa80fe5ed89deb5ed10afe5e8b73265e75f5935e755d375e752c5e5e38057f5e2c39025e16386e5e101bc55dd94e945d9274e85d7181575d70e0675d6ed5b85d6c3af85d5bc27d5c870e935c7e16d95c73cff05c3a42645b816f645b3909465aea06e95ac2cae15a8f8d295a83416c5a746ff15a3bd5bb59e1292659cb9be959912e965986352859835287594fbc9d592fd8cb5903162458ed7d9f58cce50858c3cf7f58961f8058850b96585ec7cc582469ca57e1b8c357d066095785283d576e91515761ac695727209c56e0ec1e5659a0f85631472456209b3b55ea2e1555994a3e559323a8557be60f54e72036
  | 6, 12 => 0x6a4001006a2c45b969e376d869c9578a6994b48069404e73693e2d45692bef6f692a31116925e4cd6922c9a5691961c46912908e68fb12b668caecae687507fc684b7bdc67e7ea0667d8659667d3ea3d675ea4dd672ab843672425df666e4a51666774fd6665c59266583ba366564b236620fcd666126ee065f64f706590a75f65558fc6654f0256650f6d246508425c64cc47b864aed4bf6457bfa4644ff6d1644d1b13643571e3640910a86400085d63d38f7f63a494fb638e03fc63504674633d80d2630939c362e9969e62e94d7262e803a062b2d20e628c0e5b625e56646234fb3661e4c91561c2eb9f617f6d0e615da9ae6119e6e660785a0b605da79c
  | 6, 13 => 0x765dda87761a1a3a7614e6c076056dfe7553242975473eb87511d898750652fb74f4da6174cdb47274a5a42974718169743720e5742c197074242917739dc456739327b27330ecbf731c419b72f4d2be72e8e11472d9fe3d72d99ffa72675b7b71e830a171e2638b71c74fec7199e86f71868ff9710889927033918f6fb9442b6f8f7cb36f7107af6f4d930f6f21ddbb6f20aea36f142a3b6eaec2eb6e6a30bb6e57255f6e4b94f96e42f22b6e330a746e07da1c6dd32d146da6f9a86d9afaff6d9a640d6d9741ef6d9479d86d2f7d616c8003a76c67195b6c1aa1ef6bd91a236b8d51cd6b857bf06b654a006b57b44d6b369e2d6b01ca176acffde16a755c9a
  | 6, 14 => 0x81d0162481ba158a81b0cde3819f304c815f68f580f90f908070cd6e806e93d5805768a97fe758917fc69a637fbf5fe17ed5c9487ec09c507e89d71c7df8c94e7df7cdf27dd4f9be7db156af7d323f8d7d0a81ae7cc1fca47c9649ba7c5698d87bf4d4287bb463df7ba9fde67ba3296f7b66c70c7b3acdb27b0947fe7adafaaf7ac2c32c7a757a167a59986b7a44ef437a3926c579e47c0879c5dc5379a63e49798dfcb4795f3773790dcf477900d62a78e182fd78d0e78f78c8b9dc788f5d64788093db78785527784d8074784a46e8781e2bd278119c0777e6a99577e5c02677ba28d47756b6b27734957d7733ccd576b447cd76882ca7767e51137674ed76
  | 6, 15 => 0x8e4129088e383f908e1f697c8e19af7c8dde3a5d8dd8e7c18dd0e0628dc6cf0a8d54ff4e8d352bbe8cf6e4b78cdd8b3b8cc165b48cb656dd8ca4644c8c8ecf688c73d7bc8bc5b7f58ba1e0ac8b0007028af1acee8ae15b678aa0827a8a969cce8a8960708a7edecc8a5fa6238a2eb3db8a2b4ec989e3881889d4cfed89a30056896d27cd8921db8288f0275a88e17485886f3afe886b3abd881f649287d855a787c66671875524e78742ab888728eeda87048e2f867fd75f8651c917864c954885bb21e9859a7089856b2a288503427384d6b3c883d595f6838beb63832df40c830c714b82fb100882a725328276ff0b825d52bf823c735a81ffd98381f9f993
  | 6, 16 => 0x9cd736839c3fc2979c3d73b99b8b68e29b8028ad9b7d09e19b04ad559ab3a25b9aa008309a8e64259a67714a99d2b59a99b9ed2d99b8d13c9974733c993a34789927785098a45aa19829e5d19813094b97e7ec3497a1568d976876e897677df997627f9897486d069719bb9597116972970802eb96bf0f009614856695757f6f9492d0919477877894612d4093ff640b93fe54bc936f26e192f98bc092f890fd927b9bc992710ed392254a4b91e41acc91c9e51b913b6f5090e19c64907320929070bf9c90532bc8903ef005902ae4a7900c6fa38fae31208fac8dc98f8bb0938f7abe328f2330f88efab8a48ec07b148e9eff038e5c83048e55e98b8e43df82
  | 6, 17 => 0xb3b6b49fb3b1313db3a017e5b2613d91b1b107a3b1ac6c79b0e7c1b9b0a39a6bafa65bbcaefd2561ae7317e0ae04bb90adb2f26dad66d3b2aced37b0acd7f285ac474e3daba6e324ab84786aaaf6a4a0aac8a0eaa9ebc447a9e63af1a9c2cc69a978a4f0a9619ed2a9520d95a928feb3a8df97caa84d038ca7c35a31a7b0cd67a6a4f087a68e8f86a61af28ca5c920daa4e7a17aa4737e6ca471e6c2a4559c6ea44616f4a438f03ba4158af2a3ff4bc4a3faefd9a3a45712a2a69958a27625e7a25c48bca23f3d85a1a12793a1493a42a138a02fa09732a4a031da4b9fdcbfbf9f459ed49f2e7d529e4e953d9e4a436a9e1501559dd9fed89da34f3a9d16f2c7
  | 6, 18 => 0xc84b5e54c846aaefc7830479c6dfe46ac6a25f95c5ac45b8c4c3776fc4bd91f1c41f67bdc417990dc3c5f814c3bb24a2c3220cfec30b278fc26dd4a1c268c858c2660d64c1ecec0cc1b1d23fc1904715c184556bc12a6389c115e2f3c113a337c0d139c7c0b8f6a2c0521eccbf422e5ebf03eddebea94149be0871c6bd9e1777bd5164d0bd4fecaebd03b27ebc7a001dbc72b933bc58468fbc214c85bbc53bc2bb76b79ebb74f02abb457546bad270a3ba5be848ba3740f2b9508011b94380d9b8e6cfb0b8b5f2f7b8aa2341b8895379b83b10aab80a70d9b7efbc24b7d5b7eeb7c637a6b793a808b6963678b6359f8cb62b5b51b4b1c4feb440c5f9b40ad712
  | 6, 19 => 0xd958f121d9337847d8f802fbd63f2d6cd62813a0d5cab569d5c38db8d5b5a83ad5413b1cd5303269d4441d10d44326bad3bd75f4d35e906cd31fcd53d2ecf9b9d2db678dd2b7c03bd28d3060d2607d92d25f22f6d23af9bdd2042c38d1a64e14d0f7e113d0d86e53d043a2eed0348266cff20667cfe34fdccfc9d167cfa8956bcf50fd14cf2e8b45cf02b599cef3b6f1cef2fd78cef2d6fdcef0fccaceddd82dceb4514ece944261ce0c1a0ace01e2f0cddfee63cdcc212ecd67f74acd40f3deccf74ce8ccce3764cc76decacc6ab8adcbcba584cac64c69cac4283fca72be9eca621dfaca61a1ddca3744edca293da0c9b5272bc926848bc9080ed0c85aa6b2
  | 6, 20 => 0xff9a7feaff1be114fef1d976fe38b913fdf48b3ffd9633a8fd08b6fcfc33da76fae8b449f97dacaaf9701d7ff9412ac0f819d907f711c5cef5be6ba0f52f2ec7f2bc91aef26ace51f1b29681f19bc443f178f8ccf10a2eaaf0e27302ef97a000ee195d1cedb045e1ec93cbcdeb84ee27eb64d2e3eb255a2dea8ba33ce9f58762e9d38924e958dd94e93a6890e8f514b9e899e3b1e7265df7e6564ef6e42d3545e3cfaa7ce3acd7b9e33f946ee332b96ae2f84d18e2b37c65e0f9daf5e04aae47df0ab8b3df04afe1de5e4c10de14b0f4ddd2f71cddb958e2dd128d44dd077349dcf504ffdafee12eda27087dd9ea619cd9ce3345d9915234
  | 7, 0 => 0x10c2f0c9107d7264103d464f103b6d6a0ffbd6cb0fb9c2fe0f796fce0efbb3fa0e15e3bc0e0a2d370df9d8920d88ab620d67fab20d5c927b0cc09e420b98aa050b1a61aa0b14af7c0af632e60ae0510c0ad6408a0aae30530a32aa8709df784709cbdadb0976443c097467bc0945678308b2bbdd08b0df5d08995cfc0881df2407441b0a070d225305faf66405d3b65405b846c0058cf860053cf46e0506fdb404fd6cfa04e8a1cf049a4b9e04768f77040b98dd040935cd03d6c33f0391f2da037d43070352086602d663280298d26a028ea09a028baa3302724b52025acd7a0212dac90212166c01ae8c7d015d575c0118e3c00117074000e8070700bb2abb
  | 7, 1 => 0x1f349d001f311f8e1f24e0e71eec17351ee2d6a81e12eea51e04758a1d2baa1a1c991a461c3b5ff01c03394c1bf838291bc217c91bbd338c1baa95681ba2f99b1b8b63f51b539ccb1aada1981a961f371a90146c1a3d44e21a3b68621a0c68291a0b754b1a0998cb19f2166a19da989219c12ac919b991e619460a9a185be9e71842def5183967f317d2243b17c85c0b177a4ac2172e68c41723bdf1163ae2a615efa4da15614c44155856341540d3d3152f7cad148d1f69146902c213f0523013b879c3139d63ce136b94371302451c12f63c4f127d6a10125484a512388b191225ba79121f2c38121746ba1207ae6011d91d6011c0da9311bcecf111263adc
  | 7, 2 => 0x3292ef4b324b7745319b695c318d665b313a101d312728c930f8a7a22f9b498b2f74af262e9b62b92e8d0d7b2e1b5ae12dea7e282d86ec882d741dd32ca63f0c2c1a9d712c1176452c01be8c2be8cdda2bdd88112a4396c02990563b295ecf85294ff83b293f624328f2460f28934d4a28656a9b2831a12427aacb1027a8a9e2279e57d5277b79cd26df849926c3c8102689e1a4262296d425c9217a25c5de46258ea27c256ed9d52547bba124fd0b3624c5d05b24b3dce624a700d1247a2c4b2415e3a823b97ef323a3a5fc2378aa8c229fee8021c2df5421bac3112134964021127d5220d22aec205e06041fe9e9ab1fc8264b1faddb081f9fb6df1f83644b
  | 7, 3 => 0x4bf0c3524ad0f1d34a19ba544a10a4c64a0d21364979ef04494998d7490d095d48e95b694861652a483af6614833a30a480f952847f29556476a0cd346d1f8924642d24444ea53fc44403e6a4434ee544428bc094409e00e42f569dd424961ec4246d02241afc0ba413cdffa40c105964027148c400c07b53ff8b3703fbcb6073f638c2d3f43d9de3eeffc463e688bcc3e3117003dab0d2f3da01e793d7fe9853b747f543b73e32e3b2584513af1465a3addec053a7e76de3a4ac768398489453945774c393ea9093936513738dafaf538c100e637c9b410378ee364377e612d377a169a366b6413364cef0f350d81133496633333e105d33390d915335e77ad
  | 7, 4 => 0x625e5664624e6a4e61ce157c618a4300615ffbb6615666f1614d9efb60f7cc2260b99f4b60102a775f77a22f5f0768b55ec155545e299fea5d6c75d45cf7b35c5cf6217b5ca63bcd5c6a0eb85c4d6f225b816f645b6453e75aa2524559ab4382596d7c5859432be7592ba986590a84cd581773245719895a5695a7fa569205fb564437e755e41bde55999ab0557be60f5568bdf7552e762f548f9fc05476779e532b28a95313a648530c3b9052e2041552cf68135207e9ee512f4f1f50e6186650db8b7050bda21250bc459b501c7e764fbafa6d4facea714f938b904f7c0db84e0cc91d4d2616974ca22e004c842c194c538d3d4c314ba74c2bdd1f4c2bd51d
  | 7, 5 => 0x7dd4f9be7cd6994a7b72f0ee7b72b8b67b1f400f7add35d07accb5d37a96077b7a379e6479b5103e78e182fd78dc2c8b78352194780444db77fd987477cbdb867719b15276f16ebb7500b31574a5a429735928f67332ddb6731c419b724b4e70721badda71ec7cf871a99643716fb67a71292cd26fe6eecc6fdcc79f6f19c0d76eb237db6e77c9386e33bd906db74c196d9afaff6d72001c6ca2d5e86c8806af6c792f656c525fcc6c1c76d76b3e67ec6af940bb6af319486ac8640269e113c869b973c069050b2a68e9e3e86776f33f676915e3674d8a8466dd34ca66da2e8f661d481d6604739965f8ba8b6597d59164cc2b31640910a863ce944162910418
  | 7, 6 => 0x92e3730492ca142392b2964b92af9d0791d2822590c01966906ea8d59043c76b90172fbf8f9309fa8e5c83048e077a668ded781b8d9907e28d5a51a38c573ed88c4a6b008bd273e78b964eb98ad714e58aa5454e8a96d6fb8a7f549a8a4c3c1d8a127a2389e015e688ff65f088dd3b3b88ce89378895236c87179e2786dd9741865dbac185a7dfb985a004468597af7d857e509c8566d2c485556c2185173d9c84b023a284aee629845fc9c38452850f84236d52834b5392832df40c83280e8e82229c8281936388818af42c818901a480b9f52e80b2dacc80af2ef880ae3c0e80a15ff980748b73801c4edc7fbb2f7a7f8ce9c87f8ac0177df6082e7ddf8675
  | 7, 7 => 0xb8cbfe8eb80a70d9b624cd10b3cf2e2eb30154d2b28f840bb1ff796ab05b40c8b04b2a1eaf02d82caee5f1e4adc2bb6facddf064ac1c3a9fabb140c2ab901db5aabecf82aa072845a91f869aa843669da83e05c1a7b0cd67a78cf280a78c9232a6d080eca59e4f08a5205cf9a4e3ba91a4c0cb93a3cf4460a319a18fa2de87c2a1aa110b9e79f8fc9d37cb389cb7df379b7d09e19b5deb559b2f5d339b0785c49adcbe7f9aac54bc9a68f4b69a49752499eea58099ee0e0999ca64cb9937265c98e83ddb98c72ce29775080c976012fc963572ba963077aa95a90592955c369f9550522d94f429c094f3285d94d9c97c94c24ba493c4133893abb7b9933f2c80
  | 7, 8 => 0xe241ccf9e1db0893e1003e93e0d16a82df84fecede9f379bde5e4c10de12385bdd3a9a58dca97768dc4ccb71dc13c11fda794c46d8f41f96d88127f8d8267b63d7e04530d6317b86d5dec4d9d5a19f98d58a0557d50f9f4bd46c3b8dd37a4ffed2ebcde3d2c6fc35cfe583b5cfa8956bcf22e604cef2094bceadeee6cdf0564fcd99b99fcd61e132ccabac8bcbd726c7cba3f8adcb7cb384cb2d2418caef851cca46ed66c99642eac66dcc1ec6031c25c5ab55d6c5016d66c3dc11f6c2f1b80dc2d48db7c21b8870c1ecec0cc0c85cc6bff1437fbfb03640bd5a5adebd4fecaebcec988bbc618abfbc487fcdbc4239d9bbc8daa3bbc53bc2b90daaf9b8f21284
  | 7, 9 => 0xff312b0dfda47033fc8ffa02fc3ceb22fb30e247fab835b8f9c50cdef7de0ae9f73aae9ef7194720f3f6f06ef1b49a4bf1aa51e2f19b3b6af183bd92eeddd22ceec4734beeacf573ee3384f7ed358844ecf78a18ecd8a1adea9337c7ea751b2dea01d98ee91a37e3e863ee5be844ca28e73053f7e62f46a4e5228707e3e2d3dce2f95faa
  | 8, 0 => 0xecf78a18e3117d6edc6ef227cfa8956bbe3e05adac60ad1eac2fd065a784b480895a01b9805768a97674ed76678a03373f0bdc963df7666538a21b011e7aa7141cfa7d21
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x1802060043440a0060102424c020384980407053008129260101000c0103001802080030040c0086881424c0203
  | 4, 0 => 0x902401000010d102a021a40400300412a2629010010c103a69004000043440aa262901544c9202849804090930080c0000001000c0104a898a4040030040c0000001c24c0203a89924040030040ea264901000c0103001802095131480800600818010d1020021a2040000000e1260101d24c0202001802070c30080ea264901424c0204829804060030040c0086881000c010482980407093008100060082534842000021a2055132080000600818010d1028298040950300812a060102525002020018020909300812a2649010010d102a49804040030040ea264901544c920284980406004344080060081800c0104
  | 5, 0 => 0x1922040000001800868810010c1040000000b054108040000003000c91020000000a000000040000002000000060000000c003244080084882000000010000000a0030040c000000180000001001802060000000e9a841008000000582a08402000000180084881544c8201001922040031440a8864900b24c82010000000d4d420804000000280000001a6212403404248040082881500c9201000000054c2148068a641008000000100000005502148040000003000c010300212209502148040000003000c9102002122080043440800000018000000300212204004004080000000800000050000000c0000000a0a8210080000005
  | 5, 1 => 0x86a184035132480a806490080000002a2990402000000180000001800c51020018020600000008000000200000006a690a4000040040a8884900b14c4201409004000000000c0000003000000040019220400414408006488100105102a219240200000008000000100000004002122060043040c000000300000003000000020000000800628815310920000000008000000100060081800c01040021a2040030040c0000001d40852010000000c000000080000000d350820100218206000000140086881544c520200212207453208040000003531092010019220400204400008488180109100a8992404000000040084881424c5200
  | 5, 2 => 0xa019240200424408006008180000006a890840200000014000000100000005001922040042441000000020010d102a010a40200000016a064900800000050018a2054042480400600818010d1020000000a0000000c0000003000000050000000d51324808000000280000004a4882400c93208040000002800c0104a810a4020040040a1284100d11092010018a2040043440a9a84100801051020000000c000000140000002800c0104a0212400000000199264100d31092010000000c0000001a1284100c25012000000000600414412804290080000006001922040000001400828810010910262988402000000169a84100b14c4201
  | 5, 3 => 0xa8192402c53108058a62100d0109201002122040042440c00868814350c20100212208004304128084900800061010000000c000000080084882510c9201429084020000001400000020010d1020000000c000000140000000b24c82010000000a0030040c00000010000000100000002003244080000000d0085201001922040000000a8884900d40c9201a02124020000001a1a8610080000002000000080000000800600810010d1020020a204003244080000002800000050000000a0043440800648815350820100212200000000169842900d24c5200a890840200000014000000300000006a890840200324408000000254484201
  | 5, 4 => 0x212200004144080000001000c01030000000d512108069a421008010c103a890840200434408006488100000006000000080000000c0060081800000010000000c0043040c00000030000000300212200c9314800008288200000006001802060000001a1a86100c350c201002122040000000c0000001800000040000000d50214804008688100000005a29904020000000c000000180000001829024014d42080400600820010910482a08402852108069842900d308520100000004000000169a8410080000005000000035030080e1260101d008520100212207513148080082881000000060000000600424412988490080000005
  | 5, 5 => 0xb0d4308040000000800000060021220085210804000000300105102a02124020000001400000035348420140900401402148040000000c350c2010000000c0000001aa2649010010510242908402000000140000002540812000020a20400000008000000180000002000000040042440aa0649002148420182992401493148000084881001051030000000951210804000000280000005001922040041440e8a84100d308520186992400000000040086881000c01040000000a00204400000000080109104000000020000001592641008010d1020021a204003244098a62100800000060000000c000000080084880544c9202
  | 5, 6 => 0x400000014008608180109103002182060043440a1a8610080000004000000040000001400848810010d10286a18402000000180000001d44842010021a2040030041000000018000000300000002000000110a4210080105103a010a4020042440d8a6210080000006001022000043040c000000021484201
  | 6, 0 => 0x1082020000000aa26090031402200000000040000000c00000020000000500000008002104040000002544412000000000c000000040000001848c520000000002004244082c8290000000002000000050d3248000000002d0105200000000060000000000050808000000384a10400c1300800000000254480200a099040000210406808690000105100002122040e02880000000030000000400000000000000069a01100414c02000000000400000008000000200000005609804000000001582601004250820086a184000000000e9a84100000c51010021a204004304129a42100800000050021a20400000014006408080000001
  | 6, 1 => 0x1400000020000000482900400000184068a8410000000001000000080000000c00090808008510180a0040000000018000000180000003a610a4035020480000000020480e20000000002000000080062080c1501200000000040000000800000008000000200000002000000140000001d14c8200000000094d20080000000010000000500000002004244100000001801091030000000800000008000000180000000000000030504880000090808010c10140900400004144061284100000000040000000a0000000a0262900000c91020000000a000000180000001858c52000000000400000004000000180081100
  | 6, 2 => 0xd4c2048000082080800000030000000c0042440a0280100059012000021a204000000100000002c34c92000000000548434800000000180000001000000080000000c0000002d35082000000000000000008000000200000003a690040150324802a040900500122000000000c0000000c006208080000001000000054d200800008688100104101000242030c4048000000001001041010000000a1631480000000010000e101a89004000000000c2c401002048020000000000003104040000001000000020000000200420404000000280000002000000040042440c24051000000000300188203410288000084882324c8201
  | 6, 3 => 0x4000000198a0510053480200000000060043041000000020000000200000007403248040000001000c910100000005094208000000002000c5101a898a4000e01880000000028000000300000007094208029884900818022000b0824000000001000000008000e1010000000600000008000000100000002a688240000000012a264100000000060018a2040042440c0007080d40c920000000008000000140000002d1508200000000080000000a9a051000000000000000008c5300800000000100109104a290040000000018000000080000001000000060042440c00000008010c101000000020000000c000000300000002
  | 6, 4 => 0x80000001000828820000000300000007050088000000001d44c82000000000c00434408000000100000005a40044000000000c0000002000c5101a6900400000000180000001000000030000000c00000008008288000109103000000040000000a9a40100000000000000000a00000010000000080000003000242020000000800000018000000000000006004304040000000800000010000000d0d4148029082900000000030000000c000384040000003000c5102a498a40000000018000000200000001002082034041480000000010000e101000000020000000e906090000084101a810a402004104040005080d150c200
  | 6, 5 => 0x600000008000000300000006a01924000000000c00000030000000300000008c9304800000000300109102000000080041440e0a01100405002000700c401084148000064881000000010019220400000010246290000000004a690040145400802a201100000000030001c2020000000a888490080000004000000040000000d8a62100800000000020a205094048000009080800000030000000d512008000000002314022000020a2000000001014011005210d2000021a202004204040000001a04802000000000a000000040000001d150c200002082020000000c0000001d4480200a020a4000000000e808690000000006
  | 6, 6 => 0xb4d420800006488020480200001922020000001400820808000000500000004000000099262900000000040021820200324408000000250109200001802060000001aa2421008000610100000006000000100000001c04c5200a6a104020001840400000035308120000000004004144080000001204802008698040016314800000000240500200000000034d4208000000001800000020901c4000021040400000030000000100014202003144040000001038022000019020200000008000000280000004002182080000000c0086080801091048618a400000000100000001800000060021a204000000140060082000c9102
  | 6, 7 => 0x21a2020042040400620808000000300102200000000080084080800c5100002122074831480000000034150420100192204000000100000001800000010021220800000008000000000000002a418a4000000001a0a07100000000040000000200000012984090000000003000000060021040400000018000000382992400000000080084881800000030002420200000014000000280000001070144014043480298409000000000384a1040000000008000000100000004a6a1040000048404000000253500200a0814400000000100000002214842010000000b503148000000003000c41010001c2030d414800000000000000002
  | 6, 8 => 0x400210406a2629005140a200a0814400000000080009080800000060000000a00000014008488000000002001902030d4308000082080828022000000000a0000000c0000001000000060000000d4d4208040000001800000020901c400004244129884900001091020000000a0041440800000028000000664990402004244068064900d44c12000000000948414800000308080000002000000020000001800628808000e1010010a2034d008802106290000000002a8882401494148001c011000000000062902400000000100000001800000020000000a0000000e028010000000002a41824000000000aa24210080000005
  | 6, 9 => 0xc000000121a86100000000050b18a4000000000000000030010910300000008000184040000001d14022000b1004010532080000000000010c101a6102400004244100000000800000030000000a0000001400000010000e1018280440000000018000000100000006829004000000000c0082880d0085200628144014c424800000000280000006000000020000000c0064080800000060000000c000000028282900500852016418a40000000016a242100800000010000000c000000061a8610000000003828144014c4248000000001000c910100000006000000080000001000c5101a020a400000000168082900000c4101
  | 6, 10 => 0xb40038800000000000000006000142034840480000848824350920082a0240000000014000000200000002000000080000000ea264100000000040019220400000008000000180000002a41824000000001800840808000000300000000002104040084080800000040000000b452008000086881000000040000000c000000080000000d44c52000000000a004144100086082514c0200000142020000001682841000000000600000004161048002c80900000000020000000600000018008488100000002000000060000000400000028000000600000009452008021a86100000c8101a68144000000000c000000300109104
  | 6, 11 => 0x649824000000001690869000000000200000008c932080000000008000000200000002000284040000002d34842010000000d4041480000000008000000482a0040000000012808690000105101000000060000001aa2609000000000300210202000484040000001d010920100000002004244100000001000000020000c202004104060062900000000060000000a004344099264100000000030000000a0000000800000010000000400212208003204061860900514122000000000800000000008288000000006a02124020000001a9a40100531092000018a204000000080000003000000040021820748314800000000180000003
  | 6, 12 => 0x6000184058a40900000000040000000505200800008488154480200000242020000000800000030590d2000020a2040041440800000018000000400000005013148010a42100800000000010a203502048020a05100058c5200001082034d4008010240100001081010000000c00434408000000200000003001882020041440000000010000000400108202000000040005080d448020000000004000384040000001000000050000000016314802108290000105100000000020000000c000000183802200000000040000000ea240100000000020000000800000014000000080000006002122040000000e0a05100324c5200
  | 6, 13 => 0x600000014246290000000003000000080000001698849005448020000000009413208000000000800000030000000a00430404000000103802200000000060042440800000010000000100188202c5310804000000180000004629824000000000800000018010d1010000000a81200800000000180000003a898a401093148000062880000c9100001882020000000c004208080000001000000000000001800000010000000100000007413148020a60900000000040500c40000000010000000100000000a810240000420404006488142505200a4024400000000080000000800061010000000600000008000000300000006
  | 6, 14 => 0x10a202000484040000002800000040918a401053248018260100424c520000000002000000140084881505052000000c203450088000086880d440a2000500c40000000004000000151412200002122080000001a8a07100000000010010a2034c4248021a6490000000001a018a4000000000aa240100000000060000000140214800000000300000001a401c4000000000c006288100000003000000070c414800000708080000006000000080000000400000020000000300000001450288000000002000c9101a69004014941480000030808000000584a1040140214804004208080109102000000060030040c000000280000001
  | 6, 15 => 0x6004204040000001801091020000000a000000100000002001051000000000d48104802a2601004350c2010000000b014008000000001d3508200a8900400000184060280100000000030000000c000000169262900000000000018a203052048000000001d04c52000000c202000000140062880800c81010021a20400000000000708080000006a8900400c93208000000000800000010000000a812008028042900800000020900c4000042440e806290040500200a020a4014c424804008608180000002000000040000001a1a60100000000040000000b0d4308040000003058412006281c400c5304801024010000012101
  | 6, 16 => 0xa8120080000000010000000300000008000084000000003500c9200002122040000000a9082900000000060000000c000000040000001d4480200a899040350204800000000300000002000000054d210804008408080000005a898a40151008800008688080109103a818a4010d3148000082880d15082010000000c004144000000000800c910200000005512008000000002d350820000000009050388000000000d35082000020a200000000100000002800000050020a208000000080086081d350520084a0a4000000000c0000002d348020000000004000000140000002000000060000000000000008000000300000005
  | 6, 17 => 0xa281c400000000040000001000000020000000a00000015024010000006101a010a400002104040000002800000050000000540414800000308080000004000000020000000c0000001800c810100000004000000140005080d44842010000000d4c2148069086900000000020000000200000008008688080000002000142020000000400000010000000600000006000000180000002800061010021220800000006808490000000004628044010d4008000000002800000040018a2001620080290829000000000664990402000184040000001d448020084a024000000000c2c629000590d2000021220600018404000000300000004
  | 6, 18 => 0x600000004140110000000003000000000000001400000020000000182a08402000000140084882000c91010b18a4000000000a8a8410000000003a4082400000000060a0110000000001001882020000000c00828808008410100000004c520080000050808000000500014202c50288029a84100520412000b20a4000000000800000018000000200212204000000180086080800000030000000800038404000000200000003000000060600880000000010000000486a184010d430800000000200109104000000040000000400000008008410180a0040000000014008488100000006000000040021440400000014350c200
  | 6, 19 => 0x212209402148069a82900000000020000000600000014000308080000005000000080000000a9a8410080000002a40044000000000800000008010d101000000068120080000860808010c101000000048521080400828800000a10100014202000000128a8610000105100002122054021480000000018000000000000004004144029a20900001091040000000d4500880000828814140e20000180207483048000003080c15042018282440000000014008288000085101a0990400000000100000003544c8200a8814401452008021a86100000000010000000b4d42080690629000000000442908403414308028a0510000000004
  | 6, 20 => 0x2900110000006101000000040000001682861000000000200000004162008018a011004350c201000000080000001414031000000000340900401014008000000002800021000000000a000000081c0510000000000409004010d4308000000003000000020000000400000010000000100000005000000060000000a0a409000010d101002122030d4308021a86100d2002200828144000e01880000000018008510186a0a4014530080000000018000610100000001054008000c011000000000200000006164048000042080b04c02000000c20200000000004088000000000001922020000000e028010000000001
  | 7, 0 => 0x80000000c00400800000000100000008000184040009080000000010000000400000010000000100000002000000060020440000000020008110000202200000000100007080000021000018a20000000008006488000000003000042000003840000000018000e100001922000000000c0000001000000020000000000210404000000080002100000000060020040000000018000000200014202000000100007080000021000018a20000000004006488000041100000142000000001000070800000000400000002003144000000000800c51000000000a00410404000000300000004002182000000000c00860800000a100
  | 7, 1 => 0x40000000c00050800000a100000142000000000800000008000000300000002000000000000001000000010018020000304400000000100105101001902000003840000600800008510000192200003044000000001800c1100001902000000000c00000010000000200000002000000040084880000000020000c200004144000000001800000050000000c00018400000000100000000000000040030440000600800008510000190200000000080062880000000040010220000000014000000180000004002182000000000800000018008110000000004000000080003080800000020000c20000038400008088000109100
  | 7, 2 => 0x8000000040000001000000050020a20200430400000000100000004000142020004840000000008010010000200200000484000000002000c510000182200003044000000001800c8100000000080042440000090808000000400000006004004000000001000000040008220000048400004008000000002001002000040040000000020000000300100200000000100000001000121010001420000000014006288000000005000000060000000800828800000a1000010220000000000000000080000004000000060000000400000000008010000000002000000080000003000121000000000400048404000000200000006
  | 7, 3 => 0x4200000000040064080000c51000001c2020000001400648808000000500102200000184040000001800000030000000600000018000000080000003000000020000000c0060080000000040010a2000042040000840800000610100102200004304040003080800061000001c20000000008008008000002100001922000000000c008688080000002000000040000000c008408000000004001002000000000c000000180000002000000040000000800828800000e10000000000000000000082880000000020019220000430400000708080000001000000080000001800000030010d1010000000400414400000708000002100
  | 7, 4 => 0x8001044000001080000c5100000000040000000400000010000a1010000420000000004000508000084101000000040040040000000008000a10100000002000000100000001800000030000000800008400006408080012100000042000000000c0000000800000020001c200000000100000001800000010000000600000010000908000000003000242000000840000000010004110000188202000000040000002000000000010a202000000040000002000000030001c2000004840000640800008010000000004003144000000000800c510000014200000000100000002000000020010a20000000000000308080000001
  | 7, 5 => 0x2004344000084080800c510000014200000000080064880800000020020a2000000840000000020000000200004200000084000000001000000010000000800028400000000100000001000042000000001000000010000000200000002002004000000001800841010000000600048404000508000108100002082020000000800000008010110000000008000000100080880000000040021a2000000000c0009080800000060021a2000000000c0086880000000020000000c00018404004208080012100000000020040440000000020000a1010021a200000484040042880000000010020020000000008000000080006100
  | 7, 6 => 0x142000000000800000010010c1000000000400414400000000000000001001002000000000400000010000a10000000004000000000086080000c510100024200000000000000001000c110000000006003004000042880000021000000420000000010004288000000001000000040000000c0003080000000030018a200000484000000001000061000000000200018400008408080000006000000060000000800208800008510100000002001044000000002000000010000000400000004008408080000002000000060000000c0000000000000020020a200000284000001080000000010020a2000000000c002088000000004
  | 7, 7 => 0xc2020000000400000010000000100000002004344000000001000021000000000a00414404000108000000003000822000000840000828800010d1010021020000028400008288000002100001022000000000c000000200000002001002000000000c00828808000000200014200002044000003080800021000021a20000204400000000280000004000042000000000800000008010d1000010a200004344040000001800c910000000004003044000020880000061010000000600404400000308000000002000000080004840400000010000000300024200003244000040080000000020000000400430400000000180000004
  | 7, 8 => 0x2000484000001080000000050018a20000000008000000180000004000000020032440400000010000000100000002000000080000000800c5100000000060000000c000000100000001001082020043040400808800000a10100000004000000080000002000000000000420000008400002088000000003000000080020440000000020000a10000100200000000040086080801051000000420000000004000000180041100000000020020040000648800000a100000142020000000800000008000000300000002002144000000001000000030000000c00000008000308000000004000000020000000c000000080000002
  | 7, 9 => 0x21000021a200004344000086080000c4101000000040000001400000028010d100000000020043440000208800000000200000002001044000005080000000020000000400000004000000180000001000000020000001400000008000a100000000020000000c0009080000121000010a20200000000000000100000003
  | 8, 0 => 0x10000000000000000000000000000000000000000000000000000000000000000000002000000040000000000000000000000000000000000000080000000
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
  | 3 => 35
  | 4 => 156
  | 5 => 249
  | 6 => 393
  | 7 => 231
  | 8 => 19
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 12
  | 4 => 63
  | 5 => 416
  | 6 => 1342
  | 7 => 609
  | 8 => 17
  | _ => 0
def facts : List SliceFact := [(Restriction5.dom, Restriction5.roots, Restriction5.goal, 8), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 7), (Restriction8.dom, Restriction8.roots, Restriction8.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 6), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 342, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xffffffff00000000, 32)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction8.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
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
private theorem tagChecked_336 : ∀ i, 336 ≤ i → i < 342 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 336 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 342 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)) (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 tagChecked_156)))) (range_split (range_split (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192)) (range_split (range_split tagChecked_204 tagChecked_216) (range_split tagChecked_228 tagChecked_240))) (range_split (range_split (range_split tagChecked_252 tagChecked_264) (range_split tagChecked_276 tagChecked_288)) (range_split (range_split tagChecked_300 tagChecked_312) (range_split tagChecked_324 tagChecked_336)))))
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
private theorem z3_12 : ∀ i, 12 ≤ i → i < 24 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 12 12 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_24 : ∀ i, 24 ≤ i → i < 35 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 11 24 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 35 → dat.check 3 i = true := (range_split z3_0 (range_split z3_12 z3_24))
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
private theorem z4 : ∀ i, 0 ≤ i → i < 156 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_12 z4_24)) (range_split z4_36 (range_split z4_48 z4_60))) (range_split (range_split z4_72 (range_split z4_84 z4_96)) (range_split (range_split z4_108 z4_120) (range_split z4_132 z4_144))))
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 249 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 9 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 249 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 z5_72) (range_split z5_84 (range_split z5_96 z5_108)))) (range_split (range_split (range_split z5_120 z5_132) (range_split z5_144 (range_split z5_156 z5_168))) (range_split (range_split z5_180 (range_split z5_192 z5_204)) (range_split z5_216 (range_split z5_228 z5_240)))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 393 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 9 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 393 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 z6_180)))) (range_split (range_split (range_split (range_split z6_192 z6_204) (range_split z6_216 z6_228)) (range_split (range_split z6_240 z6_252) (range_split z6_264 z6_276))) (range_split (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324)) (range_split (range_split z6_336 z6_348) (range_split z6_360 (range_split z6_372 z6_384))))))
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
private theorem z7_228 : ∀ i, 228 ≤ i → i < 231 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 3 228 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 231 → dat.check 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 z7_72) (range_split z7_84 (range_split z7_96 z7_108)))) (range_split (range_split (range_split z7_120 z7_132) (range_split z7_144 (range_split z7_156 z7_168))) (range_split (range_split z7_180 z7_192) (range_split z7_204 (range_split z7_216 z7_228)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_12 : ∀ i, 12 ≤ i → i < 19 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 7 12 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 19 → dat.check 8 i = true := (range_split z8_0 z8_12)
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
end Restriction14
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e8c8eac0e8c0eac0e8c0e8c0e8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174703306882242637262502835978240, 41, 57)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312082531822690535028878244751238817984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114802

theorem PEqualNP.Outside.L_meta_114802 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082531822690535028878244751238817984 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082531822690535028878244751238817984 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082531822690535028878244751238817984 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082531822690535028878244751238817984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114802.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
