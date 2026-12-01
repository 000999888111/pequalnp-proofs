import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115237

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
def dom : Nat := 0xffff0000
def goal : Nat := 0xeaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 21), (17, 25), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30),
  (16, 19), (16, 21), (16, 23), (16, 25), (16, 27), (16, 29), (16, 30), (17, 31), (18, 31), (20, 31), (22, 31), (24, 31),
  (26, 31), (28, 31), (16, 31)]
def dictW : Nat → Nat
  | 0 => 0xaaaa0000aa000000a0a000008888000055550000333300000f0f000000ff0000
  | 1 => 0xee000000ecec0000e0e00000cccc0000cc880000cc000000c8c80000c0c00000
  | 2 => 0xfaf00000fa000000f8f80000f0f00000f0a00000f0000000eeee0000eecc0000
  | 3 => 0xfff00000ffcc0000ffaa0000ffa00000ff880000ff000000fcfc0000fafa0000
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
  | 3, 0 => 0xe51874f51474d52074fc9874b51874d51274d51c74d65074d55874ed1864d61854d52244d51874d4d874d5d874d51674dd1874a3d874d35874
  | 4, 0 => 0x1fd5187506a8c1a775461d41a61c29aa30e35d668c3afb5461d75461c4baa31075d518702ea8c38541461c080d51874d51872aea8c51d75461c8baa30e65d522c3aea9261d758a30ea0d50e24
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfac2ee88e6640e47d643a6cfd3fa974ec930919ec81a2ef5b634c18a99cb01d47d36632a77a788336e0041ec68609e7b655b8e7733c4be18280954741dcec7a31ad499cd178d5a85114f6c84
  | 4, 0 => 0xea73e768cab225e5c5ba0bbebf6e0d42bf212987af962590ae938ec0a6041c4d9d68f94d8932f07e6b68a146661ef43b655b8e77630ad634621e04cf3d5cbb652ecc0ad126ac6fbd1df0cea410ba91d5042621bf
  | 5, 0 => 0x655b8e77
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
  ⟨dom, goal, roots, pairs, 32, 5, 32, widthAt, 1, 32, 0,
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
def dom : Nat := 0xffff000000000000ffff0000
def goal : Nat := 0xeaaa000000000000eaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(79226953588444722964369244160, 17, 81)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xffff0000ffff0000
def goal : Nat := 0xeaaa0000eaa80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 7 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction2
namespace Restriction3
def dom : Nat := 0xffffffff
def goal : Nat := 0xeaa8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4294901760, 5, 21)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0x22002200220022
def goal : Nat := 0x22002000200000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 21), (5, 37), (17, 21), (17, 49), (33, 37), (33, 49), (1, 21), (1, 37), (1, 49), (5, 53), (17, 53), (33, 53),
  (1, 53)]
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
end Restriction4
namespace Restriction5
def dom : Nat := 0x220022002200220022002200220022
def goal : Nat := 0x220020002200000022002000200000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(176540786988813729413710953752559616, 17, 81)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def goal : Nat := 0xaa00a800aa008800aa00a800a80088
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(706163147955254917693124995967352968, 1, 3)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaaaa8a8aaa88888
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0x330033003300330033003300330033
def goal : Nat := 0x220020002200000022002000200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(176540786988813729423281248991838242, 20, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0x3333333333333333
def goal : Nat := 0x2222202022200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0xaa00aa00aa00aa
def goal : Nat := 0xaa00a800a80088
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(38281180957114504, 1, 3)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xff00ff00ff00ff
def goal : Nat := 0xaa00a800a80088
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(47851476196393130, 2, 3)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0xff0000000000
def goal : Nat := 0xe80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (41, 43), (41, 45), (42, 43), (42, 46), (44, 45), (44, 46), (40, 43), (40, 45), (40, 46), (41, 47), (42, 47), (44, 47),
  (40, 47)]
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
end Restriction12
namespace Restriction13
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xe8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(280375465082880, 13, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e800ea00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374686483949813760, 9, 25)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffff0000ffff
def goal : Nat := 0xe8a80000c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(280375465148160, 6, 14)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xff00ff0000000000
def goal : Nat := 0xea00e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(18374686479671623680, 41, 57)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeaaae8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(18374966855136706560, 38, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xf0f00000f0f0
def goal : Nat := 0xe0a00000c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (5, 7), (5, 37), (6, 7), (6, 14), (12, 14), (13, 15), (13, 45), (36, 37), (38, 39), (38, 46), (44, 45), (44, 46),
  (4, 7), (4, 14), (4, 15), (4, 37), (4, 39), (4, 45), (4, 46), (5, 47), (6, 47), (12, 47), (13, 47), (36, 47),
  (38, 47), (44, 47), (4, 47)]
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
end Restriction18
namespace Restriction19
def dom : Nat := 0xf0f0f0f0f0f0f0f0
def goal : Nat := 0xe0a0e0a0e0a0c080
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(17361376567555522560, 5, 21)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction18.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeaaae8a8eaa8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (1, 3), (2, 3), (5, 7), (5, 21), (5, 37), (6, 7), (6, 14), (9, 11), (9, 25), (10, 11), (10, 14), (12, 14),
  (13, 15), (13, 29), (13, 45), (17, 19), (17, 21), (17, 25), (17, 49), (18, 19), (20, 21), (22, 23), (22, 30), (24, 25),
  (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (33, 49), (34, 35), (36, 37), (38, 39), (38, 46), (41, 43),
  (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (48, 49), (50, 51), (52, 53), (54, 55), (54, 62), (56, 57),
  (58, 59), (58, 62), (60, 61), (60, 62), (0, 3), (0, 7), (0, 11), (0, 14), (0, 15), (0, 19), (0, 21), (0, 23),
  (0, 25), (0, 27), (0, 29), (0, 30), (0, 35), (0, 37), (0, 39), (0, 43), (0, 45), (0, 46), (0, 49), (0, 51),
  (0, 53), (0, 55), (0, 57), (0, 59), (0, 61), (0, 62), (1, 63), (2, 63), (5, 63), (6, 63), (9, 63), (10, 63),
  (12, 63), (13, 63), (17, 63), (18, 63), (20, 63), (22, 63), (24, 63), (26, 63), (28, 63), (33, 63), (34, 63), (36, 63),
  (38, 63), (41, 63), (42, 63), (44, 63), (48, 63), (50, 63), (52, 63), (54, 63), (56, 63), (58, 63), (60, 63), (0, 63)]
def dictW : Nat → Nat
  | 0 => 0x303333303033333030303030303030300ff00ff00ff00ff00333333003333330000ffff0000ffff00000000ffffffff00000000aaaaaaaa0000000033333333
  | 1 => 0xf0a0f0a0f0a0f0a0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a070707070707070705050f0f05050f0f0333033303330333
  | 2 => 0xf5f0f5f0f5f0f5f0f3f0f3f0f3f0f3f0f0f0f0f5f5f5f5f0f0f0f0f3f3f3f3f0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f00000f0f0000
  | 3 => 0x2222222200000000222200002222000020202020202020201f1f1f1f1f1f1f1f1313131313131313113311331133113311113333111133331111111133333333
  | 4 => 0x33333333000000003333000033330000333033303330333033223322332233223300330033003300323232323232323230303030303030302222222222222222
  | 5 => 0x55005500770077003333333333333333333333333300330033333333330000003333333330303030333333333030000033333333222222223333333311111111
  | 6 => 0x5577557755775577555f555f555f555f5555ffff5555ffff55557777555577775555555577777777555555555f5f5f5f5555555555ff55ff5555555555555555
  | 7 => 0x8888aaaa8888aaaa8888888888888888808080808080808077775555777755555f5f5f5f5f5f5f5f5f005f005f005f005a5a5a5a5a5a5a5a5757575757575757
  | 8 => 0xa0a0a0a0a000a000a0a0a0a080808080a0a08080a0a08080a0a00000a0a00000a080a080a080a080a000a000a000a0008f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a
  | 9 => 0xaa00aa0088008800aa008800aa008800a8a8a8a8a8a8a8a8a8a8a0a0a8a8a0a0a8a88888a8a88888a8a0a8a0a8a0a8a0a888a888a888a888a0a0a0a0a0a0a0a0
  | 10 => 0xaaaa888888888888aaaa0000aaaa0000aaaa000088880000aaa0aaa0aaa0aaa0aaa0a0a0aaa0a0a0aa88aa88aa88aa88aa888888aa888888aa00aa00aa00aa00
  | 11 => 0xaaaaaaaa88880000aaaaaaaa88008800aaaaaaaa80808080aaaaaaaa00000000aaaaa8a8aaaaa8a8aaaaa8a888888888aaaaa0a0aaaa8080aaaa8888aaaa8888
  | 12 => 0xaaaaaaaaaaaa8888aaaaaaaaaa888888aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaaa0a08080aaaaaaaaa0a00000aaaaaaaa88888888
  | 13 => 0xc3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c080c080c080c080afafafafafafafafafaf0f0fafaf0f0fafaf0000afaf0000af0faf0faf0faf0faaaaaaaaaaaaaaaa
  | 14 => 0xcececececececececcccffffccccffffcccccccceeeeeeeecccccccccccccccccccc0000cccc0000cc88cc88cc88cc88cc00cc00cc00cc00c8c8c8c8c8c8c8c8
  | 15 => 0xdddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5d0d0d0d0d0d0d0d0cfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcf0fcf0fcf0fcf0fcf00cf00cf00cf00
  | 16 => 0xe0e0e0e0e0e0c0c0e0e0e0e0c0c0c0c0e0e0c0c0e0e0c0c0e0e00000e0e00000e0c0e0c0e0c0e0c0e000e000e000e000dfdfdfdfdfdfdfdfdddddddddddddddd
  | 17 => 0xeca0eca0eca0eca0eaeaeaeac0c0c0c0eaeae8e8c8c8c8c8eaeac0c0eaeac0c0eac0eac0eac0eac0eaa8e8a8eaa8e8a8ea00c000ea00c000e0e0e0e0e0e0e0e0
  | 18 => 0xee88cc88ee88cc88ee00ee00ee00ee00ee00ee00ee00cc00ee00ee00cc00cc00ee00cc00ee00cc00ececececececececececccccececccccececa0a0ececa0a0
  | 19 => 0xeecccccceecccccceeccaa00eeccaa00eeaaeeaaee88cc88eeaaeeaaee00cc00eeaaeeaacc00cc00eeaacc88eeaacc88eeaacc88ee88cc88eeaacc00eeaacc00
  | 20 => 0xeeeecccccccccccceeeecccc00000000eeeeaaaacccc0000eeee0000eeee0000eeee0000cccc0000eeeceeeceeeceeeceee0eee0eee0eee0eecceecceecceecc
  | 21 => 0xeeeeeeeeee000000eeeeeeeeececececeeeeeeeeececcccceeeeeeeee0e0e0e0eeeeeeeee0e00000eeeeeeeecccccccceeeeececeeeecccceeeecccceeeecccc
  | 22 => 0xf0a0f000f0a0f000f0a00000f0a00000f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeeeeecccceeeeeeeeeecceecceeeeeeeeeecccccceeeeeeeeee00ee00
  | 23 => 0xf0f0f0f0c0c0c0c0f0f0f0f0a0a0a0a0f0f0f0f0a0a00000f0f0f0f000000000f0f00000f0f00000f0c0f0c0f0c0f0c0f0c0c0c0f0c0c0c0f0a0f0a0f0a0f0a0
  | 24 => 0xf888f888f888f888f800f800f800f800f5f5f5f5f5f5f5f5f5f55555f5f55555f555f555f555f555f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0e0e0c0c0
  | 25 => 0xfaaaf000faaaf000fa00fa00fa00fa00fa00f800fa00f800fa00f000fa00f000fa00c800fa00c800f8f8f8f8f8f8f8f8f8f88888f8f88888f8f80000f8f80000
  | 26 => 0xfafac8c8fafac8c8fafaaaaaf8f88888fafaaaaaf0f00000fafa0000fafa0000faf0faf0faf0faf0faf0f8f0faf0f8f0faf0aa00faf0aa00fac8fac8fac8fac8
  | 27 => 0xfafafafac800c800fafaf8f8fafaf8f8fafaf8f8f8f8f8f8fafaf0f0fafaf0f0fafaf0f0f8f8f0f0fafaf0f0eaeac0c0fafaf0f0c8c8c0c0fafaf0f000000000
  | 28 => 0xfca8fca8fca8fca8fc00fc00fc00fc00fafafafafafafafafafafafafa00fa00fafafafafa000000fafafafaf8f8f8f8fafafafac8c8c8c8fafafafac8c80000
  | 29 => 0xfcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0cc00fcf0cc00fcecfcecfcecfcecfcccfcccfcccfcccfcccf000fcccf000
  | 30 => 0xfefacc00fefacc00fe00fc00fe00fc00fe00cc00fe00cc00fcfcfcfcfcfcfcfcfcfcfcfcfcccfcccfcfcfcfcfc00fc00fcfcfcfcececececfcfcfcfca8a8a8a8
  | 31 => 0xff00f000ff00f000ff00cc00ff00cc00ff00cc00ee00cc00ff000000ff000000fefefefefcfcfcfcfefefcfcfefefcfcfefeeeeefcfcccccfefeccccfefecccc
  | 32 => 0xff11ff33ff11ff33ff0fff0fff0fff0fff0f0f0fff0f0f0fff0cff0cff0cff0cff00ff00ff00ff00ff00ff00ee00cc00ff00ff00cc00cc00ff00ff0000000000
  | 33 => 0xffa0f0a0ffa0f0a0ffa0a0a0ffa0a0a0ff88ff88ff88ff88ff888888ff888888ff80ff80ff80ff80ff55ff55ff55ff55ff555555ff555555ff30ff30ff30ff30
  | 34 => 0xffaaaaaaff888888ffaaaaaaff000000ffaa0000ffaa0000ffa8ffa8ffa8ffa8ffa0ffa0ffa0ffa0ffa0ffa0ff80ff80ffa0ff80ffa0ff80ffa0ff00ffa0ff00
  | 35 => 0xffaaffaacc88cc88ffaaffaacc880000ffaaffaac080c080ffaaff88ffaaff88ffaaff88ff88ff88ffaaff00ffaaff00ffaaff00ff88ff00ffaacc88ffaacc88
  | 36 => 0xffaaffaaffa0ffa0ffaaffaaffa0ff00ffaaffaaff88ff88ffaaffaaff88ff00ffaaffaaff80ff80ffaaffaaff00ff00ffaaffaaf0a0f0a0ffaaffaaf0a00000
  | 37 => 0xffeac0c0ffeac0c0ffe0ffe0ffe0ffe0ffccffccffccffccffccffccf0c0f0c0ffccffccaa88aa88ffccccccffccccccffc0c0c0ffc0c0c0ffaaffaaffaaffaa
  | 38 => 0xfff0fff0fcf0fcf0fff0fff0ccc0ccc0fff0fff0aaa0aaa0fff0f0f0fff0f0f0ffeeffeeffccffccffeeffccffeeffccffeeeeeeffccccccffeeccccffeecccc
  | 39 => 0xffffc0c0eaeac0c0ffffaaaaffff8888ffffa0a0ffff8080ffff5555ffff5555ffff0000ffff0000ffff0000cccc0000ffff0000aaaa0000fff0fff0fff0fff0
  | 40 => 0xfffff0f0fffff0f0fffff0f0ffffc0c0fffff0f0fcfcf0f0ffffddddffffddddffffccccffffccccffffcccceeeeccccffffccccaaaa8888ffffcc00eeaacc00
  | 41 => 0xffffffff88888888ffffffff80808080ffffffff55555555ffffffff0f0f0f0fffffffff0f000f00ffffffff0c0c0c0cffffffff00000000ffffff00ffffff00
  | 42 => 0xffffffffc080c080ffffffffaaaaaaaaffffffffaaaa8888ffffffffaaaa0000ffffffffaa008800ffffffffa0a0a0a0ffffffffa0a08080ffffffffa0a00000
  | 43 => 0xffffffffe0e0e0e0ffffffffe0e0c0c0ffffffffe0e00000ffffffffddddddddffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0
  | 44 => 0xfffffffff8f80000fffffffff0f0f0f0fffffffff0f00000fffffffff0a0f0a0fffffffff0a00000ffffffffeeeeccccffffffffeeccccccffffffffee00cc00
  | 45 => 0xffffffffffccccccffffffffff00ff00ffffffffff000000fffffffffcfcccccfffffffffcfc0000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x80fe03ffffffff003fff0007fff8001ffffffffff000000fffffff00000654000000000000007f19d80015757ffffff000000c97f99d
  | 1 => 0x91aa4757ffffff087397087f99d91224447ffffff08438708781818f1e3c3fffffff07c07f07f807f85aa1757ffffff017397017f99d
  | 2 => 0x2204440000000003870078181b366cccfffffff38cf8f38f8783b366c8cfffffff38cf8f3880783952a5457ffffff094397097819d
  | 3 => 0x3062c4c4000000380f8738787813060c0c0000000380f80380078022668ccc000000308f8f30f878322448888000000308c083080602
  | 4 => 0xb366fcffffffff38cf8f3ff87ffb366cccfffffff38cf8f38f87833366888800000038cf8f30806023300cc0000000038c00038f8000
  | 5 => 0xbf7efcefffffff3fcfff3ff87e3b76edcdfffffff39cf9f39f879fb367fdefffffff38cf8ffff8fe3b367dfdfffffff38cf8ff9fff9f
  | 6 => 0xd5ab5547ffffffc97397c978981d58b5517ffffffc97017c97881dd5ab5357ffffffc97397c90799dd5895757ffffffc97010c97f99d
  | 7 => 0x220000000000000387000000000000400000000000000007800000000210000000000000000701cf7efddcffffffff9ff9ff9f8f83
  | 8 => 0x50a14340000000c83380c80798044ab1754000000c13397c17f99d44891310000000c13010c10781c00220654000000000387007f19d
  | 9 => 0x55aa0000000000c97397000000055015400000000c94000c97800054a95350000000c93390c90799c50a34754000000c83387c87f99d
  | 10 => 0x55ab1310000000c97397c10781c55ab1000000000c97397c10000055aa0654000000c97397007f19dd5ab5103ffffffc97397c900800
  | 11 => 0x70c1c3c0000000f83c00f807f80d5ab5757ffffffc97397c97f99d55ab4340000000c97397c80798055ab4000000000c97397c800000
  | 12 => 0xffddfffffffffffffc78fffffffffddfdeffffffffffc78fff8fe3ffddfdbffffffffffc78fff8e7fffddf9abfffffffffc78ff80e62
  | 13 => 0xffdffdbffffffffffc7ffff8e7fffdffdaffffffffffc7ffff8e63fffffbffffffffffffffff87ffffffffbffffffffffffffff87fff
  | 14 => 0xfffffdeffffffffffffffff8fe370e1c1c0000000f83f80f800f804cbb3564000000c733f7c7789e1fffffdeffffffffffffffff8fe3
  | 15 => 0x220254000000000387000719d000000000000000000000000000000000000000000000000000000ffddfdabfffffffffc78fff8e62
  | 16 => 0x2000000000000000007000000002000000000000000007000b366cccfffffff38cf8f38f8783002204440000000003870078181
  | 17 => 0x2000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 18 => 0x210000000000000000701c00000200000000000000000700000000210000000000000000701c
  | 19 => 0x200000000000000380000000000000000000000000000000000000000210000000000000000701c00000210000000000000000701c
  | 20 => 0x210000000000000000701c002002400000000003800007180000000000000000000000000000002002400000000003800007180
  | 21 => 0x400000000000000007800000000000000000000000000000000200250000000000380000719c
  | 22 => 0x610000000000000007f01c000000000000000000000000000000004000000000000000078000000004000000000000000078000
  | 23 => 0x2200000000000003870000000002200000000000003870000000002200000000000003870000000002200000000000003870000000
  | 24 => 0x220210000000000387000701c002200000000000003870000000002200000000000003870000000002200000000000003870000000
  | 25 => 0x2204000000000003870078000002200000000000003870000000002202400000000003870007180002200000000000003870000000
  | 26 => 0xb366cccfffffff38cf8f38f87833300cc0000000038c00038f8000b366cecfffffff38cf8f38ff78300220654000000000387007f19d
  | 27 => 0x99326467ffffff0e43e70e781e1081020200000000600600600060000000000000000000000000000b366cedfffffff38cf8f38ff79f
  | 28 => 0x2a00a800000000368000368000020408080000000300c00300060020408080000000300c003000600081020200000000600600600060
  | 29 => 0x2a76acec000000368fef36f87e3aafeabffffffff36bfff3687fff2a54aefc000000368c6836ff7ff2a54a8a8000000368c683680662
  | 30 => 0xbb76ecefffffff3ecfef3ef87e3bb66eccfffffff3ecf8f3ef8783b366cccfffffff38cf8f38f87833060c0c0000000380f803800780
  | 31 => 0xffddf9abfffffffffc78ff80e62ffddf9abfffffffffc78ff80e62ffddf9abfffffffffc78ff80e624c993120000000c73070c700860
  | 32 => 0x81022200000000600600607060000002000000000000000007000fffffdeffffffffffffffff8fe3ffddf9abfffffffffc78ff80e62
  | 33 => 0x81020200000000600600600060081020200000000600600600060081020200000000600600600060080020000000000600000600000
  | 34 => 0x83022600000000603e006071e000000210000000000000000701c00000000000000000000000000008102230000000060060060707c
  | 35 => 0x20408290000000300c00300761c083220200000000603e70600060081020200000000600600600060081024200000000600600678060
  | 36 => 0x20408080000000300c0030006002a54aab8000000368c68368767e2a54a8a8000000368c6836806622a00aa10000000368000368701c
  | 37 => 0x20408080000000300c003000600206082c0000000300f80300778020608080000000300f80300060020608080000000300f803000600
  | 38 => 0x20628080000000300f87300060020408480000000300c00307860020408080000000300c00300060020408480000000300c003078600
  | 39 => 0x2a54a8a8000000368c6836806622a20aa40000000368380368718020628080000000300f87300060020628080000000300f873000600
  | 40 => 0x2a00a80000000036800036800002a74aaf8000000368fe836877fe2870a2f0000000360fe036077fc2a74aae8000000368fe836877e2
  | 41 => 0x2a54a8a8000000368c6836806622a540000000000368c6800000002a22a80000000036838736800002a00ac0000000036800036f8000
  | 42 => 0x2a762000000000368fef06000002a76a8a8000000368fef36806622a54aca8000000368c6836f86622a54aca8000000368c6836f8662
  | 43 => 0x2a768000000000368fef30000002a76aab8000000368fef368767e2a76a8a8000000368fef36806622a762230000000368fef060707c
  | 44 => 0x2a76aca8000000368fef36f86622a76aae8000000368fef36877e22a76a8a8000000368fef36806622a7682c0000000368fef3007780
  | 45 => 0x40810300000000c03000c00780040010000000000c00000c00000040810300000000c03000c0078002a76aefc000000368fef36ff7ff
  | 46 => 0x4c013000000000c70000c70000048912320000000c63060c60786048112020000000c60060c60006040810310000000c03000c00781c
  | 47 => 0x4c982020000000c7307006000604c980210000000c73070000701c4c980000000000c7307000000004c980000000000c730700000000
  | 48 => 0xffddfbabfffffffffc78ff87e624c993330000000c73070c70787c4c990300000000c73070c0078004c982020000000c730700600060
  | 49 => 0x40810300000000c03000c00780040810300000000c03000c007800ffddfbbbfffffffffc78ff87e7effddf9abfffffffffc78ff80e62
  | 50 => 0x40010000000000c00000c0000004c993330000000c73070c70787c4c013000000000c70000c7000004c013000000000c70000c700000
  | 51 => 0x40810700000000c03000c07f80040a10340000000c03380c00798040810300000000c03000c00780040810300000000c03000c007800
  | 52 => 0x4cb93370000000c733f0c7079fc4c993330000000c73070c70787c4c213240000000c70380c70718048b12360000000c633e0c6079e0
  | 53 => 0x4c113420000000c70060c7780604c233000000000c70387c7000004c233000000000c70387c7000004c013400000000c70000c778000
  | 54 => 0x4c993330000000c73070c70787c4c982420000000c7307006780604c982020000000c7307006000604c980000000000c730700000000
  | 55 => 0x4cba0000000000c733f700000004c993730000000c73070c77f87c4c993330000000c73070c70787c4c993730000000c73070c77f87c
  | 56 => 0x4cbb0000000000c733f7c0000004cbb3330000000c733f7c70787c4cba2020000000c733f706000604cba2000000000c733f70600000
  | 57 => 0x60c18390000000f03c00f007e1c60c18380000000f03c00f007e004cbb3774000000c733f7c77f9fd4cbb0340000000c733f7c007980
  | 58 => 0x6c41b080000000f70c00f7006006ad5abb8000000f6bc68f687e7e6ad5aba8000000f6bc68f687e626a81ab00000000f6b000f687800
  | 59 => 0x6e99bb30000000f7b070f78787c6e55b8a8000000f78c68f7806626e01b800000000f78000f7800006cd9b3b0000000f73c70f707e7c
  | 60 => 0x6eddaba8000000f7bc78f687e626edd8380000000f7bc78f007e006edcaab8000000f7bc78368767e6edc0210000000f7bc78000701c
  | 61 => 0x6c41b480000000f70c00f77860060c18380000000f03c00f007e0060418080000000f00c00f0006006eddbbb8000000f7bc78f787e7e
  | 62 => 0x6effbbb8000000f7bffff787e7e6eddbfb8000000f7bc78f7ffe7e6e77b8a8000000f78feff7806626e55bca8000000f78c68f7f8662
  | 63 => 0x7081c300000000f83000f8078007041c080000000f80c00f80060070408080000000f80c0030006007001c000000000f80000f800000
  | 64 => 0x70e1c3c0000000f83f80f807f8070e08080000000f83f80300060070e08080000000f83f80300060070e00000000000f83f800000000
  | 65 => 0xf5ebd3d7fffffff97f97f907f9df3e7cfcffffffff8ff8ff8fff83f367cccffffffff8cf8ff8f878372e5cbc8000000f8bf88f887f82
  | 66 => 0x70e1c3c0000000f83f80f807f80fffdfbebfffffffffff8ff87fe2ffddf9abfffffffffc78ff80e6274e9d3d0000000f93f90f907f9c
  | 67 => 0x7081c310000000f83000f80781c7001c210000000f80000f80701c70e1c3c0000000f83f80f807f807001c000000000f80000f800000
  | 68 => 0x70e1c3d0000000f83f80f807f9c70e1c3c0000000f83f80f807f8070e1c3c0000000f83f80f807f8070e1c3c0000000f83f80f807f80
  | 69 => 0x7023c000000000f80387f8000007023c000000000f80387f8000007001c400000000f80000f87800070e1c3d0000000f83f80f807f9c
  | 70 => 0x70e1c3c0000000f83f80f807f8070e1c7c0000000f83f80f87ff8070e1c3c0000000f83f80f807f807041c480000000f80c00f878600
  | 71 => 0x70e28080000000f83f87300060070e28000000000f83f87300000070e20000000000f83f87000000070e1c7c0000000f83f80f87ff80
  | 72 => 0x70e3c3c0000000f83f87f807f8070e3c3c0000000f83f87f807f8070e30310000000f83f87c00781c70e30000000000f83f87c000000
  | 73 => 0x70e3c3d0000000f83f87f807f9c70e3c3c0000000f83f87f807f8070e3c3c0000000f83f87f807f8070e3c3c0000000f83f87f807f80
  | 74 => 0x7af40240000000febfe800071807a55e8a8000000fe8c68fe806627811e020000000fe0060fe0006070e3c7d4000000f83f87f87ff9d
  | 75 => 0x7811e420000000fe0060fe7806078f1e3f0000000fe3fe0fe07ffc7af5ebe8000000febfe8fe87fe27af52320000000febfe8c607860
  | 76 => 0x7af7ebe8000000febfeffe87fe27af5efe8000000febfe8fefffe27a77e8a8000000fe8feffe806627a55eca8000000fe8c68fef8662
  | 77 => 0x7cf9b3b0000000ff3ff0f707e7c7cf8a0a0000000ff3ff036006607cf80250000000ff3ff0000719c7c99f330000000ff3070ff0787c
  | 78 => 0x7f01fc00000000ffc000fff80007f00a800000000ffc00036800007f000400000000ffc00000780007cf9f3f0000000ff3ff0ff07ffc
  | 79 => 0x7f102420000000ffc06006780607f23fc00000000ffc387fff80007f01fc00000000ffc000fff8000ffddfdabfffffffffc78fff8e62
  | 80 => 0x7f55fca8000000ffcc68fff86627f54aca8000000ffcc6836f86627f540400000000ffcc6800780007f408480000000ffcc003078600
  | 81 => 0x7f99ff30000000fff070ffff87c7f99fc20000000fff070fff80607f99bb30000000fff070f78787cffddfdabfffffffffc78fff8e62
  | 82 => 0x7ffec0c0000000ffffff38007807ffe8888000000ffffff30806027ffe0000000000ffffff00000007fe1ffc0000000ffff80fffff80
  | 83 => 0x7ffe0000000000ffffff00000007ffe0000000000ffffff0000000fffff9abffffffffffffff80e62fffecccfffffffffffff38f8783
  | 84 => 0x7ffe0000000000ffffff00000007ffe0210000000ffffff000701c7ffe0000000000ffffff00000007ffe0000000000ffffff0000000
  | 85 => 0x7ffe0000000000ffffff00000007ffe0654000000ffffff007f19d7ffe0400000000ffffff00780007ffe0400000000ffffff0078000
  | 86 => 0x7ffea8a8000000ffffff36806627ffea800000000ffffff36800007ffe8080000000ffffff30006007ffe2020000000ffffff0600060
  | 87 => 0x7ffe2230000000ffffff060707c7ffe2020000000ffffff06000607ffe2000000000ffffff0600000fffff9abffffffffffffff80e62
  | 88 => 0x7fff0000000000ffffffc0000007ffeaca8000000ffffff36f86627ffea8a8000000ffffff36806627ffe8080000000ffffff3000600
  | 89 => 0x7fff3000000000ffffffc7000007fff3330000000ffffffc70787c7fff3000000000ffffffc7000007fff0310000000ffffffc00781c
  | 90 => 0x7fffc3c0000000fffffff807f807fffc000000000fffffff8000007fffb8a8000000fffffff7806627fffb800000000fffffff780000
  | 91 => 0x7fffe8a8000000fffffffe80662
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x3f01f003dfb0005ef700000000000fff000000ffbbfef000000000007f70000005bbb3af000000000005400000004932108
  | 1 => 0x4521000853160864110000000004401000842040860100000000003c70e303c03f03d803f000000001520400151160154018
  | 2 => 0xcc932518c68d18e8383000000004401000842040860100000000000090050004890000283000000005421400942160970118
  | 3 => 0xcc932518c68d18e838300000000c08304180680182038000000000cc932518c68d18e8383000000008892251084891088283
  | 4 => 0xcc93e718c68d1bf83af00000000cc932518c68d18e838300000000cc922518c68d10c828300000000cc032018c20418e8100
  | 5 => 0xcc932518c68d18e838300000000dcb36519c69f19f839b00000000cc9b2d18c68dbce8fc300000000cc976518c68d59fa38b
  | 6 => 0x4401000842040860100000000001420400140160150018000000000120000011120004010000000000005400000004932108
  | 7 => 0x1552000495316004401000000001540540494204497210800000001112440411112411601800000000cc932518c68d18e8383
  | 8 => 0x14105004813004826100000000015525404953164976118000000011124404111124116018000000015525404953164976118
  | 9 => 0x15520004953160044010000000015405404942044972108000000015125404913124936118000000015525404953164976118
  | 10 => 0x15524404953164156018000000015524404953164156018000000015525404953164976118000000015520004953160044010
  | 11 => 0x2020d08a42840ec22d40000000015525404953164976118000000015525004953164866110000000015525004953164866110
  | 12 => 0x2020d48a42840ed32d4800000002020b2da42840bca8fc3000000020208eba42840a798c6f00000002020808a42840a400c40
  | 13 => 0x2162848a56856a550c58000000020e1829a4e84da4c8c430000000203f81fa43dfba405ef700000002032808a43952a404c50
  | 14 => 0x2ce9b2dbceecdbce8fc300000002c28b0cbc2ec0bc20fc000000002ce9b2dbceecdbce8fc300000002460908ac6a44ac60d40
  | 15 => 0xfffffffca9f2b71295bb128d2b7fffffffca8d2b71284a912892a7fffffffc204092020020020102400000003560d48ed6a44ed72d48
  | 16 => 0xfffffffd2144924211204207024fffffffd0104104011004007000fffffffcecd3b71ac6ad1ae93a7fffffffcecd3b71ac6ad1ae93a7
  | 17 => 0xfffffffd3164104311324007010fffffffd3160924311320205034fffffffd3044d2430020431302cfffffffd3004c04300004312008
  | 18 => 0xfffffffdb8d6f75384a9539b2affffffffdb1e6d65315b253172bcfffffffda9d6b75295a9528f2a7fffffffd3164d2431132431703c
  | 19 => 0xfffffffdc182145817801005280fffffffdc087145806805823380fffffffdb9f6f75395bb539f2bffffffffdb966f2539132539f03c
  | 20 => 0xfffffffdf167d25b13325b3713cfffffffde9d7b75a97a95aaf3a7fffffffde8d7b75a86a95aab3a7fffffffdc187145817805827380
  | 21 => 0xfffffffdfcd2b75bc6ad12c92a7fffffffdfc07e05bc2045bfa108fffffffdfc02a05bc20412c8000fffffffdf1e7d65b17b25b373bc
  | 22 => 0xfffffffdfdf7f75bd7bf5bff3bffffffffdfdf2b75bd7bf12cd2b7fffffffdfd67f25bd3365bff13cfffffffdfcd7f75bc6ad5bfb3af
  | 23 => 0xfffffffdfdf2a05bd7bf12cc010fffffffdfdf2145bd7bf1045290fffffffdfdf0925bd7bf0245034fffffffdfdf0005bd7bf0044010
  | 24 => 0xfffffffdfdf4d25bd7bf435703cfffffffdfdf4d25bd7bf435703cfffffffdfdf4c05bd7bf4356018fffffffdfdf2b75bd7bf12cd2b7
  | 25 => 0xfffffffdfdf7f75bd7bf5bff3bffffffffdfdf7b75bd7bf5aef3b7fffffffdfdf7145bd7bf5867390fffffffdfdf7005bd7bf5866110
  | 26 => 0xfffffffdfc97e55bc68d5bfa38bfffffffdfc07e05bc2045bfa108fffffffdcd973558d78d58ef383fffffffdfdf7f75bd7bf5bff3bf
  | 27 => 0xfffffffe66499aae6a64ae61d64fffffffe22489aa62860a601c64fffffffe22489aa62860a601c64fffffffdfdf7f75bd7bf5bff3bf
  | 28 => 0xfffffffea80aa0b68000b688000fffffffeaadabfb6ace9b689ee7fffffffe828a1cb42cc0b401ec0fffffffeaadabfb6ace9b689ee7
  | 29 => 0xfffffffeeedbbfbeeeedbee9fe7fffffffeabfabfb6bdfbb68def7fffffffeaadfffb6ace9ffbbfeffffffffeaadabfb6ace9b689ee7
  | 30 => 0xfffffffeeedbbfbeeeedbee9fe7fffffffeec9ba5bec68dbee8383fffffffece9b3dbceecdbce9fc3fffffffec28b1cbc2ec0bc21fc0
  | 31 => 0xfffffffeaa0aa8b6a840b688c40fffffffe828a1cb42cc0b401ec0fffffffe22489aa62860a601c64fffffffe22489aa62860a601c64
  | 32 => 0xffffffff234c9ae63960e607c64ffffffff030c18e43940e407c40fffffffeeedbbfbeeeedbee9fe7fffffffeaadabfb6ace9b689ee7
  | 33 => 0xffffffff336cdae73972e717c7cffffffff33689ae73972a605c74ffffffff324cdae72860e713c6cffffffff300cc0e70000e712008
  | 34 => 0xffffffffe3cf9efe3fe0fe27fe4fffffffffbffffffbffbffbffffffffffffc20f18fc2a40fc23d40ffffffff336cdae73972e717c7c
  | 35 => 0xffffffffb3eedef73df2f717efcfffffffffff89affffffa645c74fffffffffffabfffffffb6cdef7fffffffffe4ffaffea64fffbd6c
  | 36 => 0xffffffffc28f1cfc2ec0fc23fc0ffffffffbbfefff7bdfbf79feffffffffffbadefff7ace9f79beefffffffffb96ef2f79132f79f03c
  | 37 => 0xffffffffeadfbffeaee9feabfe7ffffffffc38f1cfc3fc0fc27fc0ffffffffc38f1cfc3fc0fc27fc0ffffffffc38a1cfc3fc0b405ec0
  | 38 => 0xfffffffffffa1cffffffb445ed0fffffffffedfffffeeedfffbfeffffffffffedfbfffeeedfeebfe7fffffffffe8ffcffeec4fffbfc8
  | 39 => 0xffffffffeadfbffeaee9feabfe7ffffffffe98fb4fe9780feaf380ffffffffffffbffffffffeefff7ffffffffffff1cfffffffc67fd0
  | 40 => 0xfffffffffc0aa0ffc204b6c8000fffffffffbffffffbffbffbfffffffffffff3efdeff3ff2ff37ffcffffffffebdfbffebfe9feaffe7
  | 41 => 0xfffffffffedabfffeeedb6c9ee7fffffffffed000ffeeed0040000fffffffffdfaa0ffd7bfb6cc010fffffffffc0fe0ffc204fffa108
  | 42 => 0xfffffffffffcc0ffffffe756018fffffffffffabfffffffb6cdef7ffffffffffffffffffffffffffffffffffffedfffffeeedfffbfef
  | 43 => 0xffffffffffff00fffffffc66110fffffffffffefffffffff7dfefffffffffffffefffffffff7dfefffffffffffffcdaffffffe757c7c
  | 44 => 0xfffffffffffffffffffffffffffffffffffffffbffffffffeefff7ffffffffffffbffffffffeefff7ffffffffffff1cfffffffc67fd0
  | 45 => 0xffffffff330cd8e73940e717c48ffffffff300cc0e70000e712008ffffffff030c18e43940e407c40fffffffffffffffffffffffffff
  | 46 => 0xffffffff300cc0e70000e712008ffffffff234c9ae63960e607c64ffffffff224c9ae62860e603c64ffffffff336cdae73972e717c7c
  | 47 => 0xffffffff33689ae73972a605c74ffffffff3364d2e73972431703cffffffff3364c0e739724316018ffffffff336000e739720004010
  | 48 => 0xffffffff030c18e43940e407c40ffffffff336cdae73972e717c7cffffffff336c18e73972e407c50ffffffff336cdae73972e717c7c
  | 49 => 0xffffffffabdebff6bde9f68fee7ffffffff838e1cf43dc0f407ec0ffffffff336cdae73972e717c7cffffffff320cc8e72840e712c48
  | 50 => 0xffffffffc28f1cfc2ec0fc23fc0ffffffffbbfefff7bdfbf79feffffffffffb8def7f784a9f79b2afffffffffb80ee0f78000f79a008
  | 51 => 0xffffffffff0ff8fffb44ffffd48ffffffffc38f1cfc3fc0fc27fc0ffffffffc38f1cfc3fc0fc27fc0ffffffffc30f18fc3b40fc27d40
  | 52 => 0xfffffffff3efdeff3ff2ff37ffcfffffffff3efdeff3ff2ff37ffcfffffffff18fd4ff1780ff37388ffffffffebdfbffebfe9feaffe7
  | 53 => 0xfffffffffedfffffeeedfffbfeffffffffffdfef7ffd7bff7df2bffffffffffdfcc0ffd7bfe756018fffffffffc0fe0ffc204fffa108
  | 54 => 0xffffffffff6efafffb76f7dfc7cffffffffff6ffafffb76ffffd7cffffffffff6abafffb76b6cdc74ffffffffff6000fffb760044010
  | 55 => 0xfffffffffffa1cffffffb445ed0ffffffffffffffffffffffffffffffffffffffefffffffff7dfeffffffffffff6ffafffb76ffffd7c
  | 56 => 0xffffffffffff00fffffffc66110fffffffffffefffffffff7dfefffffffffffffabfffffffb6cdef7fffffffffffaa0ffffffb6cc010
  | 57 => 0xffffffffbbfefff7bdfbf79feffffffffff838e1cf43dc0f407ec0fffffffffffffffffffffffffffffffffffffff1cfffffffc67fd0
  | 58 => 0xffffffffb28edcf72cc0f713ec8ffffffffbbfefff7bdfbf79feffffffffffabdebff6bde9f68fee7ffffffffab0eb8f6b940f68fc40
  | 59 => 0xffffffffbb6efaf7b972f79fc7cffffffffbadefff7ace9f79beefffffffffb80ee0f78000f79a008ffffffffb3eedef73df2f717efc
  | 60 => 0xffffffffbbfebff7bdfbf68fef7ffffffffbbfe1cf7bdfbf407ed0ffffffffbbfefff7bdfbf79feffffffffffbbf6f7f7bdfb539f2bf
  | 61 => 0xfffffffffe8ffcffeec4fffbfc8ffffffffc38f1cfc3fc0fc27fc0ffffffffc28f1cfc2ec0fc23fc0ffffffffbbfefff7bdfbf79feff
  | 62 => 0xfffffffffffefffffffff7dfeffffffffffffffffffffffffffffffffffffffffefffffffff7dfefffffffffffedfffffeeedfffbfef
  | 63 => 0xffffffffc30f18fc3b40fc27d40ffffffffc28f1cfc2ec0fc23fc0ffffffffc28f1cfc2ec0fc23fc0ffffffffc00f00fc0200fc22100
  | 64 => 0xffffffffc38f1cfc3fc0fc27fc0ffffffffc38f1cfc3fc0fc27fc0ffffffffc38a1cfc3fc0b405ec0ffffffffc38000fc3fc00004000
  | 65 => 0xffffffffc3af1cfc3fd2fc27fd0ffffffffcf9f3dfcffcdfceffc3ffffffffcc9f25fcc68dfcea383ffffffffcb9f3dfcbfc9fcaffc3
  | 66 => 0xffffffffe3cf9efe3fe0fe27fe4ffffffffc38f1cfc3fc0fc27fc0ffffffffc20f08fc2a40fc22d40ffffffffd3af5cfd3fd2fd37fd8
  | 67 => 0xfffffffff36fdaff3b72ff37d7cfffffffff16fd2ff1332ff3713cffffffffebdfbffebfe9feaffe7ffffffffe8dfb7fe86a9feab3a7
  | 68 => 0xfffffffff3efdeff3ff2ff37ffcfffffffff3ef9eff3ff2fe27ff4fffffffff3cfdeff3fe0ff37fecfffffffff38fdcff3fc0ff37fc8
  | 69 => 0xfffffffffdffb7ffd7bffeef3b7fffffffffdff00ffd7bffc66110fffffffffc0fe0ffc204fffa108fffffffffbffffffbffbffbffff
  | 70 => 0xffffffffffdfbfffffedfeeffe7ffffffffff8ffcffffc4fffffc8ffffffffff8fbcffffc4feeffc0fffffffffedfffffeeedfffbfef
  | 71 => 0xfffffffffffabfffffffb6cdef7fffffffffffaa0ffffffb6cc010fffffffffff89affffffa645c74ffffffffffdfffffffedfffffef
  | 72 => 0xffffffffffff9efffffffe67ff4ffffffffffff1cfffffffc67fd0fffffffffffcdaffffffe757c7cfffffffffffcc0ffffffe756018
  | 73 => 0xffffffffffffdeffffffff77ffcffffffffffffdcffffffff77fd8ffffffffffffbffffffffeefff7ffffffffffffbcfffffffeeffd0
  | 74 => 0xffffffffebd7b7febfe95aaf3a7ffffffffeadfbffeaee9feabfe7ffffffffe24f9afe2a60fe23d64fffffffffffffffffffffffffff
  | 75 => 0xfffffffffe4ffaffea64fffbd6cfffffffff3efdeff3ff2ff37ffcffffffffebdfbffebfe9feaffe7ffffffffebdc9afebfe9e607c64
  | 76 => 0xffffffffffffbffffffffeefff7ffffffffffdfffffffedfffffefffffffffffffbffffffffeefff7fffffffffedfffffeeedfffbfef
  | 77 => 0xfffffffff3eedeff3ff2f717efcfffffffff3ea9eff3ff2b605ef4fffffffff3e7d6ff3ff25b373bcfffffffff36fdaff3b72ff37d7c
  | 78 => 0xfffffffffc0fe0ffc204fffa108fffffffffc0aa0ffc204b6c8000fffffffffc07e0ffc2045bfa108fffffffff3efdeff3ff2ff37ffc
  | 79 => 0xfffffffffe4ffaffea64fffbd6cfffffffffdfff7ffd7bfffff3bffffffffffd6ff2ffd336ffff13cfffffffffe0fe8ffea44fffad48
  | 80 => 0xfffffffffedfffffeeedfffbfeffffffffffedfffffeeedfffbfeffffffffffed7f7ffeeed5bfb3affffffffffe8ffcffeec4fffbfc8
  | 81 => 0xffffffffff6ffafffb76ffffd7cffffffffff6ffafffb76ffffd7cffffffffff6efafffb76f7dfc7cfffffffffedfffffeeedfffbfef
  | 82 => 0xfffffffffff304ffffff1864390fffffffffff225ffffff10cc293fffffffffff000ffffff0044010ffffffffff8ffcffffc4fffffc8
  | 83 => 0xfffffffffff2b7ffffff12cd2b7fffffffffff092ffffff0245034fffffffffff808ffffffa444c50fffffffffff325ffffff18ec393
  | 84 => 0xfffffffffff714ffffff5867390fffffffffff4d2ffffff435703cfffffffffff4d2ffffff435703cfffffffffff4c0ffffff4356018
  | 85 => 0xfffffffffff89affffffa645c74fffffffffff7f7ffffff5bff3bffffffffffff7f7ffffff5bff3bffffffffffff7e0ffffff5bfe118
  | 86 => 0xfffffffffffabfffffffb6cdef7fffffffffffaa0ffffffb6cc010fffffffffffa1cffffffb445ed0fffffffffff89affffffa645c74
  | 87 => 0xfffffffffffcdaffffffe757c7cfffffffffffcdaffffffe757c7cfffffffffffcc0ffffffe756018fffffffffffabfffffffb6cdef7
  | 88 => 0xfffffffffffcc0ffffffe756018fffffffffffffffffffffffffffffffffffffffbffffffffeefff7ffffffffffff1cfffffffc67fd0
  | 89 => 0xfffffffffffee0fffffff7de018fffffffffffcdaffffffe757c7cfffffffffffcc0ffffffe756018fffffffffffcdaffffffe757c7c
  | 90 => 0xffffffffffff1cfffffffc67fd0ffffffffffff00fffffffc66110fffffffffffefffffffff7dfefffffffffffffee0fffffff7de018
  | 91 => 0xffffffffffffbffffffffeefff7
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xc24c99ce928c451b093a583
  | 3, 0 => 0x81a38ac4d4993092660488b095458481a30b84d49130950604a4c4dae92481b495458492b095458483b09506048db09506046630950604a4c51184d492b095060481b095a5846124cc05847f309506048930950604612a92a584a4a31124d461264c056481b8950464612a1383e481b7554584612a12a604a4b3524584612a926584612a13a60489b095458481b09505a481b755060492b09504f4612a0c02f4
  | 3, 1 => 0x66b095458481bed0c58489b095060481b88e859492b095067481aa90e58461270ac3e4612a13a6849c2d55458481b091a584612a1266647b3095060481b095260461270e8584adc0d0a5b481b78e862499b092858481be90a60461260b852481aa10e604adbf91058492b09346049c2d55060481b0966574a4b31504d481b795445481b09625848db0954584a4ad544584612a1326047fb09506048e309544e4
  | 3, 2 => 0x612a126604
  | 4, 0 => 0x612a12674302c0d84a02e1616b73b89b9524b5b81b0924585adc9584a8302d26286e2b13565ac24c1a0b8b0361248c0565a4d0d6aa2342c0dc4742b1196b7326124cd0b3881b095458581b09506002a80184a8300152b703612a09ab03612a8c058566b08e85c2c2c0d84912e1616b74381a20b0b5b83b095068500526068c26a50e4ac2551a1606c254180a0b3b92b095060592b08e8602c2d6e06c2441616930349230d0b4992b0950605adb3184a8342d265b0344161584aa5424cd0b385a9d0b8585
  | 4, 1 => 0x6124cb8561f2d2628c2541356066e2e1589ab5b9c2d55068592b08e8602b2c0dbcc25516163503612a0c0ac25424cc0565612a12668302c49847430159693036f244d0a0081aa0c0124a4b34e858242d6e86fe441a1693037a2309ab6aa1ae0e868581b097ea8302c0d84aa2c01567b25611d0d0a0081b09503349dc0d1c6826ab0926742e161400c2551600a93e81b095060581b0954580c2c8984a82e0f9606c2552a0b0b3d81b88e868581b09545626ac4d84742e161606c255160a0b4381b0962685
  | 4, 2 => 0x81b096aa8302c0d84a8339816b73b81a20b0b03612a0b84d59f40db67434280206c254181206c25418032b5ba4c0d105850040d545809256decc2541a164b03612a0c0b497a231126850049584a830250e70b5551a1606fb612a8b0b4981a30ac4d561270e8682b2c0d84a83012169303461a09ab4981b29504d5b0b095093342d0e4ac25a1816b7037d214d0b495a9d0b0545a1bf984b4302b31847430159606c254170a4b038030950605a4c0d848c26ad0e66c24a1a1606c2551608ab5b81b5ce8485
  | 4, 3 => 0x9c2d4e8602b2c0d84aa43161693036b9d09ab4981b095c58581b09506027ad0e26c2551a1692cc3a1589ab49612a12660581b096aaa2c2cfa4ac23a159692c24c1a0a4b037d3095060581b0950602e2c0d84a853981606c254214c0b5b612a126685a4c4d84922c2c0d84a830049606c249170b0b03612a8b0485a34958474342d6e26c2541a169ec25424cd0b4981b096458581b0950602c2d2584a849935606c2551609cb4981b7924585a340dc474342d2606852b13568f03612a0c0b4381bed0c685
  | 4, 4 => 0xa4cee068c26ac7184742e13968703612a0c0b3381b0954585a4c0d6aa826ac9584a830159584a84e1d0d0b037a238d056581b7184a8302c9584a8341816930349220b0a0081b095434488b08e85c2c2c0d84aa2c049606d23a170b0b4989b5ce8485a4d0e26e5492c0de88c3417166503612a0c0b03612cd5060581b0954a8302d4606de3a1a1606c24f970b0b03612a14c60581b698474302b08e25c2b149606c254180aeac25424cb83e581bd184a8302ced84a84998164ac2541d0c0b037130950605
  | 4, 5 => 0xa4c0d94a8242d0e06c2569a160701612a0c0b49612a12e68581b0954942c2cee0692471a16930361288b0ac2499d0c0565a440d84a8302d2606f444161626c23a180acb036cb0950685a4b5d9674242ced6a7430151692ca5424cd0b497a3315068581b78e85c22ac0d84a830119606c259aa8b0b4981aa10a4d592b08e8672b2cb606c254181693035aa48b0b03612a8b05750056e06882c240de8c25516140103611803291c81b095458581b0954581a2c0d84a8300cd68f036b1d0d0b5b612a126605
  | 4, 6 => 0x206c22c061206c25e2a0c0b4981b5d2448581b095093302ce206c25418164ac2521d0c0b5b92b095068500309509330256d84933416164ac23a1589eb4981b71504d596c0d84aa2c2d2606c25413558474301585eb25611c8c0565
  | 5, 0 => 0xa4d0e26c2491a1a933b95b08e2686b54ee06c25a0f9a92c2499d0d0586a1cee06c25a181a933b9aad4e8686004ee06f4471a1606c2541a0c0566a1c0d849234171a8703612a8d04869dc0dd2c2551a1a933b89b28e8686a7cee06c2491a1a933b81b952248696b08e2682e1598014981b0924585a4d0e06c2591a1a934381b096860681b09307434171a933b671d0d0216a4c4d847434161ab703612d5506869dc0d1c7434121a93437a338e8686a4c0d84a034161a932f81b08e8686a4c0de86e2b135a06c23a180ac0560040d84a43a181677385aaa8e86860056e06c2541a16930d612a0d0566
  | 5, 1 => 0xadc0d84a8429a1a8703612d554686a4b0926682b0f9a7703612a95068681b09547434161acb3b94308e8506a4c0cdc682b135a92cc612a0e8686a4d0e06e549121ab703612a0d0126ac40da8c23a1a180103612a0b83e5004ee06c2541816931581bd0dc6869dc0db2c23a1a180103611d0c0585a4c0db4c23a1a1a7703611d0c0546add2606c25a161a771781b08e868696c0d84742e161a93037a371506869dc0df6863a1a1a93035c1d0d0266a4ce184983a1a1ab73b81b0924686adc0d84a834161ab725611d0c0566a4c0d846e2b135a93037a309506860052606c2541816933b5aa84e8686
  | 5, 2 => 0xa4cee26bf3a1a1a3503611d0c0566a4c0d84a83a1358014981bd1186859dc0dbec23a1a1ab749612a1266860040ce8602b0496b74381b0968606add0e70b53a1a1a933b81b9cdc6860052606d73a1216b73081b08e868681b097e7430159a9d3b81b0924686a6cee5ac2389a1a9303612a0d05269dc0d94c2551a1a9307612a0e8686a4cee68c2391a1a9303461d0d0486a4c0de8c254135a933b85b94e8486a4cee0691441a1ab7037d309506860040d84742b0cd68703612a90c686a4c4d847434099a930361220e8586a4d0e06c2571a1a9302612a0e8686adc0d84a8539a1984a8499d0d05c6
  | 5, 3 => 0x9f4ee4ac23a1a1a934081b08e868681b08e85c2b149a932d612d550686a4cee70b55a0f9a7703712fce8686b2cee06f4371a1ab73281b0950686a1cce06c2551a1ad74961260e8686adc0db4c23a1a1a93326124ce8686a4d0e0692441a1a933b5a9d0d0256add0d9cc23a1a1a7713612a8e8686b2ced84963a1a1ab53b9c2d4e8686ac4ee06c2491a1ac0c25424ce8686ac45606c23a1a1ab7037a309506860056e06c2541816b73b7e2e0e8686a9c0d847434161a8703612a8d0126a4c5184742b135ab73b612a1266860040d845c2c0b96b7385a9d0d0566a4cee26e53a109a9303729d090266
  | 5, 4 => 0xadcee26e53a121a4b03611d0c0566add0e06b83a1a18015ba1c0d10685a4cee06ea369a1a76c2389a0b8526a4cee50f437141a87037a30954686a4c0d84a83a18180125611d0c0565adc0d84742c12180103611d0c03559dc998474341858014981b2950685a7c0d84a834159a933b89b9524746a4c4db87434159a77385a9d0d0606a8c0d847434161ab7036e3095068681b08e8602b121a9303651d0ac4d666308e8682e159a7725612fce8686a4c0d84923a161ab53b67308e8686a4c0d84a82b135a9303612a0d04d6adcee06e53a135aaf3b81ae0e86869c40d84742e161ac73b81ae0e8686
  | 5, 5 => 0xa4c0d84a830159a772081b08e8686adcb606c2541a1acb3b9c2d4e8686add0e06c23d9a1a934381bd110686add0e06c2501a1a9303612a0d0606a4cee06ea371a1800c23a170b0055a4ce65ac2389a1ab73b7a3092c68681b096a7430159ab53b81ae0e8686a4ceddcc24b1a18015b81b08d019581b08e86730159a06c2541d0b8586a4cee1ac2541a1a06c23a1a0bc56681b08e85c2b135a930361248d058681b08e85c2c141a06f4612a8d05660040d847430159693427eb08e8686a4c0d84922b0f9ab73b89afce8686a4cee5ac24c1a1a7703612a0e8606a4d0e06b5491a1a77037a3091c686
  | 5, 6 => 0x81b08e85c2c115a77037a2d554686adc0d84a83a181ab7439db092c6869dc89847434191a06c23a180ac126adcee06c25a135a8703612a928686a4c0daec23a121ab74381b94e8486a4c0dd2c2541a18000081b0950604b2ced9cc23a1a1a9338679d0d0566ad4ee26c23a1a1ab13b94308e850681b7984742e161a06f4371a0b856681b09505c2b0f9ab713611d0d0566add2686c24b1a1ab73b5a9d0d05469dc0d84a834181a934381b09446860050e06c25a181606c23a1a0c0586a4ce16aa83a1a1ab74389b08e868681b08e85c2c015ad53b81bd0dc686a4c0d847431961a93037bb08e8686
  | 5, 7 => 0xae51206c23a1a1acb3b81b28e8686a4bd984a83a1a1a933b81afd24686a4c45847434161a933f81b08e8686a4c0de88c34159a771f7e308e86869dc4d847434181a9303691d0d0586a4cedca74240e9ab70380b09506866c331847434159a06c23a1a03e1e6a1cb606c2551a1a93036127cd0586ad4ee06e53a121a933b8a394e84d6a4cee066e2b135a92c2389a0ac526a4b5d96c23a1a1a92cc3a1a0ac4869dc0de8aa431a180103612a950685a4b095093340f9a93037d214e8686b2cee06c2381a18015b81b0968585a4c0de8c2461a1a933b96b94e2486a4cee06e5490f5ab6c2499d0d0566
  | 5, 8 => 0x81bd184a834171ab703612a126686adce206c2541a1a9303612a0903e69c2d4e8682e159a930365309506869dc0d84ab3a1a1a934396c0d106860040ce85c2c04969b3b81bd0dc6860056d84a8499a167703611d0d02a6adcede8ce3a1a1a06f4611d0c05669dc0d84aa2b0f9a931c611d0d04e69dc0d8474340a1a7703612a92468681b89847430159a930361290e84d69dc0d84ad3a1a1a9303602a0e8686a1ce16a7434171ab703612a0c0566b2cee06b83a1a18014381b08d0185a7cee70b53a1a1a933b87ae0e8686adc0d84a834181a870370b08e868681b08e8602b13da93037a30968586
  | 5, 9 => 0x81b08e85c2c139a7703491b8d05c6a4cee06c254135a93035a9d0ac4d6a1c0d84aa34181a93036f1d0b0486a4c0d84742c135a7703611d0d02c6a4bd184a8499a1a06dc611d0c056692b08e86830159a9313612a0e8686a4cb5a8c2389a1a871f81b08e8686a4c0d94a834159a76c23a1a0c02f6a4c0d84a8501a1a93037a214d0566b2cee26c23a1a1a7725611c8d0606b54ee06c2381a1abb3b81a20e8686a4b09509f499a1a93036e2f4e8686a4c0db8853a1a1ab73b89b09246860000206c25516128725611d0d0606add0e06c2441a1a933b819d09039681b09547430159ab33b81b94e8486
  | 5, 10 => 0xa6cee70b53a1a1801499dc0cde6859dc9584aa3a1a1ac103612a0e8686a4ca1847428099a933b81b951e7460056d84a8340154014996b0930685a4c4d84742c12180103612a0e860581b08e8602b0cda873881b095468681b08e85c2c121ad53b81b28e8686a4c0d84a43a181ab73b81afd24686005aa76b83a1a16770370308e8686a4c0dbc7434115acb3b81b94e84869dc7606c23a1a1a92c25424ce8686adc0d84a834141a9f3b81b0950686a4cee2692371a1a933b89b70e86869dcaa06c2551a1ab73b81b95244869dc0dacc23a1a1a933b8a3d0dc6869dc9584743413da9303611d0b0546
  | 5, 11 => 0xac4ed9cc23a1a1a93037a35ce8686a4ce16aa43a1a1a8713611d0d05c6a4c0d84a82e0f9a8703612a8d050696c0d84a834171a9f3b89b08e8686a4cee06c254181a06c25a9d0b8586adc0d849234159a92f4661d0d0566a1c0d84a034171a9303611d0c0586b2cee06c2391a1a7724611d0d05f6acc0da8c23a1a1a06c23a180ac46696c0d847430159a933b9540d106869dcc606c23a1a1ab74381b09246869dce1849b3a1a1a06c2552a0e8686a4b0918893a1a1ab13b9c2d4e8686005261ac2541a16933b952e0e86860040d84a8340016bd03612a0e8686adc0d84a834015a932d81b0968586
  | 5, 12 => 0x9dc65847434181a77036d9d0d0606a4d0e26e53a121a7703711d0d04666124ce8682e159ad13b81bd0dc686a4cee06c25a12dab70361290e8606a4cee26f4371a1a8703612a8d00569dc0df2c23a1a18015ba1b092c685a4cee70cf3a1a1a932d612a126686b54ee06e53a121ab6c25424ce8686a4c0d246e34159a06c2552a0d0566a84ee26c23a1a1a06c23a1a0ba5660050d84aa3401567703612a0b83e6b2cee06883a1a1a76b53a1a0b8546a4ced6aa23a1a1a8703612a8d01860040d84a8301596933981bd0dc686adcee0692441a1a934381b94e84d681b6584743415980103612a0d0605
  | 5, 13 => 0xa74ee26c23a1a18015b81aa0d0125005aa76c2391a16933b81bd118686a4c0d847432961ab71881b08e8686add0e4ac23a1a1a93437a3092c686a4cee06f1371a1ab703612fd50686adcee06b5491a18010361180ac2e59dc0de8e13a1a1a933b88394e8486a4c0de8b5541a1a7725611d0d0466ac4ee06b83a1a1a9303651d0ac486a4d0e06c25a149a7722611d0d05e6a84ee06e53a121a0701611d0c05660040d84742e0d1677037730954686a4cee286e34135a93385a9d0d058681b09367434159a7703612c4e86860040d84aa3a161606c23a170b012600526066e2b1356770361248d0606
  | 5, 14 => 0xa4cee5c823a1a1a06f4611d0b8586b2cee1ac23a1a1ad53b612e0e8686004ee06ca551a16b13b89b08e8686a4b35847434161a9d3b81b94e8486a4c0d849134161ab73b81bd1106868e40d84742e161ad53b81a20e8686a4cee06ee441a1a933b8a328e868681b08e85c2c0d180103612a8d0585a4d0d6a7434151a7103611d0c05660052606883a161693399c2d4e86860056e06c2540c140103612a8ac3e5adc0df0c23a1a1a7703612a8d04d6adc95847434159ab73b81b0950606adc0d847430161a93036e1d0ac4d6b2cee5ac2389a1ab71a81b0950686adb09509334159a9303611d0ac4d6
  | 5, 15 => 0xadc0d84a834121a933b81b2950686add268703441a1ab13b81b94e84860050e06aa340496933b81bd10a686adc0daec23a1a1a933b81b0968516a4ce16a7434099a9325611d0c05669dccd84943a1a1a7712611d0d0606a4ceda0c2389a1a92f87ab08e8686a4cee70c73a1a1acf3b81b28e8686a4c0d8474340f1a93037a2a10a686adb31847434159a933b9430916746b2cee06c25a0f9a770371b08e8686a4c0d84a8491a1a8b3b81afce8686a4c0d6a742c121a934381b09684d6a1c0df6c2551a1a933b81bc0dc6869dc8d847434175a92b53a1a0ac546a6c0d847434099ab74394308e8506
  | 5, 16 => 0xadc0d84a834065a06c2471d0d056600308e8602b0156933b89b0922686adc0d84742b135a93307f308e8686a4b39847434099a932d61260d0566a4c0d84922c121a06c2541d0c05669dc0de8c25a181a7703612bce8686add0e7703441a18014f81b09506850050e06c2550c1606c2541d0d06069dc9584b43a181a06c2461d0d05c681b08e8602b141a7725611d0c0566a4cee68b83a1a1a7703371a0b84d69dc95847434181a771e81b08e8686ad4ee50c23a1418014981b09504d5
  | 6, 0 => 0x9dc0de8c2371a0b8f5b9dc0de8bf3a1a1c01499dc0dca741db56a7703611d0d01279dc0d84aa3a1a0acf499dc0d84833a1a1eb13b81b08e868283d6e933b61258e8687a4d0e06c23a1a016f499dc0d847434051e933b81b0958743438029303611a0b02e6adcee06c2491a090f49a340d84bf3a1a1eb73b81b4d8474343d2677037e308e06870040d847434170b0c00adc0d84681700d8014981b08e46801b4ee06c25a9d0d0607adc0d84743415824e00a6d0e06c23a1a18014981b08602e1334ee06c23a1a0b8547a4cee06c2511d0d0e009dc0d84b43a18180000adc0d84a8342d267703611d0d04b7a4c0d84743415840e0081b08e85c2b0f9a933b81ae0e86e343d2677135c1d0d0487
  | 6, 1 => 0x52670b53a1a0acd5ba1c0dcac23a1a1e92dc66308e8682b3d2606f4611d0ac4d79dc4d84743417090e00ac4ed847434015ab74381b08e868183d267703612d07c127a4c0d84743415816e00a6ced847434015ab73b9bc0d8474343802933b81ae0d02e60056206c23a1a0acd3b81b0954943a1a1e933b96c0dca742438029303441d0d0036a4c0d84a83a1a090f66a4c0d84a83a1a1e934381b08e8681dbd26770d611d0d0127a6cee06c23a1c4d0f499cc0d8474371a1e934381b08e868293d262b03611d0d0127a4d0e06f4612d0d0f499dc0d847434125c0149a1ce16a7434300206c23b1d0d0026b2cee06c23a1a090e00a4cc206c23a1a1a773481b08e8682e38027703651d0d05c6
  | 6, 2 => 0x52676963a1a024c00a4c0ce8300900d80103611d0d00300b4ee5b03612a8e8687a4cee6d03611d0d0e00a4d0d9cc23a1a1801499cc0d84681735a6770377308e8687005268703340b824c00adcee06c2491a1a933b89b08e86e343d26772d72b08e26870056e2b03611d0d0d589dc0d847434015eb73b81b958474243d267103611d0d05870050e06743417024d499dcb58471340c1e933b81bf194743438029303611d0d03f60052606f4612a0d0d499dc0d246e34121e933b81b70e868243d2606c23a1a0ac3b7a4cee06c3611d0d0e00a4cedf8b83a1a1a9303611d0d056293802d53b819d0d0126a6cee06c23a1a00ae00a7cee067434049a933b96b097671343d2677036123ce8687
  | 6, 3 => 0xb5d258474389a0acf1a81b08e8682e159c013b89b08e8682e300276743417024056adc0de8c23a1a0ace009dc0d84a53a1a18015b81b08e8602b35967703612d4e86870052584a43a1a00ad499dc0d847434065c013b9c2d4e868013002934381b08602e6a4cee1ac25d9d0d0e00a4c0cd0561704980000a1c0d84aa342d267728611d0e6507ad4ee06e5611d0d0f5b9dcb602c23a1a1c0143611d0d0050130028703611d0b83060040ce8682e15824d5a9dc0d8474340c1c014d9dc0ce8300930029303612a0e86869dc0d8474341700ce00adcee0674340498016a9dc0d84741830029f3b81b08e83069dc0d84743418024f4981b09507434065e933b81b08e8680e3d9a933b94308e8507
  | 6, 4 => 0x52677037a1b860c0081b09487434009a934381b08e8682a380276c23a17060056a4cee70b53a1a05cf659dc0d8474340f9e933b81b091874343d262b037a308e86870052606c22b0c05cd499cce206c23a1a1e934381b08e86826b80206c23a1a0b8266a4cee06c23a1a082e009dc0d84753a1a18013b81b08e8680c30018474341580a026a4d0e06c2401d0d0f5ba2cee06c23a1a1c015b9dc0d8474183002933b81a48dc686a4cee06c25dad07cf4981b09487434015e9303612d55074343d267703729d0dc487a4d0e5ac25a9d0d0e009dc0d847434175801499dc4d8468173002933b81b94e84d6ac4ee5103611d0d0e00a4cecd02e09015a9b3b81b08e868173d667703611d0d0127
  | 6, 5 => 0xa4cee06c4611d0d0f4981b08e8682b151e933b81b092474343d2606c2541d0d0587a4cee06ca3a1a0a0f6a9dc0d847434121e7703611d0d06027bd3e7703611d0d0487005267703729205cc009dc0d849b3a1a1a7738612d4e8682e3d6e7703611d0d0147a4c0d8474341589af499dc0d847034015e7703612ece868303d2606cf611d0d0567004ed9cc23a1a004c00a4c0d84742c121a933b96c0d1074343d6e8d03612fce86870052e77033a1a024d499dc3206c23a1a1ed74981b094874343802933b821d0d0126a4ced8474389a0a8e00a4cb584713400da9303611d0d0582838027703340b824026a4cee06c23a1a0a2f4996b096a7434159c01499db08602e02b002933b611c0d0056
  | 6, 6 => 0xa4cb606d4611d0d0f5b9dc0d847434121c014986b08e86801b00206c23a1a006006005268303611d0d0d6ba4cee06c2381a1e77037a308e868303d2676ce611d0d02e7b352676c24b1d0d0f499dc4e06e53a121e933881b08e868133d268713611d0d0487b2cee06c23a1a024f599dc0dcac23a1a1c014981b28e8682b352606f4611b8d0567accee06c23a1a060f3b81b89847434181c0149611d0d05802b56e770361220e8687add2677385a9d0d0e009dc0d8430170098013b81b08e0680135667703612ece8687adc0db8c23a1a0ace00adb08e8680280da933b96ad4e868243802933b89b94e84860052687035c1d0d0d4381b08e8682e121c0149819d8e8680934ee06e9611d0d05c7
  | 6, 7 => 0xa4d0e06c23a1a00ce00a6cee067434049a933b81b2584743438029303611a06a2e6adcee6d03611d0d0e0081b08d02e1380da7703612a8e86830380206c23a1a0b83560040d84743416004c00adcee4ac23a1a1ab74981b094874343d267710611d0d0487a4c0d84a8429d0d0f499dc0de86e34121e9313611d0d056243d6e77037a2d4e8687a4cee06c23a1a048f499dc0d70b63a1a1e933b81b28e86802bd26770373b08e86870052606c25a0f806d509dc0d847434121c013b81b095468173526872d81b0968687a4cee5ac2389a0acf4981b09507434049e933b81b0930743438029303611d8e8306a4cee06d1611d0d0f499dc0df8e53a121c01499db28e86802b52606c23a1a0b0057
  | 6, 8 => 0xa4cee50c23a14024f3b81b09507434171c0103611d0d06001b0029339611d0d0056a4cee1ac23a1a0ace009dc0d707434009ad7499dc0d9474343d268703611d0d0607a4cee6928611d0d0f499dc3a06c23a1a1c0149a1c4d847434355a933b96b08e2687a7cee06c25a9d0d0f3b81bf184aa3a1a1e93037d3095074343d267703611d0d0077005268674340480ad499db08e8681d8e9c014996c0d84a8343002b703612a0e8686a4c69847434158a0f499cc0d8474389a1eb7499db398474343d2606de611d0d0587004ee06ca3a1a004c00ac4ee06743404980149a1c0d84a0343526770361214e86870056e7903611d060d6ba4c0d847434161e933b9c40d7e74343d2606c2541a0ac3e7
  | 6, 9 => 0x5267708611a05cd5b96c0d847434159e06c25a9d0d05c2b3d2677035c1d0d02e7005267703441a05cc00a4cee70b53a0c180143819d0d01201352606d4611d0dc687a4c0d847434180acf5b9dce202c23a1a1ed53b81b08e8681f3802933b611a05c0560052626c23a1a0acc00a4d0d847418015801493a1a0ac1202b52606c23a1a0a02670052676fc611c8d0c00acc0d84743400da933b81ad4e86826bd96770372b08e8687a4cee5903611d0d0e00ae4ee06c23a0c1801589dc0d84741830029303611a0ac2e6b2cee06c23a1a060f499cc0d847434015c01499dad4e8682a35268703612f8e86879dce206c2551d0d0f4981b08e8682c115e9303611d0d056033d0e06c25a9d0d05c7
  | 6, 10 => 0xa4cee06e8611d0d0f499dca184bb3a141e7703611d0d06019bd267303611d0d02e7a4cee06fc441d0d0f499dcd606c23a1a1c013b81b08e8683234ee06c25d1d0d05c79dc0d6a743417090f5b9dc0d84923a1a1c014381b08e83001300206743415824026a4d0e06e9611d0d0e00a4b08e86813015801496124ce8682b3002933b671d0d01269dc0d847434180acf4981bd184a83a1a1eb7499dc0d84a834380292c23a15860056a4c0d84743415812e009dc0d84743417da933b612a12674343d6e9303611d0d0587a4cee06f45a9b8d0f49a1ce184b53a1a1c0149a1c0dca742434ee06ca611d0d05c7b2cee06f4611d0d0f4e9dc0d847434121c015b9dca184742830029303521d0d0126
  | 6, 11 => 0x9dc0d847b3a1a0b8f589dc0d847434121e933281b09507434380206c23a158600260050e06c2551d0d0d3b81b09407434171e933b90c0d8474343d2606e9611d0d05670000206c23a180acb4381b08e8682e049ed93b9540d8474343802933b729d090056a4cee7103441d0d0f499dbf184b83a1a1ed53b81b08e868093d3e7703611d0d0127a4ce206dc3a1a0acf499dc4d6a7434121eb7499dc0d7074343802933b818c05c126004ee06c2340b802c00a4cee067034049a9338612d4e8682b3d667703611d0d0567a4cee06c2509d0d0e00a4c0da8c2340b98013b89b08e8680135267703729d0e2487a4c0d8474340980ae00adc0d84a8341598013b3a1a0240501300277033a17060126
  | 6, 12 => 0xa4d0e06c23a1a0cae009dc0dca7424009a770369b08e8682e3d6e870380b08e8687a4ca206c23a1a04ce0081b0954743415980149819d0d0580934ee5b03611d0d0607a4cee70b53a1ccd0f499dc0d84b03a1a1c0103611a0b82e01b40d847434170ac1279dc0d84aa3a1a030f499dcaa06c25a1a1eb73b81b08e868093802b7033a1a024036a4cee70b53a1a090f499db092c7434049e933b89b08e868173dae9303611d0d02670052677033d9a018d499dca1e8c23a141e933b81b08e8680eb80276c23a0c00a026004ee06c2471d0d0d499dc0dca7424015e934381b098274343cee06c2551d0d0507a4cee06c23a1a08ef4d9dc0d8474399a1e9303612dce8682b380206c23a1a04c026
  | 6, 13 => 0x52676f4671d0d0d6a9dc0d8474340c1e933b81b08e8681c3d26870362b08e8687a4cee06c13a1a090f499dc0dca74240b9e933b81af96a74343d6e933b89b08e8687a4c0d847434194acf4f9dc0d84bb3a1a1eb70380b08e8682b380292c23a1a06a0560052606c23a16060c00a4c0ce86a34049a7703612a8e86802b802b73b61258e8686add0e06c23a1a0c0f499dc0d8492371a1ecd4981b094874343802b703611d060036a4c5606c23a1b8d0e009dcb5847134171a93037a30950682b3d2676c23a1c4d0657004ee06c23a1a0c2d6ba4cee06e53a121eb73b81bd1ca7434380276c2551d0d00569dc0d8474341808cf5b9dce206bf3a1a1e93036e3095074343d2606c2609d0d0567
  | 6, 14 => 0xa4d0e06c25c1d0d0f4981b08e8682c139e87037a308e8682e38027703611a05c006a4cee06c25a1d0a4f499dc0d849134121c0149611d0d05602b002931581b08d02e6a4cee06b83a1a02ee0081b08e8681a809ab7439c40d84743438029339819d0d0126b54ee06f4611d0d0f499dc0d84813a1a1c013b86b08e8682e352676c25a9d0d0527a4ced84bb4b1d0d0f5b81b08e86830159eb13b81b096a74343d267703611d0d03b70056e76c2340b80ad499db398474399a1e933b81ba98474343d967703612d0e8687a6cee06c25a9d0d0e00a4cee06ca3a0c18014994308e85001b52606c23a1acd0567adcee5503611d0d0e00a4d0e06883a1a18015b81b08d0561735aa770372b08e8687
  | 6, 15 => 0x5267703371a09ac00a4cee267434049a770377b08e8682e3d2677385a9d0d03e781bd1847434170ace00a54ee067434049a933b81a20e86802bd96772d81b08e8687b5d2686c25a9d0d0f5b9c40d847434159e9303611d0ac481f3802933b819a05c126a4cee06c23a1a098f5b9dc0dc4c23a1a1e933b81bd0dc68183d2606ca611d0d0567a4cede8c24b1d0d0e00a4d0e0674180498014381b08e86800b0027703611c8d00260052606c23a1a032c00a4ced107434015a933b81bd1766e34380277036ab08e8686add267703729d090f49a1c0d84ba3a1a1e934381ad4e868243d267703611d0d0337a4cee26e5611d090f4981b08e86810079e7703611d0d05c10bd26772d7a2d4e8687
  | 6, 16 => 0xb352677035c1d0d0e00a4cee26c23a0c1a9b3b81b08e868093802933b3a0c024056004ed84743401402c00a4b518474340158013b81b08d06017352677037e309683e7a4cee5503611b8d0f6ba4b096a7434159c014f81b08e86801b00293033a1a04c126005267703610c05cd499db08f6783a1a1e933b81b08e86812bd267703651d0d0487004ee06883a1a004c00a4c0ce8561804980103611d0d05600b002930361230e86869dc0e02c23a1a0c0f4981b518474389a1e932d81b095074343d268703611ece86870056e06c23b1d0d0d4981b09747434159e93035a9d0d056243d6a773881b08e8687a4d0e06c2501d0d0f4981b096aa43a1a1e9303611d0d058243d9a9303611d0d0587
  | 6, 17 => 0x4ee06741804804d499dc0dc2c23a1a1e933b612d4e8682a3d2677036122ce86870040da8c23a1a004d499dc4d8474340f5e77037e308e868303d92933b81ae0e8687a4cee06c23a1a064e00a6c0d84741800da933b81b08e85626bdae933b5a9d0d04870052606c23a0c04cd5ba1c0d847434141c014961258e86801b5267703611d0d04d7a4cee06cf611d0d0f499dc0d84b5381a1e933b81ae0e873343d267703611d0d0317a4d0e06c2491a090f4981b51847434015c0149a140d8474343526773881b09683e7a4c0d847b3a1a0acf499dc0d747434121e934381b4d8474343d267703611d0d0467ac4ee06c23a1a024f5b9dca1f8c23a1a1e930361280e8682b3dae933b81a20e8687
  | 6, 18 => 0xadcee06f4612d0d0f6a9dc0d84b43a1a1c015b9dce16a7434352606c2521d0d0127a4cee06ee612d0d0f52a4cee26c23a1a1eb73b81b08e86808bd26770b611d0d0487a4c0d84b53a1a0b0e00a4cb58471341598015ba1b08e86802b002930361260e86860052606c25a1d0b0d5b9dc0d84743402de773881b08e868303d967703611d0dc687adc0d847434158a0f499dc0d8ab53a1a1c0149611a05c0501b53e7703611d0d0567b5d2606d4611d0d0e00a4c0de86e3400da933b81bad84743438027703612a8d03e6a4cee06c23a1a02af036e308e8682e159c00c23a1a0b80501b526770368308e8687adcee06dc611d0d0f4981b4d847434159e933b81b09687426bcee06fb612a8e8687
  | 6, 19 => 0xa4cee06c2541a07ce00a4cee067434029a933b89b08e873343d62770372b08e8687ac4ee06c23a1a060e00a4c0ce8681a849a933b81b08e86825380206c2340b8060260056d8474341580ad499dc0dca74240f5e934381b097e74343cee06f45a9d0d05c7aa52606dc611d0d0f499dc4d847434121ecd499dc4d8474343d627703612ece8687005267703371a00cd499dc0d94b53a1a1c0149a1c0d84923430028703611d0d0006a6cee06c25d9d0d0f5ba4cee06883a1a1eb74381b08e86802bd6e7703611d0d03b7a4cee06d33a1a090f49a1c0dcac23a121e93036a308e868173d265b03612a0d0567adcee06c23a1a0a4e009dc0d547434049ab703612a0e8682b3d6a7703611d0d0507
  | 6, 20 => 0xa4c0d84743415842f499dca1847437141c013b611d0d00500352606c25f9d0d05670052606c2541a05cc00a4cee067434035ab73b81bb98474343d4a933b81b94e84870056e7703340b824c00a4cee067234049a933b89b08e868213802772d611c4d0026005267903610c05cd4d9dc0de8c23a1a1c01499d9e0e86809300206c2541d0d05c6a4cee4ac23a1a0c0f499dc0de86e34159c014986b08e8682b300206c23a1a0ac006a4cee70b53a1a060f3b81b0954a33a1a1eb703611d0d05602bd2606c23a1a0902670056a76c23a1a00ad499dc0d84743404decd4981b08e868133802b70361290e8686005967703611a05cc009dc0d84aa3a0c1ab73b81b08e86819bd2677385dad4e8687
  | 6, 21 => 0x45606c23a1a004c0081b08d05c17099a933b81b08e8602b3d5a933b81bd0dc687a4cee06c15d9d0d0f4981b08e8682c049e933b81afce86824380276c2340b84e056a4cee06ca641d0d0f499dc0dca7439921c015b9dc0d84301735267703611d0d0367a4cee10c23a1a042f3b81b08e86830141c01499d9d0d01202b002933b81b08d0226a4d1206c2401d0d0e00a4ced84b41f01580103611a0ac2e13b526771f81b08e86870050e06c23a1a0c0d499dc0de4c23a1a1c0149819d0d0560935267303612d4e8687add268703612d0d0f4396c0d847434171e933b81bd1cc6e343d6e872881b08e86870056e76ce611d0d0c00a4c0d84741a8c1ab74981b518474343d6a7703611d0d0057
  | 6, 22 => 0x56206c23a1a006d499dc0d707434049e9303611d0d468093d267703612ece0687004ed8474341800ad4981b0950933a1a1c013b81b09683e013002933b819d0d00f6adcee06c23a1a09ae00a4ced847418015a933881b095074343d2606f461290e86870053606c23a1a006d5a9dca206c23a1a1c01499dca1845017356e770361200e8687a4cee06c2591d0d0f499dc0d84b43a181c0103611d0d0602b3002b74981b0950686adcee06c23a1a08cf499dc0dca7424109eb73b96b096a7434380292c25424ce86860052606c23a1a068d659dce206c23a1a1c013b86b08e8680134ee06c23a1a0401f796c0d847434170acf499db3984bb3a1a1c013b8b40d84743435267703612d07c057
  | 6, 23 => 0xadcee6903611d0d0f499dc4d84923a1a1ed53b81b08e86e343d267713611d0d03e7a4cee06ee611b8d0f499dc51e8c23a1a1c01499c2d4e86801b52677037a1b8d04d7a4d0e06c2441d0d0e009dc0ce86809005a933b81b08f6681f3cee06c23a1a0c00579dc0dd8c23a1a0b8e00adcee06c2541a18014981b50e86809356e770370b08e8687a4cee06c23f9d0d0f3b81b08e85c2b0f9e9303612d4e868133d26770361280d03e7b5d267703612d07cf498ac0d8474340b9c015b81b08e8682c3002b303611d0d05669dcea06c23a1a0c0f499dc0de8c13a1a1e933b95c0d8474343cee06c2491d0d05c7a4cee06c7611d0d0f5b9dc0d847434151e933b81b08e868203cee06c2551d0d0487
  | 6, 24 => 0x56e87033a1a024d499dc0d84903a1a1ecb3b81b08e8682838029303340b824036add26770361248d0f5ba1c0d84bf3a1a1e06c23a1b8d05c2b3d267703611f0e8687a4cee06ca5d9d0d0f498e40d847434161c01033a1a0b81201b58a9303612a0e8687add262b03611d0d0f499dc0d6a7434085eb13b81b08e8682b3d6e7713611d0d04870000206c23a170b0b4981b08e8682c0d1c01498c40d847434352687037a2d4e8687004ee06c23a0c002c00a4c0d846817079acd499dc0d84723438027703611d0d05e6a4cee06e55a9d090e00adcee06b83a1a1a933981b08e868093d267713611d0d0447a4cee06c23a1a056e009dc0de8c2551a1a933b81b08ee74343d26770361278e8687
  | 6, 25 => 0x308e8680280c04c0081b08e85c1800dacb3b81b08e871343d267703729d09044781b71b0c23a1a0acf499dce16ab43a1a1c014981be184743434ee06c25aaa8e868700526772d389a024d499dca606c23a1a1c01499dc0ce8680bb526770377ad4e8687a4cee06f4612a0d0f4981bd16a7434159eb73b92b08e868303d267703611d0d02d7a4c0d84a83a1a0a0f499dc0d846e34135e933b9a40ce86e343d267703611d0d01a70050e06c2341705cd499dc4d847434049e93037a308e8682c3d9a933b81a20e8687a4cee06e5491d090f499dce16a7434159e933b81b09006e34380292ce611d0d0036a4c0db8743415890e00b54ee06c2340b9a933b81aed7074343d9a93036e1d0d0567
  | 6, 26 => 0x56a77033a1a024c00adcee26c23a1a180149612a0e86802b55a933b9c2d4e8687a6cee5b03611d0d0f499dc0d107434071c015b9d9d0d01202b52606c23a1a0ac197a4cee06f45d1d0d0f3b81b0954863a1a1e772a81b08e8682e3802933c611d060056a7cee06fc611d0d0f499dc4ce86e34121c0103611a0b8561730029b3b81b08602e6a4cee06c23a1acd0f5b9dc7e06c23a1a1e933b81bd17074343d2676c25a9d0d0657a4cee06c2571d0d0e00add0e06c23a0c1801659db08e86802b002b7033a1a0ac126adcee06c23a1a00ce00a4ced8496340b9a9303611d0d0260938029303610c05c0360052606c2381a006d5fa4cee06883a1a1e77033a1b8d05c243d6e06c25f9d0d0567
  | 6, 27 => 0xa4cee5d03441d0d0f49a1c0d84923a1a1c015a9dc0d84741830027903611d0600269dce18474389a0b8f4981b09187434159c015b9db08e83002b52673037a308e86870052598c23a1a0acd499dc0d84743414de933b84c0d8474343d6e7703612d0e8607ae4ee06c2401d0d0f439c40d847434171c015b81b08e856183002933b869d0d0126a4c0d84a83a1a00ae009dc0ce86809001801498ac0ce8680935ae933b7a2d4e8687a7cee7103611d0d0e00a4d0e50c23a141ab73b81b08e8602b3d267703611f8e8687adcee06bf3a1a090f499dc0d10843a1a1c013b611a0b82e02b00277037a1b8d05c6b2cee06c23a1a00af499dc0dc8c23a1a1c01499dcb5847118356e3503611d0d0567
  | 6, 28 => 0xadd0e06c23a1a090e0081b08ec7434171ab73b81ba58474343d569303611d0d0587a4c0dcac23a1a04cf4981b09247434159e7703612fce868303802933b831d0d00e6a4cee06c23d1d0d0f4981b08e86818099e932d81b094874343802933b611c4d05269dc0d84aa3a1a024f659dc0d8474340b9eb73b9c3096a7434380293035c1d0d0036b2cee5103611d0d0f6ba4c0d84a83a1a1c015b9dc0dca7424352677037e3d0dc6879c40d847434170ace009dc0d8474340cd801499dc3584741830027703611d060006a4cee06b5441d0d0e009dc0cd02e1384980149611a05c2602b0029303651d0d00360052606d7611d0d0c0081b09507434009801499dc0d683e0935267713612ece8687
  | 6, 29 => 0xa4ced84783a1a024e00accee067434049a933b81b08e868113d6e06c23a1a0ac487a4cee06ca3a1a0acf499dc0dd4b83a1a1e773381b095474343d267703611ece8687a4c0da8c25a9d0d0f499dc0d10823a1a1c013b94308e8500134ee06c23a1a0b8207a4cee06e55d9d090f499dc0d847d3a1a1e9b3b81b08e86e343da277037a308e86870040d84681709804d499dcb5847134121e933b81a491074343d26770361248d03d7b3526772d611c4d0e009dc0d84301709da933b81b298c7434380277033a1a0c01269dc0d847434180aae00a4cee0674340718014981b08ec6817352606ec611d0d0567a4cee06be3a1b8d0e00a4cee067418049a933b81b08e8680dbd2677137a308e8687
  | 6, 30 => 0x52626c23a1a006c00a6d0e06c23a0c1801599dc0d84741830029274340480a036a4cee06c23a1a02cf499dc35847434121e77036e308e8682e3d9a933b86b08e8687a4cee50c23a1405cf66a4c5606c23a1a1c014f81b08e8682b356e9303612a0e8687a4cee06ee611c4d0e00a4d0d84963a1a1a9303611d0d056093802b703611d0d03560052677033a1a082d5a9dc0d847434121e933b81b94e86810bd267703611d0d0437a4cee28c23a1a09af499dce16a74371a1c013b81b08e86018350e06c23a1a0b8507a4d0e06f4729d0d0f499dc0d847434021e933b81b08e8681bbd267703611c8d0127a4c0d84983a1a0acf499dc0d7ebb3a1a1c014981b08e85626b53e7703611d0d0507
  | 6, 31 => 0x52584741801406d03611d0e2682e159e8703611d0d05c02bcee06c23a1a0b83b7a4d0e06c23a1a0c6e00adc0d847434159801499dce16a6817352677037a1b8d05079dc0d847434170a4f03612a0e8682e159e933b96c0d84a8343d6e8703612d4e8687a7cee06c23a1a00af499dc0dd2c2371a1e93033a1b8d056243d6e7703612a0e8687004ee70b53a1a0b8c00a4d0d846817015a932d81b08e8682c3d9a933b81b09683e70050d8474341700ad4981b097a7434159c013b81b8584743434ee06c23a1a0b80b7a4cee06883a1a024e00a7ced847434015a930361214e8682b3d2677037a2fce8687005367703611a05cd499dc0de2c23a1a1e7703612ed5474343d2676c23a1a0903a7
  | 6, 32 => 0x50e06c2340b804d3b81b08e86830121c016a9dca184743435267703651d0d04d7adc0d84b53a1a0acf499dc0d84793a1a1c014981b94e84801b52677035aa48e86870052584682b0b80ad499dc0d8474340a5c01659dc0ce86809300293037a1b8d0566ac4ee06fc611d0d0f499dc9d84743418de933b89b08e8681dbd267703612ece4687a4cee06f3611d0d0e00adcee06883a1a1ab7499dca18474283801847434170ac0560053676c23a0c00ad499dc0d8480389a1e9b3b81bf18474343802b73b611d0d00560052606c2541a07cd5b9dc0d8ac23a1a1e77037a309547434380206743404806026a4cee06c23a1a4d0f499db398474371a1e93037d308e8682b3d267703612e4e8687
  | 6, 33 => 0xadcee06c25d1d0d0f499dc0d847434011eb73b81ad4e868243802933b67308d02e6005967703611d060d499dc0de8ed371a1c013b92b08e8683035263503612a0e8687add2606c2541a0acf6a9dc0d8474340b9e933b81aed1074343d667703611d0d0487a4cee06f4371a00af5b9dc0d84b83a1a1e9338611d0e2682b3d2584a8499d0d0567004ed84963a1a004d3b81bb9847434171c013b819a0b82e09300206c23a0c006026ad4ee06c25a9d0d0f589dce206c23a1a1c014981b0948681730029303541d0d0126a4cee06b83a1b4d0f54a4c0d84a83a1a1c01499dbd0dc6802b40d847434170ac057a6cee7103611d0d0f499dc4d847434159e9303611d0d0632b3802933c819d060126
  | 6, 34 => 0x52677283a14024d03611d0d05c2b0b9e772d612d4e8682e3d26770361248d03e7a4cee06f4441d0d0f6ba4cee06f4371a1e933b82c0d8474343d6e770361280e8687005267703611a048d5ba1c0d847434049e773a81b097e74343d2606f46e1d0d05670052606681709824c009dc7e06c23a1a1a933b954a18474343d267703612d5683e7004ed84681701404c009dc0d845c180b98013b81bd0dc6801300206c2551d0d00360056e8703612d0d0d499dc0dca74240ede93037a308e8682b38029303612a0e83069dc9606c23a1a0c0e00a4c0d8474301598015b9dc0ce8300935267703629d0dc6870056e06d4611d0d0c0081b08d05617009a933b81bc18474343d26732d81b08e8687
  | 6, 35 => 0x13b81b08e8682e135e933b9440de86e343d26772d611c4d01270052584763a1a00ac009dc0d847430159ab73b81afd7674343d5a9303611d0d0267a4cee06c23a1a02ef499c40d84a43a1a1c013b81b08e86830356e7703611ece8687
  | 7, 0 => 0x5268703612d0e8687add267703612ece8688a4cee06c23a1a0ac508005267703611d0d0487004ee06c23a1b8d05c70052606c23a1a00a03700526770361220e8687a4cee51037a308e86880052606dc611d0d05670000292c23a1a00a036005267703611d07c307b5d2677037a308e8688a4cee06c23a1a0904280052606c23a1c4d0037a4cee06e5611d0d02e8a4cee06c23a1a0602e8ab526773881b08e8688004ee06f4611d0d0027a4cee06c25d9d0d02e8a4cee06c23a1ccd0488b35267703611d0e6688a65267703611d0d0128a4cee5103612ece868800002b33b81b08e86860052677033a1b0d01270052677033a1a07c127005267703612d4e8307b5d26770372b08e86880052606c23a1a0a0037b5d267703611d0d0308b35267703611d0d0488ab52677037e308e8688
  | 7, 1 => 0xa4cee06c23a1a090448a4cee06c25a1d0d0058ab5267703611d0e2688a4cee7103611d0dc68800526872d81b08e8687a4cee06c2491d0d0488a4cee06c23a1a0903e8b35267703611d0d03e8a4cee06c23a1a0ac0580052606c23a1a05c0370052676c25a1d0d0057000027703611a0b82e6a4cee06fc611d0dc688005265103611d0d0037000029303612a0e868600002b73b819d0d012600002933c81b08e8306add2677037a308e8688a4cee06c25a9d0e66880055a934381b08e86870052676c23a1a0ac057005267703611d0601270056e7703612fce8687005ae9303611d0d003700002cb3b81b08e8686a4cee06c25a9d0d0488b35267703612d4e8688a4cee06c23a1c4d05680052677037a2d4e86870000206c23a1a006026add26770372b08e8688add267703611d0d0308
  | 7, 2 => 0xab5267703611d0d02e8a4cee06c23a1b8d0508a4cee06c25a9d0d03e80052677037a308e8307004ee5b03611d0d002700526770376308e86870052677033a1a0240e7a4cee06c23a1ccd012800526770a81b08e830700526770361248e8687a4cee06c23a1a09012800526773881b08d02e70052677037a1d0d0127a4cee06c23a1a0ac2e8005267703612ece8307004ee7103611d0d05c7b5d267703612d0e86880056e9303611d0d003700002933b94308e8506ab5267703611d0d00580052677037e308d02e7005265b03611d0d0567000029303611a05c266004ee06c25a1d0d0027004ee06fc611d0d05c7b5d267703611d0d0568005267703729d0d01270052677033a1a0601270055a933b611d0d00570052677035d9d0d0127004ee06c23a1a0ac02700002b73b81b08e8306
  | 7, 3 => 0xadd26772d81b08e8688000029303611a0ac2e6a4cee06f4611d0d04880000206c23a1a0b8566000029b3b81b08e8306004ee06c23a1c4d05c700002b73b81b08e8686a4cee06e5611d0e668800002933b61258e86860052677033a1b8d0487a4cee06c23a1ccd0308000029303611d060036a4cee06c23a1b8d0058005267703611a0a02e7a4cee06c25a9d0d01280052677033a1a0240b7b35267703611d0d0308004ee06c23a1a0b850700002934381b08d02e60052677037a394e86870052676c23a1b8d0057a4cee06c25d9d0d0488000028703611d0d05c6b35267703612ece868800002d53b81b08e8686000029f3b81b08e86860052606c23a1b8d0567005267703611d0d01270000293033a1a024036add267703612d0e8688add267703611d0d05680056e7703611d0d0487
  | 7, 4 => 0x526772881b08d02e7004ee06c23a1a0b82e7000029303611d8e868600526772d819d0d0127005ae933b81b08d02e70052606c23a1a0900370059a9303611d0d00370052677037a308e8687a4cee06e5612d4e8688005267103611d0d0567a4cee06c25a9d0d0308000027703611a05c0260055a933b819d0d0127a4cee06c25dad4e8688005267738611d0e2687005267703611d0ac307a4cee5103611d0dc688005267703611a05c05700526873881b08e8687004ee06c23a1a0b8057005267703611d0d06370052677035a1d0d01270056e7703612d4e8687b5d267703611d0dc68800002933b611a05c05600002933b81bd0dc686a4cee06c23a1b0d0128a4cee06c23a1a07c1280052677033a1a0ac1270000276c23a1a0b805600526772a81b08e8687004ee06c23a1b8d0027
  | 7, 5 => 0x5268703611d0d0057005267703611d0d03b7005267703611d0d05270052606c2541d0d056700002933b9c2d4e86860052677033a1b8d0127000029343611d0d0056005267703611d0d00b70052606c25a9d0d0037a4cee06c23a1a0601280052606c23a1a0ac507a4cee7103611d0d02e800002b13b81b08e8686a4cee06c25d9d0d01280052677036e308e86870056e933b81b08d02e7000029b3b81b08e8686b35267703612d0e8688a4cee06fc611d0d02e800526770361200e8307a4cee06c23a1a0ac488b35267703611d0d0568005268703611d0d0507004ee7103611d0d0027a4cee06c23a1a0903b800526772d81b08e83070056e7703611d0d01270052677287e308e8687005267703611d0d0207004ee06fc611d0d0027a4cee06f4612d4e8688a4cee06c25d9d0d03e8
  | 7, 6 => 0xa4cee06c23a1a0a02e8a4cee06e5612ece86880000206c23a1a0ac026004ee06c23a1c4d0027a4cee06c25d9d0d0308a4cee06c25aad0e868800526872881b08e8687005ae933b611d0e268700002933b67308e86860056e77037a308e868700526770377308e868700002933b819a05c126a4cee06c25a9d0d0568005ae934381b08e86870000277033a1a0b81260052606c23a1a0ac057005267703611a05c21700002930361290e8686004ee06c23a1a0a0027add26773881b08e8688005267703611d0dc307000028703611d0d00260056e770372b08e86870056e7703611d0d0307a4cee5b03611d0d0488b3526772d81b08e86880000292c23a1a0ac0560052606c23a1a07c0370056e7703612ece8687ab5267703611d0e6688add2677037e308e86880052606c23a1c4d0567
  | 7, 7 => 0x52677037a308dc687004ee5103611d0d002700526773881b08e8307a4cee06c23a1a0ac128a4cee06c23a1a05c058000029303611d0d0586add267703611d0d05080052677037e308e8307005267703611d0d054700002b703611d0d00360056e934381b08e8687a4cee06c23a1b8d0488b35267703611d0dc688005267703611d0d04d70052676c23a1a05c057005267738819d0d012700526770361200e86870052606c23a1a0ac2e700526772d612d4e8687a4cee06f4611d0d0308004ee06c23a1a00a027ab5267703612d4e86880052677037e1d0d0127a4cee06f4612ece868800002933b81b08602e600002933b81b08e0686a4cee06c23a1a0ac3e8005267703611a05c2370052606c23a1a024037005ae9303611d0d05670000276c23a1a00a026000027703611d0b8306
  | 7, 8 => 0x5529303611d0d0567005267703611d0d0067a4cee5b03611d0d0128a4cee06fc611d0d0488b352677037e308e8688a4cee06c25a9d0dc6880052677033a1a0a012700002933981b08e86860052677033a1a024107a4cee2703611d0d04880056e7703612d0e8687000029343819d0d01260052606f4611d0d0037ab5267703611d0d0128a4cee5103611d0d02e80056e7703611d0d0567add267703611d0d0058005267713611d0d0487004ee06c23a1ccd05c7005267703611a0902e7b5d267703611d0d02e80052606e5611d0d00370059a933b81b08d02e70052606c23a1a0600370056e933b611d0d005700002933b81ae0e8686004ee06c23a1a0b8487a4cee06c25a1d0d0128004ee06c23a1a05c0270056e9303611d0d056700526773481b08e868700002933b81b28e8686
  | 7, 9 => 0x5ae933b819d0d0127005267703611d060057a4cee5b03612ece8688004ee06c23a1a0b83e70000277033a1a02402600002933b611d06005600526770362b08e8307a4cee06f473308e8688a4cee06f4612d0e8688000029303611d0d0266ab5267703612ece8688005267703612f8e8687000029303611d0ac306005267703611d0e2307005267703612d4d02e70052677033a1a024057a4cee06f4611d0d05680056e772d81b08e8687004ee06c25a9d0d05c7005267703611d0d0607005263503611d0d056700002933b89b08e868600002933b3a1a024056a4cee7103611d0e6688005267703611d0a0307add26772881b08e868800002933b81b08d02e6a4cee06c25dad0e868800002934381b08e83060000293033a1a0ac126a4cee7103611d0d04880052677033a1c4d0127
  | 7, 10 => 0x5267706819d0d012700526770361304e8687005267703611a05c127a4cee7103611d0d03e8005267703611d0602e7a4cee06f4611d0d04d8000027703612a8e86860052606c23a1a0ac487004ee06c23a1a0b81270059a9303611d0d0567a4cee06c23a1c4d0488b35267703611d0e26880052606c25a1d0d0037a4cee06c23a1ccd0508a4cee06fc611d0d03e8005ae933b81b08e8307a4cee5b037a308e86880052677033d9d0d0127a4cee06c23a1a0a0488b35267703611d0d05080052677033a1a05c127000027703611d060026005268703611d0d048700526770374b08e86870059a934381b08e8687005267728819d0d0127005267738612d4e8687a4cee06c23a1b8d0128ab52677037a308e8688a4cee5b0372b08e868800002933b81b94e8486a4cee5b03611d0d0308
  | 7, 11 => 0xb3526772881b08e8688b5d267703611d0e668800002933b611d0d005600526770362b08e8687004ee06c25d9d0d05c7b5d267703611d0d0488004ee06c23a1ccd0027000029303611d0d05660056e7703611d0d0607005268703612d4e86870056e933b81b08e8307005267703612a0e8687004ee06c23a1a09002700002b73b81b08d02e600002933b81b08e4686a4cee06fc611d0d0128005265b03611d0d003700532933b819d0d0127a4cee06c23a1ccd0058a4cee06e5611d0dc688a4cee06c23a1b8d0308005267703611d0d06570056e770380b08e8687a4cee06c25d9d0dc688a4cee06c23a1a090058b35267703611d0d00580052676c23a1ccd00570056e933b819d0d0127000029303611d0d03560055a9303611d0d00370052676c23a1a0900570059a933b611d0d0057
  | 7, 12 => 0x4ee06c25a9d0d0027a4cee7103612ece8688add267703611d0d0488005ae933b612d4e86870052676c23a1a07c057a4cee06fc72b08e86880052606c23a1b8d003700002933b819d060126000027703611d0d0016a4cee06fc611d0d03080000293036a308e86860052606c23a1a0ac3e7005267703612e8e86870052677035a9d0d04870052677037a308d02e7a4cee5b03612d0e8688005267703612e0e8687004ee06f4611d0d05c70056e773881b08e8687a4cee5b03611d0d0568005267703611a05c26700526770365308e8687a4cee06c23a1a0a03e8a4cee5103611d0e668800526770372b08d02e7005267703611a0602e70052606c25a9d0d0567a4cee06c23a1a0902e8b35267703611d0d02e80056e77037e308e8687005267703612ecd02e700002933b81a20e8686
  | 7, 13 => 0x4ee06c23a1a024027005268703611d0d0307a4cee06c25d9d0d0508add267703612d4e86880052677033a1ccd012700002b703611d0d05660052677033a1a0901270059a933b819d0d0127a4cee06c23a1a02405800002933b96b08e268600536933b81b08e83070056e7703611d0d05070052676c23a1a024057a4cee06c23a1b8d056800002b74381b08e8686b5d267703611d0d03e800526770369b08e8687000029303611a05c0360052606c23a1a0ac127a4cee06c23a1c4d0128a4cee06c25a9d0d02e80000206c23a1a0b8036004ee06c23a1a07c027005267703611a05c207a4cee06fc7a308e8688a4cee06c23a1a0a0128005267703611ece8687a4cee06c23a1a07c05800526770361280e8687005268703611d0d0127ab526772d81b08e8688a4cee7103611d0d0308
  | 7, 14 => 0x2933b819d0d01260052677033a1a0240c7a4cee06c23d9d0d012800002933b81b09683e6a4cee06c23a1a05c1280052676c25d9d0d0057a4cee06f4611d0d0508005267703611d0d0217a4cee06e5611d0e2688005267703612fce8687a4cee06c23a1c4d0308a4cee5103611d0d01280052687037a308e8687005267703611d0e6307005267703612d0d02e7a4cee06c25d9d0e268800002933b86b08e8686000027703611d0d00060056e7703611d0d005700002931581b08e868600526770372b08e8487b5d267703611d0d0128005267703611d0903070059a933b81b08e83070056e773a81b08e8687005267703611a0ac2e7005267103611d0d003700002b53b81b08e8686ab5267703611d0dc68800526870372b08e8687004ee06c23a1a0b856700002b73b611d0d0056
  | 7, 15 => 0xa4cee06f476b08e8688a4cee06f4611d0d0058b5d267703612ece8688add267703611d0d0128004ee06e5611d0d0027004ee06c23a1a060027a4cee7103612d0e8688000027703611d0d060600526772d81b08d02e700002933b81b08e8306a95267703611d0d0488004ee06c25d9d0d0027a4cee0d03611d0d01280052676f4611d0d0057004ee5b03611d0d05c70056e772881b08e86870052677035a9d0d0127a4cee7103611d0d0568a4cee06fc612d0e8688a4cee06e5611d0d0058a4cee06c23a1a06005800526770377b08e86870052606f4611d0d05670055a933b81b08d02e7a4cee06c25d9d0d0058000027703611a05c276a4cee06c23a1a0903d80052676e5611d0d00570052676c23a1a060057
  | 8, 0 => 0xa4cee06c23a1a05cf499dca206c23a1a1ed7499dc0d84743438027703611d0d0026a4cee06c23a1a00ae00a4ced8474340158014981b08e8682b35267703611d0e2687a4cee06c23a1a0a0e00a4d0e06c23a1a1a933b9c40d8474343d2677037e308e8687005267703611a05cc009dc0d847434171a933b81b08e86e343d26772d81b08e8687ab5267703611d0d0f499dc0d84b43a1a1e933b81b08e8682b38029303611d0d0036a4cee06f4611d0d0f499dc0dcac23a1a1e933b81b08e868183d267703612ece86870056e7703611d0d0d499dc0d847434049e933b81b08e8681f3d267703612d4e8687005267703611d0d0d499dc0d8474399a1e933b81b08e868243d9a933b81b08e8687
  | 8, 1 => 0xa4cee06c23a0c1801499dc0ce86809356e933b81b08e8687
  | 9, 0 => 0x2933b81b08e8686
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0x788807920e1d16a90126834a
  | 3, 0 => 0xf528a595f21a2fb6f0e8bdfeebf52137e8b3ed6ae72a6de4e3d5fccce362ce17dfddd9c1de91c125da0830d2d7587a8ed68dbcf4d37e31c9d16f38fccfe6940dcd31c6c7ca7d07b7c6fedec7c1a4775fc0272786bfa36e22ba57e33cba1d7183b595a39cb2dd82a8ae8dea11a43d9f0a9f10c2dc9b3505eb99553ec797a346739760ed98907329768fab224d8f63fc488f4d80568e810ae48d9fc9aa8b9bbcb47f5a981e7eb7a88573cb52c56bdcca686615c62f65beeee66534adcc6496051d6091c405537158c7485f2233462b34973e550d7e38dfce20382efa592deb624226bb87281e3f4fd51736ddb5166eb4831455427b12a903d4112f11780b65cc2e
  | 3, 1 => 0xf8b95950
  | 4, 0 => 0x4eeaecae4e26f4b24d3b6a554d031f074cb0ac864b0d01884a10310c48faad904770f899472caa5c46af291e4668b67e462c4c5b4619d14945c2654a44a0dc1643bb93a3421e4693413adc22403267223f1026333e9321ab3e56a8e43d9e32d33ad08eac3a88e50839adca24399ed81837f53b1336c2865935d985e2348093d4345e10fb33e6206931bb6e502d368e212c95119829b43875290ab89e27bdcbcf25036c9f24eff3d5231e6541210af7d41c98500e18d0b25f17e806e016ee5377157c776b141ace9d136f54fe1205d3e9119b1079118e667710538f5d0f4eb3c10e35d2560dac0c550925e2870892457b06768e900669660d007b9aa20031ab97
  | 4, 1 => 0xa0f2c993a02f631b9f467fd79e8035b89c81a83b9c615e469c3089f39b35d89c9a3b600d98e6826797ed924194414e3f8f2219268e5b32a68da1c8f88b64951b8b3fd1f789a6f25f86fcadd38619a13083f52af08393f9c98341c36e82a8692a80a3281b7dc1e6087d982f807c9fe31b7c5926e67a62487b79f10224780cd97974b569887406842d73a6be0671ae2692700a37ba6edcae0b6d448b116cea4fc06beead036a03b65969dd63de662659fa6615c62f65d083846521fdfc61dc64b960b0ab426093aaab6052afc2604084155f4782c95d53ae865d2843825cf5fc5e5bd3ed745a66391c5940916755d07fdc54d94c5a5324708a5137dba14fe88c41
  | 4, 2 => 0xecdfc462ebb198a9eb7f75cfea64ed78e959d8dae7e358f8e03de0efdf543fa7dd59b351da925928d783a455d77c14a0d76a8441d4779f7bd3bd1250d35cdb63d331547ed143a84bd054fe6dcf6c19cfcf4ed3c1cedb0fc1cbce41a0cb87e2a6ca6dd074c889f961c7f9657dc3fbd342c34338a2c2be1609bff1868dbf38a4b9bad3fe0bb7f71849b7de3295b798811cb67fba5fb6571a6fb5ba7c96b528255fb4eaeefcb4cd6578b455f36fb17cbe92affef423af2ce8e4adf39b80adf1d017ad81392bad2b340fabe1a3c5aacf07e8aa72fefbaa3a508ea8e4d8eea8bed098a84d7931a73610c9a601ec21a3f4be02a30402dca1f246e2a1ba7ddaa1b7fe06
  | 4, 3 => 0xff3a3dbcfe61f890fe2bf791fc80f6fffb85014ffa1ebc63f8c101faf8b95950f7dfe997f7c9f7cff6b53fd3f4610646f3e53ac3f200b285f01eb1f0
  | 5, 0 => 0x204d04c3202e09d01fd9a0281fd7dcef1ebefb841e40e8a41e2a1dcf1e187a1e1d2c25d81c522e2a1a9359ea1a1812bd18159b9d17b1660e170e944916fcba3216f5e8df15a4bd8e154fa7b614eaffdb14b4d81c147c779a13e8fa2c139b135b139076081360a0ec134e63e6132ff7ef12b0ba6711ac728a11592d571149655d11327bba1049c07d0fc46f590f81d5250f5383f40f37ecf20e1fbeb10dd5a1940cef57960c0c4af30be513240b7ef6a70b3dcf3f0a81afaa0941eaa00933c204089b12ed089715ae0878ac4207f4f5f507b139d30760a55307541e2b069ebb7504d4d3e303cf0ad30399d3570333366502e5a43f01aca4370187e9d60012f8d7
  | 5, 1 => 0x4095bb02403bd3b13fdb77be3f949d3d3f3fad7e3f1717c83ef0ca0b3e8cdf903d8b2adf3ceb3a2d3af8b4fc3ac050cf3a489d323a159e9339b86ea2383d7ef93835bdef37346c9036f575da369535f0362f54dc35af3ea7355bf9743556ee8e35379f1d351f92a734c1db09349d82ad342923db339e055e339b979d32187f0d30c4570c30ab17632f89f26e2f6248402e4f68702de114672d039cd52c99e1cb2c5e35a82c095ccb2be5c0242b7ec5832a5679fa2a46a4922a3951e12a2f44e12a263c8e29a7bf772952bd412896a7ba280c8f9427f82747279e270426ec8a0a26cd4d7926220cde261ed4ef254df7e32472df7b22bdc30a21066e7120cf6c78
  | 5, 2 => 0x619a819761912e2561864b8c61524cff6143a0ae608502eb6012aa7a6010cca05f160ede5eaa7aba5d2014ec5bfbacc65b504fdf5b4185be5b14b2c15aa4a1485aa16a845a019bfa590a922958cebabb58490ce957eb614d562d57b855bc72da557794625573d7e0553044b254c72329547aba6153ba534851c0eb63515dfa92512c338350784a35506b4ed650607a374f1491e44ee549644e9b20754e7ca3244cfde5024cb0ac864ca753544c266c734af5c9a449e0670b49a66c69495d59de48fc191348a2022e4894a98747962ac7472e910246db6a6c46d7949946b31bd244d879af448ea58a44268f03429cda0c4280e34341e2d9d2415ec9aa4157076d
  | 5, 3 => 0x82b30c3f8232612081a5a1e780fe7e8680eda79d80807aad7fa39c807f333def7f32dcf07ee24efa7e4d369a7e2ab19a7b2677ee7a770f2c7a53b00979d38c6879bef17078bfd11578ab6c187824c44377a962cb7787698977428ed6769eef5d74e3717c74ca2f10742df80372d3286a72a0842172765234725e5e7071ff7b72718bad77714e8bc87100b11f70d5dc7f70be10197041d8b66f5d583f6f4c829d6f23fc056ee8ba886edd79826edcae0b6eac85f96e9cd3d26dc547526d190f436b60d35e6b02a21c6a5966fd6a2ee0206a196e396722db4666cd3ae666308ab2661a966265b4597b64a50a9562ef106a62721869623146ab6230b30162206b14
  | 5, 4 => 0x9dec01569dbdd5b59d1e28559d1aa0b69ce0fd3a9c10a84e9c0546ea9bd8e7c89b891dcf9b85d5539b684bcf9b35e5579a54b3a09a479e379a21bb4b99afeb2098597f679829804297e327c197cdea8b976e74a3974e44079734e331971232019573cfcd956cb0df9462a49094287c19939eb61891302e55910de55290626adb8f755e598f2c32ca8e303d1a8e06238e8d6425108d1ea2ec8c7c25a08c5c0fd08c427ed98bfa095d8b64951b8b2dcf4b8ad8f09a899ee933899814d088e5cbc388bb5aef8877a6738852e45d87ee30f7878db95c8739d76c8624555a859d4db4855f662d852ce77f8472cd0384466eda841398bd83c42143831c8e9282f7b11e
  | 5, 5 => 0xbd84ac98bd0db79ebd09491ebcb5301cbc949209bbcc2fa5bb4c6b3ebb03a7c5ba921ae9ba8f31e3ba69079ab9f7c1bab9d8ca2cb979397eb9451d38b86e61ecb840cc47b7de8ea2b575f618b3891dfab387020ab32937e4b28871d9b243a708b0e1f8b5b02a739eafd1a497afcc54eaafc29b17afa86e81af438bd9aecebe03ae5b8c51adb2af33ad6a872aacb88aabac7c95d2ac0c4a57ab7bee2aab41cccfaab0972aaa8165b6a958fc60a6fda197a66d7306a572ddc0a562238ba5014aa3a4d8451ea465f718a42007f8a3dcd1dfa322faf6a30680a9a2fecb28a29e05bba200f9d9a1f3b265a180be33a1665afda1545be7a073098e9f79306a9e231a71
  | 5, 6 => 0xda0c7d18d913f249d8bdfc29d89b35d2d8657c03d84b8abfd81c189bd7c177a1d72ea2b0d666cf6ed5fb2088d4ea41d7d4e4a33bd4546fd0d446f226d43b307ad4378cccd37aaab9d2b58defd2372658d230619ed21a5c26d1d09068d1cfde44d1637110d1205f11d0b022f2d05cb487d0075c3bcf80babacf727e86cf6d046acf301d45cd0d4f6bccf1fe5ecc9f2c70cbc59b24cb63eeebcaa0668bc964efa8c83d5f92c810f056c7f54ca8c79ceeedc7946d24c7602ab4c71d4e7fc7094cc6c6fd5094c6e0439dc636b780c5dc7515c44952a7c351004fc0f94939c0e8faf8c0df8d52c0c3386fbf1e024bbee0cc68be82d257be46ae1ebe16faf7bd944d54
  | 5, 7 => 0xf33ee676f319549df2dcf983f2b4f87ef1e156c6f1211994f0276acbef991f47ef8dfa2def2d2bd2ef00913deedbe2f7eedbd297ee815d2bee4e6b93edc53908ed961bebed335196ed1174e7ed0a0d86ec83f2b9ebcdea8beb700cd1eb4b552ceb3f06d3eb23231aeb14a7bfeae74694ea9cbad4ea2875d7e9db7ebae94cd14de93ea5ede8ddcb37e8239eace81680ffe6e800ade6bb4e60e66b2ae5e6062736e5098217e4bf3810e44fa518e439c5d9e3d83e0be3b4a0a3e3970a78e31a43d9e2e8a621e21fe7a6e20fbc02e1424f5ce0898debe05f273ee010b320dfa473aedf5be851de94e706dd7c059bdd50262add30128fdcbb6cd7dba5e95bda80211a
  | 5, 8 => 0xffefc6dcffe3c41aff6b98b6fe88058cfe82ed37fd355078fce83327fb83210ffaeabea4fac2b9f6fa79543bfa084509f99967c9f9651829f956f268f93904fff92fcf39f7e6d2caf6ee75b4f5e99a18f56d0636f4eaa2f0f45fe521f431b32ef4230835f3e53ac3
  | 6, 0 => 0xf9b39410f2799120f1ce9bb0ea775eb0ea395c40ea342c10e9c43d50e8ebca10cd688080cd45b740c2453b50c1299360bb7a51b0b28a3500b1bb9290afadf380ae0d2040ab31dd70a4c21a40a2e689409a74585099c6b23098a5b820961f82508ea5ae10891f744085b698b07a7b056078e146e077bf96607754155073bd2830738774f06e2680706d2481d06837bb30672c346062de9eb06261fbf05f58eec0596b852057faa15054541d10517d75505179d8c041777b00407656603ea51f6036e15af034e275f0346b33702ff887a02ed148102a8ee18028716860216190b020cab6501f6b7150187e9d60175341e01713eec00b2f91400753cb90062f854
  | 6, 1 => 0x1d226c2f1d1c72e01cec99241c6095f81c4a24fe1c17c29a1bf6dfcb1bafd34b1b8218411b7f7a681b6d8a2d1b5485e41b416e7f1b1eb9f81a554e531a11eb5719fdcffa19f3f54a19aef04819aac43e1974f85219727abd196e03a81929d56418b37e5818a671f21819388317f93be717f111511791b26a178522f7170ab6ab17024bf616665a5516642d89162fd0bc161ee11d15b5a2851539c7a013fbc25f13deea421360a0ec12f8fe4d12b530be129a7fee126ae070125e5f71124d7d241235289c1229db8111eebb1311cee02f11ac728a11abe686119e9f12118bf15a117a180d1154227110ca2b3810a39ce1109bf9231083a045104de2620fbd8ce6
  | 6, 2 => 0x2b5b83632b5593ea2b028c7a2af04f742ae9c8062ace910e2acbc72d2aae94722a9004e829a7bc442999fa43298276322937c063292a1f9a2904173c28fa5a1e28c7c32728a4873728383083281a43cd27cf205d27ba632c27912b562761aac5274c7df22731a88e271c0b3226f10ae4266decda262f8394257ff340256281eb2532f3b42468cb872415c43423d6319a23aa37b32358c04c2356d48d22bf08a22294559a226f6d6f21f7f0ad21dbb0cb216b40342114d9e62109083220eebffe2049495f2029f6de201c0d941ff4e9e61fa1c28c1f49b5f01f0290e11ef2a86b1eefb3de1ed40e671e965aca1e7e17261e216ae91e0a579e1df7bc401d26f51e
  | 6, 3 => 0x3ab329813a6c5f933a44acab3a4189963a21ad3a3927dc3338bd1ded3897c7f0387fe17a385381a3380d5f563805b25f37eef05137e84c3f37e310a337dc3dec37891c1a375d6e48372e88b73716ff5f368588b835e1a42d35a41c7b34c167c634b1ec6333f419b833e8ae0533ce9cd133ca83d233992bd23366eb083360cbe332fa1a9532d1661f322534ab32162b2b31c0c04b31719500314e21ce310470ad30ff8bf630f1051530bb184030a340ed30a15c2230a14965307b4d623077f22e3015f42830021cf82f992e342f7ad6cb2f121dfc2e66a6862e4935312e39fb092e31111e2dcf7e3e2d9fdda52d2967662c6882b92c601cc92c59012f2c38e4fa
  | 6, 4 => 0x48d3fdd1482131e347c1ab5c47b750e147ac7c42479476a84746f46746d109d746abb2f7469de6d846993cec467e4f2b462c140345d5dcc345a010d74589a64e4539d97c451dc13544c9d951441bb069441b84fb440c5df043b0e2824392b18543905b2c4382bc2e43200f2942f013d042d9c24a427a60f141f2f9374081dba6404bb28c402baec53fe7dd683fbb1e7f3fa578803f7aa35b3f75fe1d3f6be3413f56e4533f1979543eec444d3ee7f9ff3ed0534f3ead43653e8e75983e6fd2953e6041213db369d33d837f6f3d2ca1813d02cab43c8e08903c6c56f63c4f86d83c4d9e4e3c3b46e03c0fde5d3bdcb84f3bc12a943ba841493b609a5d3b481a77
  | 6, 5 => 0x56e5e11356663b0d562ecb1e55fc5fbf55fa05fe55b4eadf55b481e755785fd9557794625573647d5557fd8b55115bc754e2221154925e5253e1d8c253c1dc2653985c6453752991531f372a5317f75f5315ca9352fa860a52d97522529e050a52768370526e665451fe64ef51e445d851ce66ff51c93e16517261c3516e35b9516c30bb515eb877510834fb50de7f4b50b5a32c50650b05504d3dce4f67198a4f32056d4f0558974ebc90094e86c41d4e3890234e06c9504dfcaf554d7914004d68213d4d512a354d3d56b44d15ac794cd6d2d14cab5ed84c3f6e3b4c2475494c0a0b1c4b99a56c4ae5ee6b4a7a0e6449fe6c9f49b769c549843a55491a1c60
  | 6, 6 => 0x66d6247d66d0d7cc66b8c549669c1932668016006634bc9365c1fc7465a2f8be6597f57c64d4e21164c597f164c2e07564a6cdf564106e9d63ed110963790fa0636eaf5e633325c763175c6062dd1dff626d04c9623983f261edc6ca618edf84618a1e8561206edc60481b0a6025735a5f8dc73d5f63667a5f3816555f0fbbef5e5825c65df80f0d5dcd85185d85c83b5d84f1785d39d5b45d3132535d252eb35d234fb25d204c115d1447115cb334335c9f59225bee75f05be4add35b67825d5a49cf335a4087d75a3b12755a15dc6559c9910459a8c30958ea7b5858e7fd6558db5d6c58d8f97657cfec3957a8505857a05b6a5770d43f5740a15d56ed7c96
  | 6, 7 => 0x7721b72176afb5c8762870e176147b11761044b0760c411675f570d075d5798474f4699174cb237174a109e57416534a7406015c73f5b97a73ea92fd73b98943739d9854736de0e2736bb41673605a6672468cd6722dd321720e99de71be03a6719ca2dc7166c4b37131b09670f905607067a3477047d0557026af7a701035d66fa6be9a6edab4d06ed074fa6ec7c8356e91aea26e32f2396e1408646e0a61466dcaae4a6da993bb6d8b53bb6d53229e6d3ee93f6d3b6a196d2d100f6bd2e2586b538dc26aae7f146a87f9ea6a838aac6a811b486a7d88ac6a23b172695ea12f68b9129d68748ac968427ea3682ffc74680e7057680265c567957da2675c2d09
  | 6, 8 => 0x8680018486780997865e4b0a86171e0285d6707985d5798585a2a15c852c881a84f6efe584a30ba083b90eac83a49358831469118259e1c9823753ee822f59b581f1f37081473914813068e08126f7ca80dd686780b75ae280855f3f806ccb9180255bf28016ee7a7fcd30417f7e97a27f7982c17f40ccab7ef465be7e3ce6367e2934347e25516a7daa9b747d994e3e7d9721727cefbd337c997a727c404cac7c3c3d877c3439477bb8a83d7b9ecd6f7b8beeec7b7589457b42bca67b29e3547b1486677aadb0987aab83cc7a1de6fb79c994c179c2a7447928371a78e58c3c78cfc4d978a694697871804c78618aa377b496087766cf6a775c2680772e7253
  | 6, 9 => 0x943fb3c99435804193b42a7492f3d708926881cb925ae49492501006922612dc9216d48191cf23a391bf19f291a25d9e910a1e0190daa9f590acf5c8908c88ac8fdceff58f4ba2318f266bc78f1db1b88ebda15f8eb91a368e9ea27a8e8656c98e7d5a088e242a4c8e131dff8dc4d3af8dc490a78dbd77798d6df5c18d3018b18d2490068c9f1dcf8c959eb08c5858418c3d96018c38b8ad8bec38d48ba969d68b7de55d8b78fed18ad704cb8aafc0738a7513f889d0ed7789cf204189ac68c68999b17f896e01d6893f5f968938ec1288fed04888f2600a888bb03d880e5fd98805976887f730d087959df08781398c8728aa70870cfff786ff43cd86f0c872
  | 6, 10 => 0xa1726b6ba14e5e40a12d0140a0a8b17ba0a6639fa06f6e34a06f43b9a05ad01c9fe2ff909fadd4929f8ebb099f0ce6cb9ea776a59e9dae4f9e97aa299e37b6179e2904cb9db87ca19d6f32769cfb868b9cef63f59c7929fb9bac0c839b9fd5a89b4251799aa781df9a5cf1479a552cf399efd7aa99d08036997b04489974d96299662a599956bf3099491f1498fee9a8989c82d99863d15b985d9068983262cb98191f679811ab3f974cda2c974b4fbd97310bec9707abf196fc39d696f2c13396dc646d9672a3df966c8aee965d816e964c15f195e1c38d95de723095c9c19c95ad3bb3959ca214959c0d6f9590e00a9549c5439533131b94fbd17d94701cd2
  | 6, 11 => 0xadaf21a3ad0e9c6dacece566aca555d3ac8b5d98ab80ac22ab53e2feab490bf2ab40a1a6ab2f2591aaf9e617aae26f00aacd1c22aac0d768aa87c152aa7ad5b4aa6c85b0a9ebe6a6a9eb8079a9c8efe3a9c78fb6a9af18f1a9a7f5fda9651778a94527afa8f06e31a8ef2772a8cb7849a8abf1dfa84ff959a81251e7a7e86ba6a7704ed8a76a3015a74eaa7ea74bc7d6a71ad151a6ce1e58a69f2fe7a6916affa63225d2a60d45cba5d228a8a5b568bea5a1678ba52b63dba4f41bada4837e84a47733a0a4733661a42f33aba4046922a38163bfa346844aa329e903a30680a9a2bf43e2a27f6b12a23edbdaa1e951f1a1e75195a1ca55cca1b2aaaea1801a50
  | 6, 12 => 0xbca769bbbca33db1bc9e0633bc47a817bc461425bc1a5bf4bc0de703bc0a2a83bbfca096bb67d0e0bb04240abafa04aebae5601cbae1d87dbadf308abad6f786baa0b6b6ba5ff302ba436a9dba1c0538ba1bcd9eb9edf1a9b9cc7eb1b9c31740b908468bb8d426d3b8b14bb4b8ae1bf8b8a705c0b88a41e3b87d3600b8795193b86f08eab7df983cb74df920b6d763b5b5dd2038b5c1e60fb5be40d7b5623950b55030f3b53e5892b52da20fb517e99bb516ff3ab4f84347b4f092adb4dd7612b4b67666b485bdf2b448bea2b3a208c7b2a4c133b26942eeb20eeb3fb1c6540db0f612f0b0a2b7deb0915e7fb04dfdf9af02191caeb40c2cae308493ae16de20
  | 6, 13 => 0xcaf107eecacb2372cabadb74ca991611ca882d2bca5f3b3bca1011e8c9ee6efcc90ea8cac90129a8c8dc4b26c876027ec873cee0c751736dc7247442c6f02cb3c6e57767c6e12333c623bc44c614eb89c59feb16c54a0530c52fcd5dc473535bc4720fd6c46698a5c4473afac3fa3b6ec392b9d1c38cabcdc3723c38c356532ec3453fd2c3267972c31dd9b8c30a346fc2deb8d6c2a75462c29a7646c287e116c28746abc1fe2d91c1d49009c1b262cbc1736c31c171bf0cc15b9d54c154a8aac12795c6c0fe52a8c0c74092c0a0ac9cc04f002ebfe4a48cbfcb1c22bfaed8a0beed5ea6bee8f0f8bedd0950be4cff57be2f8e02be1cc437bd2e9ae8bd01b5c5
  | 6, 14 => 0xda3a75b7d9e8b93dd9dc6dc2d9d9cccdd9b43af4d9abffd1d9674b92d91cf544d8d4745cd8af77c7d85c25d2d831c40dd6faa1b2d6dfddc1d6b5a818d671917fd6602a0bd62794c3d624bde5d60fa0ffd5f9e096d5686fddd4e16b5ed4b2d570d47ed2d3d446e716d43fa631d40c9701d3be91efd3a549ead3792f3dd34b0226d299fd17d295e48bd272c548d26eff70d2575d97d20af328d205b295d1eedc85d1d149a2d1cc085ad18c75a3d11c5d95d0fbb35ad0ee7ceecfd3da91cf60fc2ccf49444acf2ceccdcf202390cead23fece914323ce7c8614ce65c855ce56bed5ce128a4acdf2d43bcd7976c5cc33f71fcc249eaecc048cfecb5080c0cb00f794
  | 6, 15 => 0xe8ce5636e8afde44e864c22ce84c767be8235cc4e822d02de8058008e7a830f1e78ab059e7341573e6bc6d01e6bbbbf4e6b339d5e6a09278e66e15c7e6658f13e65bbe62e646e623e5a38b96e54dc0c0e49d247de4838131e3fb8a4be3970d29e3041321e2eb9c26e2e51efde2df9beae2530495e23c4544e20eb945e1fe7929e1e4bdc0e1aa922de15e54dfe158ba94e147a570e11b20e0e0eeca22e0ed6cb3e098d358e020fc44dffffe80dfa920cddf7cfb05df3eda7bdeea4864ded1a83ede2d0453dd7033ffdd642065dc89f692dc7113a4dc68238bdc287112dc20017bdc0de5e5db7deabadb641de1db4fe720daf114b3da959158da80211ada6e7924
  | 6, 16 => 0xf5a0f9d8f591a6cbf56be5bbf55fb902f4d8bbe3f4c506e1f45fe521f45d5865f445bd62f42ef98ef417190cf413ad6af3ecf1a2f3e0f3bff3c7a80af347d4e9f250fb1df223b01af1df3f19f1b5097cf191f2dcf15791b1f100c162f0b5ddd7f073bfbff04702a4f02553f3efa491e2ef88aa64ef650195ef632c7aef4a66eaef2d9969eeddc99deec2233bee8aa307edfb8baaedf1bb87edde67deed9d0c16ed86b5d9ed636f09ed632041ed39b64ded2b12cceca5e81bec8f9a9fec62ed0bec412e8cec3c9aeaec00b9a1ebdcf433ebd5ff89eba2e921eb5c2b7feb0e6dd3eb06c637ead64e57ea58c3d7ea3f6ddae9fb4e7de9c25c85e984a444e915bc06
  | 6, 17 => 0xfff84584ffa37c1bff3adc77fec0fd10feb081f4fe985d75fe8a26d8fe425febfe366731fd26ccfdfd1fc161fd0d76abfd0054fffcf008b5fcdf7d4dfc61239efc346708fbf15d82fbeecb2dfbe4646ffbad44cbfb985e60fb175df1fb117ae4fa7f073ff9b63307f99d33caf95906c5f954dabbf90c0739f8f27f71f8c5d22df88944bdf84758e1f82b7979f82782d0f7f413aef7a81607f76a9751f6fe84fcf66d691ff5f4e928f5c57be1
  | 7, 0 => 0x1ff8eaa61e5ac8c61e55eda31d95419e1cde96101cb9891a1c5042801c228e531b1493a51af012ed1a932b171a5336a61968c2b9194ada491929d56418a671f217be5e7717be3d9c1780d5fe17579636174cf5f616e385cb15f94f1715dbc53615d717ce14a7557f1479a152141fe00713d971cf12b3656711db816611502c291067bdbb0f74330a0ecfd2f40ece9a020eb5da290d944fd00b780aae0ab11eaf0a2e450109ccb221099ae9f50742099c06f7c6d9069f9c3206739b1d05e845e0043752820419a9cd040c4cc1035f1721033162f402f0c35e0267141d025cb0ca022acfee02254e5301f1fcf4015f4d66014f8f1f00d3f8290057e275000ad39d
  | 7, 1 => 0x43954a814392b18542f5eed341e8efdf41e1fb3541a77796411a697f3fecb31c3f7643833f65af193f615ddf3eda51e23ea8905d3e012c293dba9d333d5a29cd3c5a29333c576a833c52e1cf3c454eed3ae0f2ae3aabe4413aa920293a7e30143917946e38f797d237f5550837e1e1b63764b640371e722c33d83d0b32d1661f32a6645e3263cfac3072015d304096482ff0b6b22d0430532c936f952c725ed52c110c782b028c7a2998de5629329e1b28cafaa6287056c227f68bb62788dc7526a23e2c2657f93625816e38254aa14125061f36241e65c6238572712379de5d235c5d90235c090b22e83e70225ce933218303922080f0142033a93c201c0d94
  | 7, 2 => 0x6a9bd65d6a838aac69c1c48a696b29a46892d2936878f6cd66d438ae65ce215a65b1694a659b25146596e56264d755c664af3e6d63bf2bf56325de536309964062e0572062286f3660aad6e15f82567c5f0fee425ee23a155e5715ac5c9aa8405c3a874c5c17a32d5be4add35b3e008e5a68d83e586e295b5717adb05676901f55fc775355f7ee5154ccf8bc54a2078b528d6240518faa6d5161f640513ef2335134f17a50c8575450a99c3d4f6502714f1b07b14ecda31e4cbf415c4c5a95b74a5f1ad64a45ecda4988879e489c2b34485ac5cc482b2f3646f324fc46f005c3467e4f2b46314f9f45690bcf45638a3444e4fa1544d48d85440ba43a43c7a5f4
  | 7, 3 => 0x896f8b808964817888c194bb882335f685eaa48585a529e0850dca1d849515d6844d2d3c83db79ea835f7fc382a3eafa827636cd822f59b5822306d6814bf9198080b2677f3769307f271ce67ef835917dadf6ff7d67babb7d1f7a347d1c3c727b8beeec7b6e7d977ada9a207abb34437aa2f2217a231b7979e6595079e22d4679a5e3d47739803c76fabbaa76b9436176ae2aff7677e240765260d6761a058175ed0b8d7541be50745ac44b7416534a7331ad1f72e34bc3726c91a471dba61371d07120718e13ed7169364e703f3c0f6fee926f6fbaebf46f5f021a6ed3acdd6eccfbb86e9f478b6e1408646d5a564b6cf7b3be6c1f7c5d6c12bd2a6ae6f275
  | 7, 4 => 0xaaa6bd3ea9d4e37aa8f34957a86231afa77e5d6fa60d45cba5d5264fa56a93dba4c67b94a412c4fca36c497da3277cd8a321a825a2e02fdca2630654a25f47d8a1804673a118cb35a0b944ae9fa34c499f5387119f23ad559e97aa299e506dc59d9022c99d0915479c8a4ad79c7c71029be1d86f9bac0c839b76ed469b6a943a9b3d31509aea928997e0436c974a6e61971cba3496c5a9d7961a872795c71a2b94fa8d8494a247a494a1f2e0946c3ccd9400029e9259439291a12efe915bbdbf91528ace90daa9f58f7106508e4147778e3219eb8e1d46688e13934a8d91f12b8d8aed1f8c9febc18c9785d18b696b178b09ba1c8a9f4f7989ac55868972e6b4
  | 7, 5 => 0xc8131251c7ab31eac70ba1b6c6d3823ac6bdd370c4d1b16bc482d21bc4200410c3a61866c2b8efd7c2988ce0c262c2f6c1a9519cc08d16f4c085a2ccc05db615bfd70f83bfb2877dbf63bc84bf3186f5bea631b8be8f8ecebdbd3143bcca3899bc8a3c05bc5c87d8bb9c1ed5bb22f13ebacedc21ba500fa9b8c29e56b894ea29b890f4c8b8075541b7548f2bb7419924b730a697b656ae86b6316f06b5d700b0b5aacd85b5a94c83b5958867b567d43ab360372eb31efbd3b3151a3fb21c58e0b13d53e9b0a8fdb7b0457b54b017c727afbb0af5aef3f911ae9730faae6ff92bae697ccdae15d251abd10e74abb732aeabb6540fab5a97b3ab1d5773aacf4276
  | 7, 6 => 0xeabc9950ea9977b8ea6bc8f3e96fa448e93422f4e822d02de65aa275e62cee48e59d83b9e4709823e45e7a81e2914ad1e1d5e60ae12e429ae0e30077e09c5d49e0049949df4b5b42deea4864dea8d01bde07bdffdda1999cdd73fd7ad9db85b3d9bac692d958c308d91cf544d854e7e3d7ebff10d7aa78aed78d60f4d7793404d5cb1079d59d3ae5d54de56bd52bd299d48d4a34d3d80a5cd3adfec5d3a549ead3a31d1ed34cb51fd2fbb8dfd1a1ac8ed19e2dbbd169199ed0b19fa8d09d8879cfde27a2cf07de02cdc2bcc3cd575358ccbe6003ccb12295cc102732cb1a46fdcacee372ca438e35c9f8bf8dc9e5ff22c9b84af5c9963ddec8679516c839cecd
  | 7, 7 => 0xffd2a975fefa9436fef7ff0afe612d1ffe36ed97fdab985afd477a07fd26ccfdfc88ac8dfc194177fbe3a55afbcf9f3bfbcf30a9fb32f687fadeeae7fa8c95fbfa7c6152fa0144e6f91afb22f917d800f88c82c3f85f8512f84758e1f701acb3f6b089a4f666cbc8f5806632f5503a51f4c4e514f4a3a5d5f4333521f3e73998f3c4784df2f946d6f2e8ebf5f2b5d385f25dc3abf2232462f1f682faf197cf25f1540e32f107892bf0a9be96f011d438efbbd606ef642440ef551ac0eed60b82ee97b3d1ee5b9354ede4f91fedd03e17eda289eaed38c431eccb9f17ec810111ebb9375feb645036eb24ccf5eb21dd71eb0e6dd3
  | 8, 0 => 0xfc194177f4a3a5d5e396e8cbd82f0282d689c9ded31ab4cbcff254fccad33f65c70ba1b6c4200410c3de8bc7be8e7eb4bce0345aa9bff0a6a59371c19c8a4ad79ae0893190ecee5a7d15ff18778eff3e709f26c36d58f1a25fd8adcd513ef2334b5c35fd4ad0e0c048f4e7a1411a697f37e1e1b62a9945e022f058df1d179d6211a81a810ece9a020ea0e5d5
  | 9, 0 => 0x1d179d62
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xdd30d73eca6dd0749462a4906edcae0b57bae9cb119b1079
  | 4, 0 => 0x4dd4d10c4cba70904be0abcc49e0670b4796dccd4634b3e145f9db4b4487c65443bd2b8b42f728204199b0c03d9b92223b2992f539cad71b3951615237c6d7a836df23dc3568f892355bf9742f6248402f1af4112edf8be82d9a90662d3927c729f4132b284eda8728466d132780e4aa255e16d024dfc574247c4fda22c4762522bf1f291df559d51cd08f231ca94b661afb08bd1a554e531a1812bd193095d619256fbd18159b9d170a1f9116fcba32164e0b9b16100d8315a39c70147d73f9130d569b11d36e791181710e11592d57113cc7cd1042711e0d2d4dfd0c6cddb50b1bd77c0acac24209f1baac0933c2040837f5880612881f02e5a43f0187e9d6
  | 4, 1 => 0x9b337f849ab9f84a9a24a763992a6ba6984ee707955b1c249531ce8b9462a49093dea35b92cb22a99122346590f7a4569061e4738fe4ccdd8f8da3e78f0c30ac8df0675b8d49b09f8b9dfdcc8a3ca05988793c8386735c0f8570617183a9526b830915a4823805bb821ef0ec8006feaf7fc662d77f74f5597f679c957ee3bc047e91469f7ce08e637c5e56897c0f71277bf3311f7b0c245477cb988b769eef5d72d3286a6f97ebde6e40ed066d3bc7406c8c12286bc7c3676bbbc1db661a9662636d2b2a630afabd6065f67e6050b6085f2c6d335ae1eff95ad6ac0858247bd05577946253d5747c53b18ddc512a11ab50607a374f7a09b04f2d537f4ed78d36
  | 4, 2 => 0xf598c56ef521e848f43a1ebef3754aa3f2678705eff3a589ee52b576edfa1d94ec64999be911248ae7ea2df1e6e800ade4a3f8d0e396aab5e31a43d9e2b1ff03e20fbc02e11215cde05f273edeeb977dddd028a3dd56017edc1680e3dab50356dab088c8d6130d17d56ad784d4be35ddd35cc373d34f824cd0075c3bcf727e86cdc3672ccd0f75b7caf2e3fbc9540fe7c7a952dac79ceeedc433e4f1c30dfebbc2a73d2bc264376cc21be7eebf1e024bbd944d54bc0dee7eb8dbd527b7fa20afb5ccda5cb4b67666b3ecacd5b3ce7497b2abae1cb195245db17e27f5afd1a497abbbf944aa8165b6a85b0864a6ceccf4a1e44d0e9dc1bf0b9d2146a69c95f169
  | 4, 3 => 0xfb82848df9a5234cf9651829f8e599ccf8d13871f758826a
  | 5, 0 => 0xb0017b10acf218e0aba33580a8e4c820a81764e0a68d79009e8bdce09d386eb097abb9508c6939f0892853308736440083dffc7081d43d708119aaf077bf966075e545f075541fa073d8bc1073bd283072d6bc806f756b506e6c0a7068b3eec05f7cc9b05a1f15305909dd305469d9104fe792704f9d86404f7caa604dc83d104d350d3048c33160477d565043c60a3041286d103d1b3df03988486036e15af035faef4034e8c1d034dc6ee0341a69803319c5402e8d81502c715cc02a8ee180269a531025cb0ca021ed5bf02021aea01f6b7150195ef140186c3e901804bf60152b57d01129dc300f16a5200abe3eb00a492590029bd6a001fa7b40015b523
  | 5, 1 => 0x148b61bd1478f93d1462b3d41450b586144a48a6143576bd141c8a86140c1fd713d6431413d40e1e13aae3f11366f05d12f81d5812b23a7a1278c02d124fce91123abd6d12321d311220312411869a9e11809b231153345611520a7d1145ffea113c826a10bbdf6710b3e08a109b1579108ef98210810f67107f82a9106c01cd1054becd100ea5650fe604f60fdca1a30f7e9c600f7b23740f63f7230f47c1b30f42e8dd0f0992540ee9c0de0eccb35c0eabfbb40dfa28d80df6b75c0dde8b2b0d7667ff0d6b99060d5837ec0cf5a7070cf511eb0ce1ebb80cd97be50cc3d3d60c9c3def0c6812450c202d7f0bb7a51b0ba07dc30b7aabcb0b641b4c0b173631
  | 5, 2 => 0x21cd54f12193a63a215f97b72123cb5f21238e0420f901ab20a125a6206a02822054eaee205360bc2029a28c1ff4e9e61fcfee441f9af2c61f85731e1f50bf8e1ed40e671e7e17261e76ee101e61bdff1e01cdca1dfc85011dc108b51d179d621cfe98051cf5723b1cec99241ce881271ca067051c448c911c03dee91c0377891bf6dfcb1bcdb9d41b5dd1291b24784e1b0450c41a554e531a4782ff1a4086721929d564191399c41908e0c518c66a5418c42ad718aff59f17d7a07617c7446a1721ee4916fd738f16ea4e1916a5995815e5cfa815d7fca215d717ce15b5a2851596f9cb1580a15614f1e9c314ef64c114e0c0b114ca2cb714be207b148c6bb8
  | 5, 3 => 0x2f16c6872ef36cdf2eeb0d082e9ecd772e6529cc2e63f6b32d9b735e2d9587752d7703c52d6c99c22d6534152d54197d2d2967662cd839d02ccf9a382c9bd0932c94c1a22c6882b92c1bc8632c11cb2c2b22acab2b11408c2afa22d22ac592b02ab84e3f2aab03bd2a7b7ee32a240fd629e73e5629920e7729748f79293b7dac292f291429132f4a28a48737288bc75e285f041627f591bb27d6f6d127aca4ce268e438e26407f3a25eea20325a8c3cf25816e38253d5e352538b88b24f4366f24bd34762482dfc62465cc4c24555d362439192a241d4dc523dee7fa23845c4722ad087b22998388229008a8228cb8582276e4452221d9cb2206421c21dbb0cb
  | 5, 4 => 0x3d2ca1813d2c96a03d2974373d1e4cd63ce41bde3c6b66333c1760b93c0fde5d3bda6c933b6a0c633b48e8b33abfefc63aa920293a7785203a686f6e3a4cfdf13a4c743339f3d6ed39f0d4a839df569839de992539da905839d6d2d239d3d2ee39941bde39836d733917946e38f797d238e70eae38e3926138da6d7e38bcba6238b9bcc7385381a338363d9037f9e94e37303b0136d3c09136ce9f7836ae786d3647bf7c362fd2a535dc816435974563355600733509cfd434d2538f34d157583450d84733a8526f32f6957932decc0a32cf7f7932aec7d13211aa7131c9794c31c9356f317c34ce30c75b4b307b4d62303ac9953030aff62fcc82712f412d34
  | 5, 5 => 0x4754c46a4737e098472a3c2b4726cff1471f1b61471806ca4700dcd546bcdf9f46b397774632989246314f9f462c1403462b8c434615c48446090e394602ba9c45f3749445dfe1e44570a0a345637c3644e76c1144b1fb644479af334474b4b0443729174429e98f43f7b60343c0847e43654ad44312f0ff42a9188842526a80424c8316424387a1422b11dd42004ef841e8efdf41ac210041979e9a417b41a64171925f416168a8411a697f40f83e58409f457d40544d0c405364e63f7643833f6c6bd03f669cc73f609d463f57d4613f39e0ac3f2bab803eec444d3edb657b3ecaa8453ea0122e3e3eed323e2705903e20fc2b3dbcc6b13d837f6f3d391d32
  | 5, 6 => 0x525e5b9c5235468e5225be215208bb3451f8024551f7412751c93e16519d4388518eeb055155bd8150e85b4f50c4a4ae5071675550570640504d3dce5044c59a504317ea4fde86a74fd5a2524eadcfda4e7d9fdd4e59452d4e51fb814e4f93a74e3b347e4e370c324dfcaf554df7f1454cfe24a14cf440054cd725af4cab5ed84c679c244c420ffe4c1e115e4c0537314bfad7ce4bb55dbc4bb35d104af6421c4a9e6b834a896e604a5d41eb4a45dec04a1fdea64a188e8f4a1017944a08118149ed8a7d49c4765c495956224953f8d1493dc0dd4930b5bb48bb115c48a6db2e4899e6ee48781627487434c248689869480e91b147a141e24780ca66475b3049
  | 5, 7 => 0x5fe5ce465f38c85b5ec2bbe35e9e07c35e6e847e5e4a719a5def63f85dcb99be5dbbbcd75d6d3c8e5d6aafd85d39d5b45d07c64a5cff7aee5cdd631a5cc112425cbf867f5c8cb1465c81326e5c5b34be5c5204cb5bff4bb25bf2461d5bd97a975b7dad325b7d64cb5b763a8f5b321ef55ab1448a5a9e9d2d5a79e2f55a5ae6b75a2a58bf593b9c4e58e1d75158d5d3f258681fca58006d2557b6c40c57ab1e8c57620f89575d397b5751e92b56df20bc56b5cb4656b48bfb56aeb073566d2da0560981b355fc3b2855fa05fe55c38c6855bcca68558f635d5537727755222fcd550f733754bcb16e547e197f5469601e540b19bc53dbaf1c53b17c8f531680e6
  | 5, 8 => 0x6d0e42666cc63bcb6caf1b5c6c8203906bd52fce6b92fa3b6b06ffeb6ab98dcf6a96a2936a4d8e596a47548a6a341bbc6a2e586069fd713669936751693ca5996909088f68cfb20668b80a9a68abe6af6892d293688ff5c0686b265f6864f8776856efdd6854f7886840e02c682cb5ac680265c5678c8af16709377e66a1e5066684385c66789811660fdbb06592b2b8654fe719650ab9db64af3e6d64ab356c64986641649817156471ad9d6471636263c2d266639bec0d63790fa06363baad6349643862f93ce062e0572062de319862b8db0f62a4680661d66c9f618a1e856139d088612b56a960d20cd160c1766f60b390ff608be87b606ea2f75ffe3ebc
  | 5, 9 => 0x7b8c7f187b6e7d977b3a7b757b35c1cf7b14920b7b0c2d937ab758187a9d5f6d7a923ae97a2cc8817a1de6fb7a1c46a77a169ae178d15d3978d1397a788e2d9b781f516e77f2a19677e3cc7277bd1abc777bbb2277595751775385517721b72176f41e5376d03323769a16ec767fb3347641e68076288a3e75ed0b8d75d0884075bcff7d75a71703755d3ace74e744ae7471344473bd5198732fc010730d72b872e9c50672a378a272565960722149d67201445c718e13ed70e4f48d70be1239707d4b067069b70a7004ef1c6ffbe31d6fe3d5876fcddb866f42357b6f0154cf6e67474d6e28a2e26e1068586df946856ddcd7b46d8893cc6d603f216d2d100f
  | 5, 10 => 0x8869e7d0880e5fd987d9058487d40b95876f55d186bb1116866738f386357a4285de804b85c0f90e85a529e0858c5af485851eb68544e535852b8eb785043f0d84dfc2d98468c0bd8460c111845105e18437ef93840d6f9f8406c34783f0833683bc2cfd83720cb7835fbcd48330d7c082efe63682eebf1d82e9fb4482c09ef08289a7c9825fc1638251107b81f50fa98154dea180a5595f80855f3f80545b6d803ba1e78025b2f37fc46fee7fc17b3b7fb6cbcc7f721c577f5def297ef567bd7ee9cd5e7ede9d997e454f017e35caa47d8a69c77d7851ed7d69de517d3f0d2d7cd4f75b7cae657b7c7bf5997c78fe657c57f61f7c56285a7bf1a1397bb1b9d8
  | 5, 11 => 0x9345019892b09b4592a9ac8092a8bb0792744b0a9248836e923028a59219a15591ed029991dcb78a914d2236912a7f60910d345b90d93e969099e043905b2e4c905a62a490299e03901013819003432a8f92c98e8f2cbb388f273cc98f266bc78f1d0e408f1850188f14fc378ed350978ed22d978e8aba338e2a9f4b8e0efab68dc885e58d8e0af98d53f6748d2c832b8cde49f18cc7aa3e8c9febc18c9a5c758c99a1008c84662a8c74e7838c18d4fb8c0531e28bfbcff88b80479b8b37a0368b2c870e8b08b3b88b03f0f98ab7fc0b8aafc0738a7513f88a03be3589f0b86889eb8b9c89a3786b897b98678972e6b489350ba9892528b9889f46c0887df5e4
  | 5, 12 => 0xa2c8e16ea2481b1ea22f3b88a21cd41ea1d023b2a1bf4e0da19d52dca1876deda11fa0eda094d2679fcf2deb9f7149b49f23ad559f06bdca9ee5d24a9ed77b369e9507069e8038a39e7918ec9e20b3189ded0ca99dd000e79d8da7389d75fe0d9d47fe099cef63f59ce31b119cd8ab479cd23f689c97b35d9c9221659c67c0b39c4702f59bec9c869be197759b5c236e9b24833e9af5b6129accdefb9ac5913b9aa7c62a9a16bfa09a0d56f59a0b3bf699f26d3699efd7aa99ba68e6992e3abe98940693982e4ae298190e4c97c68bff97b1b0e4974fe33796f2c13396e45a78966c8aee960bbf0e95ca89e995c71a2b9590e00a9513a9e394d65790937e8e54
  | 5, 13 => 0xaf3415c2af29b352af0fd129af096a7eaebedc1daeb40c2caeb28c90aea78cd1ae77e015ae7492acae5bf2f4ae443931adf3d5f7ada64488ad75b2d1ad5acc05ad18e880ace9d10dacd8a584acd3ba19acd3b20eacc421a2acba80f9ac1e91d1abdbd1a1ab9b11b6ab93d557ab1d5773aaf25335aacecb48aa73ef2aaa316e88aa0215b4a9cd1bfca9a7f5fda93ccea0a8ff1dc3a8f94766a8af2688a84ed83ba849936ca848fe68a803d001a7f9d100a780e202a777c185a7326748a72f8f75a704697ba6f448a7a63fbed9a5f33dd8a4cd76eea4c4f9daa4882b5ca42f33aba42cacd9a412c4fca4046922a3e80398a3c3c87ca3bb5c96a3379938a2d122b2
  | 5, 14 => 0xbcb29696bcb28f78bcb1181fbc9f4ef6bc9ebc86bc311449bc0de703bbe05992bbd4acf4bb94b38cbb591c34bb23a461bb1df32ebafa1652ba6f570bba37312aba1019f7b9e04c88b9a0bb85b90c88b4b8d2e180b85c891fb84e6698b7f57325b78b013fb77a2541b763937eb6c33310b66170fdb6512a29b6316f06b5f393fbb5f1823ab5d7041eb5b46262b549384eb50c7617b4dd238fb4d235abb4b67666b4a80fabb47dad2fb45e4d83b4194c7eb3994246b39903d6b396367fb37739e6b30ae87ab2d56b12b24a870eb1f40c6ab1c6540db170ea8eb12b838fb11cb969b11bcb4eb10e96e2b0bf8148b0a2b7deafeef63eafd7a026af89ac1aaf7bcaee
  | 5, 15 => 0xc7acfc24c78c5a83c756ffe7c72cef09c6fd51e3c6e9b2c8c68ecb3cc6482342c5e8f27cc5cc0201c5867dd4c5725657c566cbfbc55919edc54b154ac47fc7bec47c0595c42e6344c4200410c40021a2c3f4ffd2c3f499a8c3f0e7d5c3c4d561c365850cc3267972c3202948c3061ea2c302c54bc2da4753c26f5384c259fd8ac2381ee4c2237cf9c1db273fc1a38001c18ac7b3c162bfb1c14fe9adc1472effc11c3cb8c1062035c0d54603c0c817d2c085a2ccc0678072c04239aac012bc08bfbd80debf703163beec9b0cbeb9582cbe9ca55fbe9b3fdcbe198bbdbdceddebbd7ffce4bd534d15bd3f2f52bd394dcebd31d920bd0f83eabcd1cd9fbcb89b76
  | 5, 16 => 0xd56cb373d52748b1d51ffd42d4e5ecc6d49dee23d49503ebd46232a3d444d307d43c7016d431ce14d3e4b954d3d3a7e8d3c77acfd3996a2dd389d43bd36b3518d34e6026d2ff7ff2d2fbb8dfd2c0839ed261d26ed25c2266d236393bd21740dcd0e80e5bd08cbffcd07f02dbd0394ebfcfc98c7ecfb9fe01cf9c0c3dcf690962cf31ac76cf202390cf1f6ed1cea6e36ccea167f9ce9eb055ce2c8dabcce9f773ccbccfddcc8d72e5cc8ae500cc89d4e6cbfc9d1dcbbb334bcb6de39ecb648c9ccb4df2b2cb41a488cb28883ecb005742caf714c4ca31910cca17c65cc9ae851ec970533cc961505cc94ce55ac90ea8cac8aeda3ac839cecdc8159119c7f6ec47
  | 5, 17 => 0xe46b0db9e432bd18e411b9fce40e8580e3fc0a15e3fb8a4be3b20bf5e372fd80e30d82e3e2fb0f01e26fb9c4e2618051e210d3cde1f21cf9e1d88f4ae18b649ce182c901e128dbd5e10099ede0e30077e0d499bce082d025dffffe80df8718c0df4b2143df3eda7bdf0f2f13dea3fc73dea1b870de7a980bde6a6607de5a8dfbddf368c1ddcabf11dda387a2dd64291add5ebb36dd5106a5dd3ab8d6dd14ad05dcfc82f3dceff48cdcd483efdbc1870ddaca1b4eda63d29ed9879aedd926d3d1d8f713e4d8eee660d8eede16d8dfefacd8c02ecad8a51716d87390a1d869b5a9d7f89071d7d878c0d7ad1fb2d759ed0cd733021fd64d532bd5f6d887d5ec47ad
  | 5, 18 => 0xf08ca103f0520e77f051ffc8f04cc756f0477c89f015d4c6efd6b04fefa39b1cef937121ef642440ef56ffbcef3657c9ef264935eefbafebee97b3d1ee7f293fee76fdfeed81e7d3ed571c6ded39b64decf23fbfec7e434aec73f5d0ec42402aec3c9aeaebbe88bcebb9375feb765c42eb330e3beb2c985beb271a6aeb06c637ea77448ce9b47ad4e9a172fbe99e223ae936dd31e90a6bf0e8efab47e8e45421e8d6afc8e87bbba7e822d02de7572e3de7563e31e6e6847ae6a87c4fe67eaa31e67c6cb2e6687ae8e6603b0fe65cc9a7e64efec9e6466e63e5cb5194e554482de4fcdee7e4b6019be4b4a65ce49f64b3e49f104ce490d65be4886ee9e4709823
  | 5, 19 => 0xfd26ccfdfd13ac34fd134f5bfd03a254fce8f1f2fcbddb69fcb2cf44fc3e82c7fc156b1cfb874616fb84ad17fb703042fb6abf32fb0db5d4fb045a9efae415cafae163dbfac79af3fa7f073ffa5922c5fa07c889fa05a2daf950d325f93d45b2f9376966f91d8a86f9002e46f8a3f464f862452af81c5765f7d809c1f78ca058f778b6acf755a47cf6fe84fcf6d52953f62877d8f61866f5f570498cf52d783ff5224320f51f29b2f515a5d7f4b7802bf4adceddf469a92bf3c4784df3b5f75cf3b3c586f34c8e84f32e0e3cf3113249f304f047f2b0ef7df2a17c72f27ab793f2622506f21b80f5f1ba6d2af1b81f63f165a899f116ba13f110a79ef100b705
  | 5, 20 => 0xffae653eff8048abff7f113fff374df3feb081f4feafc61ffe8d3c8bfe6ee8ccfe66fda6fe5cdcaafe4e4b0efe0ebac6fdec5b41fdd506b4fdbdc9cb
  | 6, 0 => 0x5d991e905d34c4705816641057d1b1705725612055cd66c0523d361051fa9270507b8720501aff50501af4904e1bbe204dd384304b6033e04942b4d0477d5650470f20904608c3c0457387204558be2043e13a0042d8e37042501ed041126b203f2c59e03c9699203bfc75f03bc160e039c719703965699038b11e80306e15302f97e1d02ee754b02d15be202c60526029a2e2c02744d120270b44d0246673c01f05b2701ec7d3301d115cb01ceb21101a86247019b718f018ab57a01716ca4015666620140517a012dd55d01286b920124f9ca01135e7200cd77c000b4fc3d00a4190a009f74420093289a0089128f0081f1d900748e5900324c56001da735
  | 6, 1 => 0xaf3c81c0ab1f5ef0aa8757b0a68d7900a6794ed0a5539730a51b4b00a3a60820a2e45010a2ca8ba0a2776ea0a0eda100a04109409e8bdce09d245db09ccb22109b8f867097437a80958f952094fbbee092aeeff0908f39908e82ebe08e68f9008e5942908cd7eb108cd178a08bce11008acc96d089636180890563d08760a3b0873644008683b4808618dc8085ae6c0085a0d1c083b211608356c470816d0db0812048b07cb7dfd07bb62bf07ba634d078739270779b4ac076a25a507606041073d8154072bbdb907230db00714966106fc4e2506daf3f906d636dd069ead7a069cdf8f069b4fde0675f00606747ebe0672e62106593d2f062114cd05f87411
  | 6, 2 => 0x10651662105e36f31048c2d5103fb98b1028179a100430230ff552570fde59480fdbee470fcbce680fad6d400fa98f5b0fa472bd0f9404980f5c34740f51e5360f1459d50ef282ad0edd1eec0ece9a020ec9b4260ec5e5b90eabfbb40ea0e5d50e916b990e90bef70e630aca0e5900ac0e506f490e16bc710e10eb800de2d11f0dd3d2550dc151240dba52830d9137a70d7104e30d61ff940d5702470d15f0f30d14f9ab0d10ed480cc115400cc04ab60cb09b080ca41e040c7413c00c3b01ef0c2f14f80c294b270c23073a0c209bfd0c2040570c1866e40bf2fe8e0bef324a0bbd5b4a0b92afbc0b780aae0b762cd20b74e8780b64d1a30b1030610afe013b
  | 6, 3 => 0x154db44a1540ca39153dad77152d1866152a74651526233815215bcc151bc020150a554814cc971f14bd7b0114a1cf4a1450b58614235b4314103b2e140780191401a47914001a6c13f4fc5313d971cf13bfed25139299f6139005fa13846869138416691378b541137081311366f05d1362d6f01304f53f12fa92cc12d0f47412c5e72612b88f1d129ce0e31297ed221273996312590ce0124022e612376b4012253c0c12180cf811dcec3611d9c90911a81a8111998489119509291186169b117b6c351170eae511688f2911533456114ee61111429fec113b5357110bd602110700a610cf376110c9cda710c6f70c10a83fb9108cf44c1083cfd4106707ff
  | 6, 4 => 0x19c193db19c06640199a5cb91998dc9619922fe5197d4034197b505419773af6196017d819483f051944673a1932e173191399c41909f9d019061d1f18f8f58318f8313918e36e8918b45280189c56431897ecf4187b230d18726f55186affa51869d6e3185c32c118550252184cbeef184ba5b8183796bf18185335180a8d0d17e815f417c7446a17be5e7717a78d711796819e1785ed061772f5931763ecdf175234b11742db2017386ad8170468e516f0b2be16d9398116c4046316acd90916989223166768c816608fc81643684e1636692616231e6e161b39f81608e93415f94f1715e29c7915dcd9b215dc138b15a439bb159b363e159ac9211580a156
  | 6, 5 => 0x1e411cde1dfc85011dd7c2d91dce97711daa9b0f1da8bcdb1d9529b01d9105b31d8338041d6c38181d61df341d5e691d1d55b3f81d5250d31d289b2a1d1d679e1d1bab5c1d179d621cf5723b1cf398361ce881271ce55ee91cdc4c6c1ccd14551cb3f9f21cae4de71ca72cae1c8d5b451c62512f1c62056f1c52839c1c50f72f1c4dec801c2e1ea41c2536461bfe68d11bdc67e81bd4f4501bc1582e1b6fb5481b632af91b4fbd321b41742f1b37148f1b2af0121b2a8a9a1b08451e1afd04a81ac7017f1ab255d61a7fbdf71a759cbc1a74fe101a6fb34a1a6cc9e11a5336a61a52b13d1a4782ff1a2a68d21a2431f719eadac419eabc1d19eaa36019c2ef6a
  | 6, 6 => 0x22f4d8c222f412b322f058df22eb557822dfdb2722b27dd422b130a922a97767229b1abb2276e4452263b255225f2fab22356bfc222750e62206421c21ede16a21d5d79a21bf8dad21a55d6b219e9e4221804dc4216983a0214c121f211c0edb2112a0d521043ec320f068a720eb6be720ea93f420e822a720e130ff20c912ac20b436d320b01ed6207d8194207af0c620595bf3204aac3220373148202d269420254e3920023714200059c51fe08c301fdc25f91fced6831fc6a38d1fbffe221fba277d1faf7c351f6c53571f2a2d1a1f0d9f991f01fc5d1ed9d58a1ec204f21e9c322f1e9765ec1e8cf1931e77e7981e7727fb1e73233d1e6e9bd61e42ee8a
  | 6, 7 => 0x27cc35af27bac07c279f81b42789191527836f2c276bb9b12747d473272087ee271e4240271500b326ea1a5026c1c8ee26ab7de226ab3220269905f926834240267a60fa26791d8e2673806a2629d62d2612f93925ef495025cddfcb25b6f7b125a5be2c25827e5225778a77256d7b5e255890d6254c64b025431d972530a17a25251bf72511926b250bf41124fbb60924f195cf24da45ac24b762c424afc05624ae744c24a630e0249dac2a24922089248bdeac2465cc4c245976ca243e297d24378aaa241e65c623f9e1ae23e66a6523a8ad90238b791123879bd123857271237eb8c4236e7e94236a7c39233e3887233d0d1f232f6e262323dcc42306bd31
  | 6, 8 => 0x2c1dc5ba2c14eba92c04302d2bf022f62bef65142bcf11372bcc00992bcbc78b2b8a668a2b8a05442b7041802b6b65982b5205302b4445682b2e89d62b0802ca2b062f702b0040692ae0105b2aac08062aa0dce12a9ec77b2a9945e02a80e0452a7e4b022a5f252d2a5b6ad52a5426082a4f2f642a4602d52a3ac6fc2a2e7f0d2a1cb8132a06bffe29f338e029e73e5629c21cb229762c312974ec7e296d5bdb295fa289294a1c01293b7dac293822782913daa328f69a2928ebee4328e6434228de6df828d9c7b528b889a528a9535628a6b168289939f728950dcd288dda9028873c482852efc528343ca6282bf17b280b91ae27fd6fc827ebcd1e27e7bf1e
  | 6, 9 => 0x31231607311abf4b30e4444430b4bc343095c25130664acf3062773b3062317630456ff63039d5193000e8b22ff8595b2fcdaa462f65174b2f42ef282f3e264a2f399d482f3892182f26ac742f1c20232f12fc7e2f0f476b2f02a8122ede17722ec95e382ec33ee22ea8f7da2e9d120b2e94adf52e8c71722e7a47ca2e63f6b32e5704922e41ee062e372f4b2e2f74d72e16cd132e115db02de2eddc2de1beaa2dbb344d2da8118d2d960caa2d8f372f2d8d465c2d8814f12d731abb2d4d37812d4689bf2d2521702d14677c2cf735bc2cf2a5d82ce31bcf2cdc5e392cbe16fd2caba63c2ca5790d2c8e995b2c70b6eb2c6c18452c4ba7ed2c40c6252c32689c
  | 6, 10 => 0x363a375d35d0411035b61bbd35aae69e35a11b19356391053514242134e0aa1334cdcbf634cda42634cb348434c4ab5634babbe9346e22f2346a89d83467e27f345af3c4344ee37f344ba57534332b6c342a14ea341c8718341149513406c0a233ce9a8533a85bf933a8526f33a7febf339fec7f33980f813387b63e33723852336ac03d33683a523366da2633640fba3360231433489f08332ddd8233063bb2330316b632f6957932f21dc932c663dc32838377324c55da322b4d9c320c38e1320b8373320454c4320441e131f9228a31e2720031b4d14131a0f236319a3104319025e331867f1a3176aed8316b29f3313aded5312de91b312d4023312454b7
  | 6, 11 => 0x3b6953523b5a62533b3770e03b28b23c3ac408f13abfefc63aa80a083aa2a1f83a9ab96e3a5b8dc43a4f9f173a466f593a31f4363a24dfd039f7bc0939c7cf0939c4fb4c399f58e9398e24053987e6c13982fc1e396f407f395ba1f439439656390a604a38f797d238e580a538da077438da00ba38d2e51d38c64ed038bcba623898b1a9386689a03865a8ca385f595938478fe0383259803810730937fa147c37f8218437f5550837e1e1b637de22a237c5aab737bfadc837ba981237a5b8e737a406ab37776f8d3769a8c93764b640373dfb7d370c02983703c9dd36f2c91736b6d4133697fe283693f0153685e2b73684059b36796cfe366b96c136556bd2
  | 6, 12 => 0x4036a8e14021bf9e401bc6e04012e1be3fec53e83fc9b9983fc4244b3fa7b3e03fa312553f7643833f65af193f46981b3f41deb03f40c0c03f2376f53f17565c3ef04feb3edb657b3eda51e23ed908113ec9cd9c3e9bf4393e9575df3e9099393e6888513e4e8e9b3e406d6e3e3deadc3e1fbc343dfcf5e03df1ac573dc075063db9a9733da289c53d8a85de3d886fad3d7a07133d633b623d5d087d3d4fb60d3d3bb05c3cfbc1a03cc3e3483cc2e27e3c99d1a13c93ff3e3c6495b03c5d2db53c5d02f73c587a9d3c454eed3c43d3ec3c373ddf3c2a13fb3c1b1f523c0f1fc53c0e4b683c04d3ea3bfa8b9f3be873683bd258ce3baa598e3b82e3973b786121
  | 6, 13 => 0x4505993144f793f144d48d8544bb5b2644b722af449c6e09448a4bd4442be88744181beb441579c1440bebeb4405cc8d43fa3b2043eeeab743e231f743db9bb843cf057443cd2fdb43c187ae43acd98143a5067a438b0f724383a3a24369e3b1435e0f0a434193c9433de132430e35ca42ebada142eaefaf42e5d97242e5133042cd32a942b3e1fc42a3032a429a3209427c3d96427167f3421f3d32420f023c41faafc841edc90041e8efdf41e2166641e1fb3541b4620d41afe8af4183acff4174440a416b059a4152238d41500d5c413dfb82411a697f41034c2140e7498c40e1622d40dc8e7440c2cbd440bc8f0040a9f8cb409a8ea7407a43df4064d18c
  | 6, 14 => 0x491baf33491a9422490f15ad490d4c924906469549048c154901772b48f9e76948f4e7a148e639a848a1d1c5489c2b34489af42c487f37734850f942483aeed8482ac8a747f9aec047f6f65447f1be7247ab041347902e1e47883e8e4778c2d9476e6dff476849e547618f5447573e56475211854731017f4709894e46f324fc46f20fb446e7acd846e318c246c4d273469ca04746950ae54693b65c4689d65e46802947467940504668e2bc4645e00146314f9f4630993b46285187461cc208461933284612183d46118fdb460b0df74602ba9c45ea9bba45d068ef45b6244845a35f88458e99f0458319e1457ff03a456c4fbd454eff004518ef5345071fa3
  | 6, 15 => 0x4f2086314eda551d4ece90cb4eacf63d4ea193984e9c11fd4e9615874e8026c64e67b29c4e4add614e31df6a4e0f64a44da713714d7e6cf24d673a294d5802414d4ff2e54d4bd8044d4bb28e4d2df6104d0f68634cfd43f84cf7ec014ce1de384cdf4f584cc23cc34cbbae7f4cbb55c24cbb3f874cb273894c9438c54c6f9a394c46d5224c439a054c2ebd984c0537314be196c44bca31944bc4ecb14bb799154b9823d64b80be414b70295f4b5e35544b5c35fd4b57cbcd4b43e6224b17ccd04ad9b3614ad0e0c04abc97924a8a979c4a2fe3864a179ca349f3b1b249ed275f49db861c49bf993349bcfc73497bad2a49744073496ee0c7496b64da49665861
  | 6, 16 => 0x54699f93545bedc754532b66541c4af4541a885f54106cbe540ef74353fb257853c2da0353c1da4c53a54e955386feb6536bfc15533dc24b533b5e3553329de05313408353121388530bf7f152f4be6852baf5be52a56bf75281372d527e03e3525e94c3525ba005525222045244ba235225be2151ea379551e4001151c44d0451b2b0cd518f00cb5172896a5151aeeb5145a3b8513ef233512d5684511995e05106fc7051037bfb5101172850c8575450c4a4ae50ae565e50ab349050a93c6a50945018508fb802504a5caa502c05dd500aed514ff50ea54ff2ed5d4ff2321d4febec7d4fa2a4844f7c34544f72f44c4f6a985d4f6502714f6285f64f3946a7
  | 6, 17 => 0x59f41d0059e2567f599df2f75999318459970d9459490ee7593fbb8c591b5aba58c6e86658bedd3758adee5258993439589828395897f3d65895d9d15893dc125881e5be58580a3658559bbd584e0d15583451af58340c2558237c9b581b8ea157f4952e57dc100f57bf1952579e2ed9579b6ab65732f5b2571884f056f9bfef56dbcc3a56c40bb656c35a02569fd573568b7a0c5662320c564a22d2563886e056347ddf561d504e56136795560f7fe555f7ee5155f5c26855e43a2b55b87fd0559cfd215526c4be550f2f5d5507672254eeafa254d7c5fb54d67b3e54d2fbd354cd9de354ccf8bc54b8516f54a1c542549753c05493f6b1548cd0905481e46a
  | 6, 18 => 0x5f7b2d3e5f73dbdb5f4472845f351ac25f3263925f2a2a1c5f1dfefd5ee190235ed89c585ecdd8245e8eca3f5e34e66f5e12d0185e0aaf635dd44f7e5da2cc965d9b456a5d8718355d6d6d395d4f4f9b5d287d145d27b56d5d211eb95d0df6d35cf85d6b5cdcccd75cd412a65cc83cce5cbf867f5cb2ce0f5c8defeb5c793c785c73cb825c4665945c35259d5c29bfe55c133f265c0d861e5bf821255bde479c5bdc5f8d5bc2c3755bbeaf1e5b99a1915b94245e5b778d3e5b6c74e65b6859ea5b5f18e95b4703995b3775ee5b19f2745ad492345acfa0c25ab35ded5a986b7b5a824ecc5a7021ac5a68d83e5a5837ef5a363ca55a1c931c5a1c1b0659fd5bf7
  | 6, 19 => 0x64f4dead64af3e6d649a04a1649817156476ebbf64742ab464678523640bbde163da268e63ba77c4638e07ac637060e263687b3663494bd26345108d63397538632aaaa56322d0ba62f10eb162e0572062ded3c862d6c8b562c4070062a03a40629b1cd36293373c62810364627fe7c562624f68625f7981625b12806259c22a624b040a62417d93622b59ee62228851621849e161fc841e61fa8f3b61e7098a61be2cf161bc530761b7b0e461976a9b610172f060fb93f360bbff6a6068337a6055adec60552d6f604e39c4602fd261601fc19f601a01b5600e184760014f9b5fec16fc5fd8adcd5fbbae9e5fadbe545fa40c235f9ccd985f8e88575f84f75d
  | 6, 20 => 0x695ed4d6695a244a6950945a6911c9b7690cfd7f68ff224868edb8c468ab1af3689ca2d5688c056b6886220c687d66c668793324686263876814830d67f7005c67e96cb767dd3aa067a8033067a7d29767a4082d67981341678e097a6782f66e67765400676ea81a67687b94675542416751f302674c91316740ad4f67403fb6673c306d6737fe91672be6b2671b859866db195d66d65b6066d438ae66c4c71366b0db30668911f666866a68667ee3b36676baba6675fdc0666a3db6665261d36627173066215fd9661e910c661921ec66186c0e660121a165d94c8065ce215a65b923056596e5626585caa0657443066545adec652767cf650ab9db6505ae5e
  | 6, 21 => 0x6dbadc1e6d99689c6d8d6b456d6acdc46d68b6786d58f1a26d3ed4f36d3b024b6d35b66f6d2f86e16d257a376d1eeca36d1018af6cff196b6cf7c60a6cf7b3be6ce4476b6ce40f336cb15ec56c9dc0496c98fbb16c97bbeb6c958e946c8c06d86c79b98d6c609fa06c5d91e96c5796876c50c4286c322ad76c247f236c0bb7e86bd66cb16bd5f27e6ba3d2436ba18fd66b9fe29d6b85dc076b7232746b4088296b3baba96b39658f6b2be4d46b0c9ac16afd15826ae6f2756ad6a6e86aa2d3e66a9dc22c6a9bd65d6a9210656a8cabe46a8ca27b6a79a7206a67a9a86a3526726a341bbc6a2b297f6a14e45a69fe99f869c1c48a69b0b01f696f391d696b29a4
  | 6, 22 => 0x72c11c8672c03d5172b3bb52726c91a47257b12a724b63e47230e6eb72106fb171e0c9a771dda1a971dba61371abebd271a6d69c71a60bc17194cae3718e13ed718d641c7148d42671433f0a7112348070fc1df570fbc8a370f4adbe70d9b61070c20d79709f26c3709ea48c70684afc7066b8857061ff9e705f80a2704e79aa703e5ec27031fc57702d887a6ffefab66fdc1b266fc392866fbf6ec96fab2c5d6fa39b826fa2333d6f832a9e6f7274616f5f021a6f42357b6f23651b6f185d416f00bd326ed6d1b56ed3acdd6ed0d3ba6ebf63af6e82f2c26e8193c96e810c4a6e4144cf6e11e6d46df4ab396ddbe8e86ddb50836dc63a1e6dbaeb1e6dbaddc5
  | 6, 23 => 0x78a31fcc7899e9be7823b65878108e8577f7997a77ebfe3c77dff89f77b27e5577a81ab2779de28b778eff3e775957517758f0a5773df79a7713883076fabbaa76f41e5376e68e5076e63aa076c2fa547688ba357668c09c763ff351763f71197637d334763201c276140c3275ed0b8d75e6cc2e75c2c27875955b8175854a70756ce4b17541be507529018c7513bac575087d4874cec59e74c8be4074b2b24074a965d474a17281749194447475e83a74729a31743a1d9b74350bbe74282ffe7415471773f5e2a873a7c82573a77a5b73a726ac73a6e75e73a570a173a137407393bd9273890f1c7382da4d734170067337cec3730b8f7a72e1e7d672d0057e
  | 6, 24 => 0x7df65fbc7de2a53f7d92308c7d7f40cf7d61f3627d613c6a7d16e36f7d15ff187cd8240d7cccd9d07ccc39e87cbaebfc7cb0ba6f7c6cc70e7c6aad327c68d1427c59769d7c58f3757c4eb1947c443c867c35d1d97c34a6717c0c77847be106af7bd8a4d97bce61487bc5c70a7ba4b54b7b9d07ec7b9b1ae47b9a4ae27b958d817b7fbeb57b6e7d977b6c02847b4e886a7b4007157b26400b7b20f5007afc2f277aeb4fc67ae74a117ad8a51e7ac244d57aaeb88d7a95575a7a556f337a231b7979f7cf4879e6595079c6797779b56b6b79b4a93c7920c8877918d6d57911729d790a333f7906698f78ec3caa78d3bf4b78c9517878bcfdc978b26f2b78b153cf
  | 6, 25 => 0x835d16e7835133ed8349c2d28337e9b98337e6df832f67db8325c23b8303e9ff82d93f1382a70112827c7dcc825c569b825598118234fd678219a15c821918f881f91c5c81da301a81d6074a81d1610781cf5e3f81bcb39b81abfb4981925561818a75558169d3b2814ff151812bd5f881015fa680f517b780eb716080e5740280de912780cd834d80c86fbc80b82cfe80b259ce8097f6288090bc088080b2678039a01c8022c93c7fa1b7f57f8cf6137f85923a7f7579c07f6a60c97f50df837f3769307f26af497f0fbc6b7eff788e7efdfb367ef03cd07ee96ec57eb42ff87eae91037e94219f7e6ba45b7e56e8617e2c54377e240e687e1cfe567e0363d3
  | 6, 26 => 0x8a5dd3ce8a57974a8a3d43038a2593df8a1bee0989f659d98982cf1e8972e6b4896f8b80896c4ac38958e8ae8940f67d893dd447893b0fa089108d8d88f0261588eff2ad88dac48688d91c3088d83dae8877c80d8869e8df88573851880d5303880a95d08800ccca87ef160287d9058487b4fd2587a9eedc87a6daaa879fba99877e16cb8756e7d88750629e8704ee3586fd502486da872e8682d1b085a529e085909b8785264abf85205247851510fa85010de884de433d84dd823084a10c208498bc268468275984541d14844d2d3c84392f1b8410e46483efbde383e272d083db79ea83c5dd5e83c1745083a3a1588398c32b8387c37a836eb40b836d4b90
  | 6, 27 => 0x901a943c900e95238fb797c38fa9b8958fa30acc8f942dbd8f85b8008f4d05248f4297f98f409c808f3e801c8f2ee5b88f2cbb388f05040e8efb12988ef4ccdb8ee9be928eda55928e93eba88e9089318e849e6b8e35bc018e30a98a8e2dd9928e11c5278e0166158dd9366d8dc8f0aa8d968ddd8d94ba378d5360778d015b298cff265c8cac17828c9febc18c9cef5a8c9785d18c7f21338c6e8c248c6de55b8c3822278c25b91c8be1f5b38bd559da8bd2b21b8bbd73548bad0ecd8b94de648b81ce578b736ff18b63d2928b5f3d268b1dab528b12b7e38b1248d68b0696cd8aea74698add94a38ad885298ac793308aa785188a9f4f798a8bb0948a78c9dd
  | 6, 28 => 0x94cd7a6994cc7f7994c9f22094c92f2494a1f2e094873acd946c3ccd94624cbf9452d96694412adf9415b60293fcbe0e939b78c2938ef64a938d0f45936ef9ae9344552f9343343f9340660f933d1716933277c0932a94ef9326d25e93184c35930a20e19309b60892fdcce492efce0792dd63ef92d229aa92c3fd3992c19e0d92b67d9992ac529392a10390928025c49278a73e926478ca924a3cc0922e2b8f92265aa39215ae539211294492036ec191f9b3a491de1ca091d37f0891cb804a91be62a7919b2f81915e22f2915bbdbf913ea2879124efbb90ecee5a90db059290b74fe190af134f90999a7e90963e2290887fab905d3c5f9039b534901f2434
  | 6, 29 => 0x999d8db4995536589915f6249913603298f7287c98f5f98898d6933e98bb1c18988da87f988bb8259883bfc6987a38fc9863841d985766e7984744ed983bd99e98281c0a97d7921197b6d5fa97b43fda978aee4d978694b8976d1942974b034697369fc69717557096f48f3296e617e096d8e37b96d76b2e96d581d096c1e152969a23179699c759967e4fd2967bfe2c967551ca96474f5f9638c1eb9636b34d963276a89630bb15962f62c095fa640695d6aae295cb81b795af28169588ba4595874a469579b3d8957079409563fa02955ea23695590f0495548461954b55a595460b27953b599f95208205951abd189509bc979509a74094f4875794e6c5f9
  | 6, 30 => 0x9dfa9b659de4e7169dde3b9d9db775599d9b4de59d6b5e2c9d4125ef9d1fc6439d07cce59cd7e0899cd6b2829ccdd32f9cc889fb9cba27649cb612119ca69fe69c8a4ad79c617d039c581dff9c5355d49c4c6fcc9c19db959c111d109c0974309bfa65979bf2f16f9be1d86f9bc624a09bb967189bb3e8b29b97b02b9b8886859b7809e69b752d0b9b7248069b63666c9b4067499b3d31509b3740979b30c8e39b307f0b9aea92899ae6bc169ae089319ad36a749accdefb9aa2ae269a9c2f229a8be6d29a8554639a7d9d739a7c0fb69a70187d9a58cee29a52ff919a34289d9a2af13e9a26b99e9a21943f9a1cd19e9a16bfa099eda55f99d89eea99b8d900
  | 6, 31 => 0xa31612e2a305f456a2eb4b04a2d16892a2b495c5a2b39339a2b217bca2b15d20a29f18e5a29cbfdba28bff1fa26dc99aa250ed7ca24fba7fa2394b45a22b6d03a22547c2a2133a2aa1febfbfa1f71f0ea1bc4ec8a1b5142ba1b46913a1a5a9c3a1978479a194fca9a18c85f8a160f490a13d5552a13bc748a11a65f1a118cb35a0f2fb39a0dd5d6aa0a01087a0418f8ca03a7239a037728e9fd2ac889fd12da99fcb90009fb778599f8746e19f74a5399f7149b49f7049af9f67ebc09f65b68b9f5387119f4939939f47574b9f326f6f9f23ad559f03628d9efe68409efceaff9ee6a9b89ed77b369eb9f31c9e5cfca49e52ec2d9e25e7969e1e557b9e12ce2a
  | 6, 32 => 0xa809e04da7fc4e32a7dab181a7d0154fa79499b4a78f0417a77e5d6fa779749da7749d18a77433d4a73b72e2a72f8146a722201ea71d7b60a711f7b6a6f448a7a6ded147a6d09c7fa6a77c24a6a18139a68dc8a4a62fb155a62ec849a615bf4aa5ea94fba5d8d367a5ce6c23a5be6deda5a3b8c5a59371c1a5673ba9a5407aeba538b6eea5256d64a4fc68d2a4e8401fa4e6f241a4b525eba4ad61b1a49eddc1a49acb3aa4982a8da450880ca43faed1a43d2b08a431a428a422d3dfa412c4fca4109269a4023d8ca3ee336ca3edbb62a3d3921ca3c65bcaa3a64eeba39cb3dca392008aa3853d2ca35dfd80a34a5a07a348c2a9a33a354da32f7860a321a825
  | 6, 33 => 0xade150efadbc5f97adb0c2f7ada9df9bad75b2d1ad72579dad321bc7ad08581cacfbf24cacf2becaace556dcacd8333aaccce8caacc80fb5ac9ce7e7ac920b5aac8ff5b6ac7fa0c9ac790741ac50b51eac0ad9d5ac052dd4abe40fa5abe1dbaaab985a07ab78d07fab663d45ab630edcab3f7638ab1d5773ab13d5e1aaf1a1b1aaefe38caad1d040aac1ec25aabbe656aa9bb6c0aa869a1daa7b8960aa764e67aa38016eaa2271cdaa14605ea9f53fb2a9d01885a9ce0e5aa9bff0a6a9b851cfa9b31632a9b2bdc6a9a649cfa9a2cde2a982159ba9791afba927c0f5a9239f2fa8f4e3e1a8d650bca8c85a65a8af1fe9a87d2508a873cda6a867b34aa853caf4
  | 6, 34 => 0xb4bbb4e6b4ae54e5b49dbf35b49b61ecb48f619fb48683ebb48250d6b45fb82cb433cccab424e642b41e57a1b3f133bbb3e9c27bb3930099b39004cdb37c7a6eb35e6d3eb34fd141b34b947bb329e466b321ab60b31ab171b2cb1f1eb2c66eccb288f19cb280715cb26b9edbb23c9f6cb23882c8b220f209b2178f4fb1fd5cf4b1efa08fb1d9def4b1ccc2d6b19548b7b1946d7ab194571db188b572b16f91dbb1350f68b0f3159bb0bee63cb08979b4b073caa7b06fc90bb065f525b01852cdafe1d89baf976ec5af946560af37f2dbaf2ddaf4af2da09eaef3f911aec3c96dae9730faae91c084ae86fcafae81f4e0ae7e7121ae6ff92bae390762ae342467
  | 6, 35 => 0xbad2d04fbacedc21baa62d62ba977527ba592f1fba4a1b7cba43c3b6ba1bb06cba0e3abcba0a7913ba012a8eb9f0cb6db9ef8ab0b9c9e648b9b52ebeb95b69f5b9414cf0b917a512b905b199b8c18c7bb89efff1b87246e9b86a4547b85fc833b849ee85b83e321db836c7ceb83503f7b82f67d7b7e3f456b7c9b7f5b7b77f4fb7a26f77b78ff307b75a9e48b72c2a12b7133542b7009901b6e64ff3b6dfcb12b6d43516b6cee3e5b698f979b667e081b631ab8cb6316f06b624ae32b60c8546b5e36fa9b5d95ed8b5d700b0b5d46629b5aacd85b5a94c83b59faec6b5745175b55f90c3b526d434b5161febb5096131b506b8bdb4efba77b4ec89acb4dedbbb
  | 6, 36 => 0xbf615625bf5724fcbf49ef73bf3ffd6dbf26a049bf229748bef6e244bef6bbdebeee9017bed0e5d2be9a6dfebe93b30cbe8e7eb4be735f17be6bb8c0be50a3a9be4430aabe1665bdbdea0979bdd19ad4bdcde876bdc97821bdbd3143bdad9d8bbd9a3b85bd7ffce4bd7b3a11bd7439dcbd7415eabd6e8511bd69041cbd6438a2bd48755ebd3f2f52bce6b957bce0345abcdf7e7cbcca4becbcb89b76bca39cecbca00a6fbc6fc3a6bc6659f2bc5de830bc4930e7bc40e524bc3449a1bbe8a803bbe85628bbd36d80bbcedd46bbb3a55bbb9cafb3bb9650ccbb92b625bb901910bb89ef26bb8346b9bb7128fcbb51f7b6bb2a0454bb199ba8baff13e1bae4845c
  | 6, 37 => 0xc4ada023c4a2dca4c4850152c45bf4c3c45accabc4583017c4360e58c4200410c40bb2c6c40444c6c40078fec3de8bc7c3c8107bc3b31784c3af935cc3ad862ec3a61866c3a0b0bcc38e3be5c3805d89c36a6c1dc3529bcec337cf12c324f488c2e1d7c3c2deca23c2dd0294c2cace5ec2978cbfc2787991c2349dd2c2097423c202db82c1fe19b9c1f815c9c1cf682dc1a4646ac1a38001c19368cdc190b787c1874da2c16df249c16a9018c162bfb1c1479a93c145c31fc1388ec1c12a16f9c0c60f97c09b32f4c09163ebc08d16f4c0830c60c079044dc0644920c0450365c0015c31bff0c3c9bfdde6c6bf8afe1fbf7ad603bf703163bf691870bf68a3f1
  | 6, 38 => 0xc9cb36d2c9b5ab8bc99f5e16c99ac18cc9963ddec97494eec96f9096c961505cc95e3bcbc955808bc953f5b7c94d783ac911a2dfc90cd1f1c8ef73a2c8dbfc33c8d303fac8cdb91bc899cc8fc86a6c4dc839cecdc8347045c8159119c7f217e2c7ef212ec7d6d248c7d51fe9c79073fdc78c35fec7798bb4c7357293c72a48f5c71db67cc70ba1b6c6ee1721c6e54ad3c6d38dfec6d3823ac6cdc6abc6b409f6c67d57b8c65e5e49c65bae46c654d382c652cb01c63c1762c62e5fcdc623b19bc622c40fc610ff2bc5ed1dabc5e79bc7c5c8ef4bc5bfe7b2c5b7e048c585da8bc5765d35c5650da6c54ebf28c5343d9ac52a5d60c5159d4ec50f3c89c4b2b57f
  | 6, 39 => 0xcefb8e08cef97747ceee88e3cee1cec1ced31a45cec739efceb3acb8ceb3684cce9eb055ce76e155ce679233ce42356ace121150ce074b4acdc2bcc3cdb5e24fcda599ffcd9957e6cd7a0311cd6845f0cd63cfc0cd28ee0bccf7affeccdcf0b3ccd64679ccccc74bccb5f352ccb12295ccb0ae64cc89d4e6cc6cfe38cc498e59cc329e1ccc2d8effcc1e96c7cc0cac6acc0575c9cbf30e18cbe851c5cbda2f37cbafd1d7cbab54a4cba75baccb9a1134cb99f6e5cb745218cb444273cb174165cb149e5dcb10fc3acaf6e469cad33f65cac64eedca95645aca950e0eca675e73ca64c43eca627070ca4f5161ca42ef42ca3d00a5ca29c634c9f8bf8dc9d89cda
  | 6, 40 => 0xd41cce2ad3dee363d3a5986ad3a31d1ed3769882d3558511d34e22e6d32c43b3d31ab4cbd2fbb8dfd2ee6a61d2dcd9c0d2d9a2e3d2d1e546d2d052f1d2bc801fd29c01e0d28924ddd27d9603d278b846d2746b3ed26c48ead2664e04d24cac16d236b41fd2159ad8d1e4edcad1b9e602d1aa087dd1a72e29d1a1ac8ed19f926ad19e2dbbd16b802fd169199ed15d5c66d1072c8bd0edb239d0e075ffd0c5b47dd0b4b40ed0ae5eebd0a61432d0a21db4d074cd0ed06efc25d06eaaa9d06a9620d0646d69d0517295d0435baacff254fccff00f3bcfe414cacfde27a2cfc8626dcfb479f1cf31c6f0cf2f6c86cf19b66acf16a1fecf12e2decf083cc2cf07de02
  | 6, 41 => 0xd9f4b44ad9c8f493d9c5cc9ad9ac18a0d954bc88d92cb341d9287b16d91688eed913ea21d909bb09d906ec5dd9034bbfd8f499b6d8ed3bb4d8e02b66d8c02ecad8848f65d87898ead8717faad8532c02d847f878d83a19cdd82f0282d81a59c4d7f59488d7f12777d7ebff10d7e1f836d7d90a01d7cef697d7b3355cd7aa78aed77a9176d773bc22d724c929d71e4edad6e51ef4d6cca7c7d6a3d204d69c5789d68ccf37d689c9ded67196a6d6362ad2d61f964fd61b9fd0d5eb6d43d5e67e20d5e5df73d5bb774bd5b69a24d5a1704bd58b85a2d5646060d5606a94d54a54b4d53d1dbfd4e3fb44d4d3c4aed4b84b5ed492b436d47c51bdd45b055ed4413a84
  | 6, 42 => 0xdfbe8637dfbe764adfbcfb42dfa9c340df9f7bd0df958242df83a8c7df56bb39df4b5b42df4a12aadf44ac44df2e4611df2574efdf1ad88bdf18d9b7df006119dee82b9cdeca1d9ade66051bde35133bdd887eb5dd86bfafdd54fb81dd427fd2dd336b42dd19ba99dd087db6dcfa7015dcf315ebdce14001dce0ec51dcb34d4cdc566337dc2f830bdc16e524dc164534dc0a215edbb35c0cdba20d3cdb829080db7e3aa9db74171edb6cdf4ddb67633fdb5e223ddb40f819db161103db16015fdb0514d2dafc60c6daee2f74dae53cbedac7a095dabdee51dab84a1edaa4d0f2da8e75c0da76447dda63f538da51bea1d9fd1cded9fb467ed9fb1b7fd9f620aa
  | 6, 43 => 0xe3bf2c82e3a4295ee39c65ece396e8cbe386fd52e3681ef6e367cc90e365e1cce35fd131e3590dc0e34db59be333ffc1e32830f0e30c7581e30b98c2e306782ae2ec1f60e2b0beb6e2925aebe2914ad1e280c7cfe274213be269ac95e24d053de244ae8ee224e599e21a54f5e215b717e1fbaccee1f722a7e1e9ff05e1d0b582e1c28490e19c2308e171512ee1700e8ee161ea92e1339c92e116a3aae104ec55e0fe9370e0ed24d5e0e30077e0de2407e0cb0de7e0c6ce68e092cafce088f1fee0826266e07d615de068f562e063f50ae055cfe6e052cecae04eb071e049b47ee0277522e025cad2e01ffb1ce01c8bbce0049949dff181e1dfee671cdfde82d3
  | 6, 44 => 0xe84abe1de8267f0ae825c2b3e82531dfe81a1bfae7f91820e7ec662de7ea980fe7e157e4e7db77c8e7cadc98e7c9c6e9e7c785c7e7b0421ce7657b80e72ea5bbe7174d9de70af4f0e704bfbce6e7a113e6daefbde6d33671e6c63b5ae6c0e03de6a499a2e682993be67eaa31e6785c65e6630f0ce6526d56e6476eb6e63d31e8e624b88be6086e6be5f9e697e5daaf35e5ca3b00e5a5d4d1e57b74ede56364e5e55afe16e548cbefe52822e2e4f310d1e4d8d795e4d86888e4ca4b6de4a2689fe48be301e4886ee9e485e97ae47607a1e46fed0be4656f2be448bf6ce421ebe2e41a9ecee40ac48ae3f8dd58e3f4a15fe3eab264e3ea4890e3d43b32e3bf9d50
  | 6, 45 => 0xedbfaf00eda506f5eda2ad2feda25649ed923d0ced81a6feed4c19f4ed38c431ed31e586ed23023eed144986ece6a698ece06d0becdf0f40ecd83f54ecd7ff5beccd1608ec9e4d77ec87d854ec59c9fbec20dd5bebfc22ffebd9222aebc0b5cfeb9771fceb86a4e2eb7f9b3ceb58dddeeb567214eb4f1919eb401cc0eb1e5111eb140ae8eaeb7bacead5e656eaad6d28ea9977b8ea49fa77ea433772ea235c11ea157c06e9eb82dde9cfa6e0e9b28e85e98ff097e9892714e9847e44e971486ae9615c2fe95a4d6fe94ea38ce920cafae918696be8ea61e3e8e56208e8d6afc8e8d5e38ae8a151e7e8a07544e895e5b5e88bc70fe87f39e8e86e6a1fe8599fd5
  | 6, 46 => 0xf29d50c7f289c0eaf2833e46f269c44ef2649cabf25dc3abf24c4cd0f23fe1d3f2296a6af201f950f1d9476ef1b74a1cf1a7f832f173dc6af171a8edf110a79ef107892bf104be39f0f1569bf0b3eeb2f0ac3792f089bec1f0563703f0477c89f03e7c07f039fe4df0209cf9f00eb919efeea056efcb2421efae20c1ef9eafefef9b2925ef84ec3cef78b04def75e924ef6c4e0def642440ef56ffbcef551ac0ef43ce8fef2f6609ef1aabd7ef0c2ad9ef07ba6feefd999eeefaaf3beee345f8eed60b82eed4edadeeca3b67eebfd1cbeebbd64feeb01570ee81b67dee64a8f5ee5b9354ee56aec7ee45bb5fee3ee62aee0dfa99edf337f3edc5fd33edc418cb
  | 6, 47 => 0xf8181d18f806b7d8f7efebfaf7ec0748f7e1af80f7dfb9faf7d22833f7bf1be4f7a70d12f79a4e5df76015bdf744ac98f72cebdff70184a7f6ed2de9f6cd8b78f67e6768f666cbc8f661939ef648f7cbf63d6954f5f775baf5f3122bf5f1292df5c08549f5c0234df5a478abf5795aecf5480838f53cdfbdf51e0313f50a7b16f4e3421cf4cffe1af4add34cf4acf79df4a3a5d5f47ae43bf477cbc4f4706f4ef46fa338f465cacaf45d2b14f454193cf443bd25f43a658bf41edbfdf41b4ca5f40f1a38f40efcf2f3e5f93df3e2f150f3d41f82f3b5f75cf394e59df3885849f359c247f34123faf3372446f32bc1eff30b08dff2cc0db6f2ab36b6f2a97a87
  | 6, 48 => 0xfce6de2bfce5ccbefcc6183dfc750c48fc744bc7fc57f439fc5686e3fc454922fc34652bfc31ce9ffc2c8949fc195c4ffc194177fc1794f5fc0fcdd0fbfd8da8fbbd7e11fbad1727fba87f4efb978255fb8a4b18fb5eabb3fb5b1c5bfb52a5aafb4886cefb2c8681fb2c8598fb1cf107fb0ad37cfb069786fb056f5ffb022ba8fafd080cfac3babafab08b71faa953b4fa8da8a3fa8c95fbfa8bed20fa787859fa693749fa656ba9fa4aa531fa316f36fa152feffa09e84cf9eb2e5cf9d4f6bcf99b0f31f97aa5a7f97a7ad8f96c7e2ef969fbe2f95fa48cf94d20d1f93adfddf9376966f92e9eb6f91ebfb6f917c882f90c5637f8e8b267f8bb177bf81f4178
  | 6, 49 => 0xffa7b2b7ff9ef319ff96dfd7ff855c9dff780cc0ff76e33bff6ff2b2ff69d877ff5f112eff3c05cbff33166bff32f390ff220f0bfee8895bfed9031efed8cc66feae5fd1feac05f8fe9fe573fe8d3c8bfe7b459dfe68dfecfe499e36fe2fa57cfe2d0958fe126be7fe0a6676fe02269dfdf9fa98fdc51040fdb7faf0fdac6673fda19d74fd5d543cfd59a49cfd4a432cfd4837acfd123ab5fd0083f8fcf895a0fcf769ae
  | 7, 0 => 0x1216081511a81a81118d17b11177bcf1114b121010f5808010caffd9105f9bcf1048d958100d2640100a5de30fcbce680faeeb520eea56dc0ea0e5d50e4e26080e4920c70de422fe0d8cf9ff0d763ea00d21889a0d0921c70ce010510c9b499d0c5657530b7223d10b1030610b07501d0a8e4c820a2ca8ba09e42ab009be525c095d8e7709119b5f08a6a9c7086317ae080638340790033e072d9590072bbdb9071449c306d8ea4106124c830591d377055cd66c0543a88604ce6279047a2ae204430d3c040b6f3303eddbd703dc53e603c969920270b44d024aaed401ec7d3301d649250174be5a0140517a012ef42b00ad6a6d00445e29002471480019b970
  | 7, 1 => 0x1f8b4e681f29c2ff1f04e7601f005cce1ed5b3871ec323be1e9fffea1e9765ec1e8ce06a1d781eda1d7664661d7537d51d179d621cd9c2571cbc6e9a1cb795e41ca72cae1c62d89c1c62056f1c5eac921c1c39551bcdb9d41bc6ed7b1bc1582e1ba7ba601b1985b61b0945681ac7017f19e2ee1b19bda8e919b539ee1993c4a319773af619709d9f1935c2ad1917df971905e09018f8f58318f3d986183cf5ec18108453180207cd17d6805117c8d98317b1a60717a78d7117920750176e82ba1766152816c581c8169343dd1596f9cb15803d5e1540ca3914e910f014ca4f321410770713e5b59a13d4c3ef13ca69a112f8c3e012a4173612376b40122829e5
  | 7, 2 => 0x2f14051d2f0f476b2ee650f02e41ee062e04acf82dafe4b02d9216a72d8639682d14677c2d0b83fa2c986d552c0f955c2be100c42bb68be32b455bde2b2e4d712ad1a11b2a9ec77b2a9945e02a69b6d82a5dda122a11533f29e7781e29d1ad1e29b9f886296b2a292966957729490be728fa540428dd602f2871ebb1282bf17b280e3b50280a7c30279c8b0c277dbe2f270a036c26ea0a7c26cb1e1e25f25ad725ef495024eaa76a24b0e14a24875ca8243673592404bbe823dced7d23dbdfb32306bd3122f058df22c544e82227433a220841da21804dc4216983a02139f5ef2130870c21074e46207bf909207238df206ed5aa2047f69e202a764b20154fce
  | 7, 3 => 0x3e1fbc343e0e4aa73e06536c3dbdef9d3dabee3d3da52a5f3d91ae963d8564c03d5d087d3d38f0303d13329d3ce57e703c87dd603c5fb8483b78612139e40e3f395044ab39453b2b391d642438ee1fb138bcba6238b001f2385e4bea3832c404382d64383810730937b3dcbf37717102375633fa3715bba336cadebd3698091e36882b9436556bd23613d20435ad99f935aae69e3588a6fc357082ff3518bc4634eee59e34a4666b3419f85e33191681331619ca32c08de532b0395332a636ca32a3b1f2329d0956326c4fe8325b910d325007ce323bc505320b837332016dec31ed859c31c4b291319c8f7131012bba30c3e67630b585522fe8b9722f692ff8
  | 7, 4 => 0x4d0f68634d04cf514c9bd86f4c657edf4c5a60264c2ebd984c04537a4ba164b24ba01e7b4b5c35fd4b43e6224b36d1f84adeb0fb4ad0e0c04a4d2cfa49fadcbb49f0aeee4947acae491ccb10490d4c9248f4e7a14892c277488c74a34868052e470a531346cc7f9e46ac07c8469f8f3d4689d65e4679405046757002464a3f0c4629113f4612183d45cf6f5245bb4b2b457f5975455c08b9451ac6014506cf2444761ee243fba86743f3233943db926643a5067a4351393c433de132433d73994335c3fa430409eb42fbfb5042f635cf42d7f18e42c83aa6427da1ec427c17964251e6c141b4620d4197ba1140c6f6b93f0007bd3e9f242f3e9d6e233e6f5a42
  | 7, 5 => 0x5d2c90255c9924c05c8defeb5c53464c5b96892a5afffa985ae7f4795aa99f0b5a5889ea5a1f384559b1a5a759970d945952ef9f58ddde7b5856aa805852893e5850e57558274cd157d01e8c57a26a5f57977ec55792f894577b92a9576c39c3574c720b5690ec3b5690a35356708a165652a31655e534d955a739675507672254692aec5452b5ad544cc37354093bba53b3f4fa53a54e95538a5ef65363d64c534f13c452c11761523824545213ee115170785d5142cddf51314e3650e3a09a509ea6645086df0b507167555069bc474fa0cad84f8776154f6f3e164f40911d4f3502a64e9c11fd4e4222c64e14caa94e13c9394d4bb28e4d3a17874d11cfd6
  | 7, 6 => 0x6a81d24e6a40f8b669fe99f86945fbde693a52bc6938afc1691847b1690ffd15689a233d6882830867b44d07679212476748fa00670febc6670f7cb966ff5167669806a36675fdc06669455066267a51662297b2661921ec660f146365ffdc4465556d19652fa3e264bdeab864ab356c645c6af56425d0e864230d176419be5b640fe8196409d0e96407c9b363f81cbb63a722bf6388fd3b63321d226325e0b16320ab1b62c9df2d62b45854629fff50629d5b7f6256236361e96ec1618dcf6a61732010615fd49a60f64d096039b08f5fd8adcd5fc3080f5f84f75d5f6a7f735f2a2a1c5f059e3d5eff940f5ec09ab15e8f17175e82d10f5dcbfae55d4d2534
  | 7, 7 => 0x7950f545793666417915795b78d3bf4b786d45bb78478fc57800ab3077f7997a77e0c02b77bc659c779eba8a778eff3e7763b28c7758343f7733219976f41e5376d14af1767ad15675cbf9ce7549a52b7492a6377491961d74390d8173c1155e73bb7f71739aca6a736235de731c3350729075e8726ed4487257b12a72449cf57235632071a67c37719a2dca71845d4e71433f0a709f26c3708ed3a2705f80a26fd1ab766fca301e6e7cff466e4e8ae06e0a6caa6dd2901b6db553236d99689c6d879ef66d58f1a26c5a70426c4a20b76c406f726c0936876bf1dd696bef1ecd6ba1a1186b9161a06b4fe9576b164bdb6ada3db86ad789756a9646bd6a8ca27b
  | 7, 8 => 0x868b154b863babce85f56c6585cd4c68857d6b798510a7bc84874c8084456be18428f05a837e1ca882eeba9582c633ca82a35357822fed5581d7120081d6074a81a0eca8817b7a9b80e5740280e3664080d656ce80b259ce809865ae807dce3280251fc7801e18e87ff07cc67fd959a87fa060127f8c66e57f838ace7f6b08ef7ef5f0e77eae91037e8342467e639d7a7e20cf417dfb276e7df458967df138f07da285497d92308c7d89b9db7d50b8437d4b9f487d1deb1b7d15ff187d0eb91f7ce6ec577c35d1d97c34a6717bfe56837bb37adc7bb1b9d87b3e8a0a7b36b1007b010eb17ac8abc17ab726ff7a8c125b79f7cf4879e1a33079b4a93c7962e062
  | 7, 9 => 0x95dbe43795d41f0895bb7c9a95b9eea395a85e9195274f3694b71df094776d7c945dba87943996fd93d2654a939fa35a939bbcdb931ebe98930631e292fdcce492ecc6f892540d6b91f66c2b91d19a0c91bde822918d6fbe916d5e25911ac7f690ecee5a90ecca7690e491de90c58a0a90b3c27790999a7e9039fc5b8fb5437d8f4d05248effea828e6110748e35b6ab8dec098b8dbe555e8d9e5cbd8d39189c8c8ce1478c8743928c69d1a48bb5f80c8b9e8bfc8b94a2a88b2b1af88b08465b8a97a7968a649c278a5dd7308a1bee09897fff018963477f8950541e893362568912082a88eff2ad88cc76d588c54398888448d4882a533187bad83486da872e
  | 7, 10 => 0xa431a428a3f8f0b6a3d4062ba3a36830a38a9f07a2eb4b04a2b495c5a2397d48a2394b45a20dc868a12d6506a0b36ce3a07e57aea05928a6a0380e8aa02817a6a00122a09ee59bf99ee3bf5e9ec802419eae4deb9e6e96d89e586a219e53e4879e4c1e879e26305a9d5b6a339cb6b9ff9c94d5f39c7b3cf49c7421ac9c617d039c350ceb9c200adc9c1503659c0142739b9d8a3d9b91cb5b9b76c2d79b4939199b1235009ae089319a4076bd9a23eee099cb1c5999ba6526999a00349989a4109977699999363be199164b2698e3ed3a98e34b14987ebb9f98317d8497d46a5997d0a16396f48f3296cdcf9196c89ad796c56a939671a06596474f5f963cd789
  | 7, 11 => 0xb3673293b3059fb3b2998b6cb275a364b1c71136b170b179b1325975b0a7c5dab025ab54b01a020dafd889c4afbba508af98ac23af976ec5af7b895faeee447aae39f5c5adff7387adda1acbad7528cbacf2becaac9ce7e7ac34e227abb3c79eab78d07fab6c2d3eab13d5e1aad25d98aad04e28aab0e09baa887cb1aa841639aa793f0caa42ef1eaa0bf355a9bff0a6a9b799e1a9b6b569a9b31632a9a2cde2a9239f2fa90a58b3a8fbbf9aa8d942eca8c5cd14a809e04da7f941d7a7dba0c2a7a48f8fa79e9ef0a72978bca6b7924fa6a04bc4a6962919a6883814a65ee6fca5f4dd4aa5d397d9a5a148c7a59371c1a5825085a548429ca4d93016a4a0bdbe
  | 7, 12 => 0xc09f9c82c09083c8c084974ec037d908c0238004bfbc6065bfbbf779bf22d453bf18f92bbf182b31bf14b2c8bed0e5d2bebf66eebebe9f57be8e7eb4be4a3920be1f0121bd7d9bafbd6e8511bd5f1e75bce0345abccfb5f2bbec52f9bbd66d1abb92b625bb515b7cbb311e90ba1e9065ba0e869cb9d93b43b9bfb245b9a0ab4db94de606b9420114b9197811b8b0812fb8901199b875ce63b86f08e6b86b752db853971ab8137917b771ece7b7133542b70248b5b6ff513fb6cd3d62b6b7ab8bb661291bb65febeeb65a762cb646e8edb63ff792b6124365b5d46629b59c86f3b58b6df3b52fe4b3b4efba77b4d444bfb4ab1163b4491df3b448b4a8b3c73a14
  | 7, 13 => 0xd09fb404d05c61bccff254fccfba93a6cf90e6c8cf85dfe4cf345829cf21ede5cf11e75acf083cc2cef2dfe0cebec51dcea6ae6ace32e14dcce63624cce45d33ccbf7fa1cc877899cc3faac3cbab54a4cb16889fcad33f65ca8aba9cca79a586ca61dcd8ca61b66fca4ebe1eca055bc1c9ee5049c9c02640c9b74744c9a2d2cdc935f814c92521ccc899cc8fc86bc89cc840c67ec812572ac7d0537ec777b013c7672c3bc61783a2c612afe9c5f65da9c5eac0e2c5d8dcdcc5159d4ec514432bc4a3fd3ec48a34fac488faf2c4673a31c429007fc3de8bc7c2b02888c283c7dbc244a299c224999ec1e43bf5c19368cdc17b9d6fc143dc19c0f74c09c0e07b03
  | 7, 14 => 0xe104ec55e0c43cb8e09da3d2e049b47edfbcfb42df8e5964df533f46df1c2c09ded3e9cfde2f08e4dde74577ddd3eaf0dd98a572dd46f9a8dd259f75dc905c7ddc777c0edc62855bdbfcb839dbd5f6e8db9777a6db9413badb74171edb06a915dae18082da562b45da32cb13d9ee72e4d98b9850d987545bd8f37048d8848f65d87a3226d872402bd838c965d82f0282d82765ead8048941d689c9ded681480dd676da21d675b85fd65cfa79d5e7937ed569b211d5606a94d54a54b4d53fe650d52e88dbd520313ed4b84b5ed492b436d48802bfd3dee363d3cb1eb8d31ab4cbd26d35fed21ff5cfd20aa370d1c459c0d1aa087dd170bc00d1603445d0abfae2
  | 7, 15 => 0xefd07ccdefbd2108efbc964cef75e924ef5df852eec31b09eeab3ce4ee94f64bee681292ecf00231ecd3174fecc1d01cec76612bec591026ec47c212eb93045eeb91387beb41d612eb18aa80eb01331aeac3199ce9122d8ee8f5bf9ce8bd7e99e8a151e7e8917277e88bc70fe854822ce83835d2e8267f0ae8133f74e7ec662de7e157e4e75332cae7510cd1e65811b2e6442540e60c0484e5b0ab00e58bcf61e557cddde52822e2e4fb1b31e4ca4b6de47dfa97e479b24be47477bbe4656f2be44bfe1ee430e159e423f6e2e40b725ce3e20dbbe3bf2c82e396e8cbe3675489e343d8b1e343569be30d1348e1f5a7f4e19f4e5ee19e1df7e11cdd0ae10b8b91
  | 7, 16 => 0xfd52254bfd4cd55dfcf791a2fcf0a4a9fce5ccbefcde3c27fc8cedc7fc5fdeb9fc336ea1fc31ce9ffc2a5a77fbfd8da8fba9b10efb7103f8fb4886cefb0ad37cfaeaa8a7fac897fffa9ae3d2f9d4f6bcf92906faf90e6017f8b04fc3f89bec52f89b7128f8746d9df84b2063f805e098f71d80e8f703abe2f6cf34f9f6ac6ec7f5d4c601f5c26bd3f5c0234df594b7a6f5788437f557eb0df4ea8d9df48cc598f434caa2f434c944f37a0ca6f375c5a6f373a908f3601fe6f32bc1eff2ede6a1f2cd938df2c2b5abf2c17530f2649cabf262cfb1f2423e50f20ad487f1e181bdf1d9476ef1189149f0eb5010f0893b34f0664531f03e7c07effd4e4fefd3a77b
  | 7, 17 => 0xffd66a99ffb7f9eeff69f3a0ff17278cfda2187efd9edeb4
  | 8, 0 => 0xf2c2b5abc488faf2ac9ce7e79c350ceb8b94a2a87bfe5683726ed448661921ec3d5d087d282bf17b09119b5f040b6f33
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x18220901404c1202a2a004010130480a808290330040203
  | 4, 0 => 0x809824050030080ea264101000c01038298a4094041481a8a80103d010520600182204000000198020101d150020080180406c010080e0020100d14c0205a2a004010030080e8a80103800c01038298a4090130480982409015150020780180407013048080060883d0105206a020a40d4540081d8020101d2500207809824050130480a0060101d44c8203a020a40c0041440400608815010520680982405404148198020101d0105200809824054940081e00601018010510100182204002004128a80103d1500207809824054041481a9280103c04c1202a2a0040f4540081e02609015148020080180406c010080c0080881000c0103
  | 4, 1 => 0x828824014041481a9060903d44c8203a2a0040f4132080a026090151500200a298040a00434421824090130040203809824050030080e0260901514c020580882404004344220060101800c1102809824050030080d8020101c04c1202801804060000000a0060101d0105206a89904054041481a9a20100d010520080180406c010080e0060101c00c0203808824050030080e9220100d1500201001802074540081e808490050105206a020a40cc120480a02209010010010380180407001008068a80103c04412020020020f404148068082903000c1102002022050030080e8a8010380105106000802070030080e0060101d0105206
  | 4, 2 => 0x822054041480582209013004020300000005513208080020082515002078018040748104802026090100100103a2a004014540081e8a80100400c02030018220540414818008088130441202801804074540081d8220901404c1202a2a00400000000180082883514c02050021a210c010080e8a8010030040203801804060041441a8a80103c04c1202608824040020040e8a8010380100100809824050130480a026090150105206809824055132080a8a6410141441200a020a40c0040040000608810010110280180407454008068a80103800c0103600804070030080e0260901000c1107801804060000001a0260901404c1202
  | 4, 3 => 0x2808690050105206001802060040440a106410350105206
  | 5, 0 => 0xa21824000042440800200808000000000202204000000080000001000000080000000a00300414008008300000003001822040000000c0080081800000060020a20000000002884090080041102a488040345300814006008180080103a8990404004004180080881514802000010a2048120080400800800010d1050020a20e000000040000001d30812010000000c81200800006288200100100a020a4020041441c0084880000801030021220e004044080000001000c1102000000060000000ea2621000010010300202205404148180062882d0105201a0212400000000200000000d150020080080403454008000060883b14c4200
  | 5, 1 => 0xa0030441ea264101800000050020a208002044080000004000c8103a2a004000040041c0060881000000036098040000414418006008252041200a2980401481048000082883525002000018220e000000080000000800000040018020600204408004288100081102801804060041440000628828000000500000011454008000084883d150020100080206004144000060082501052000020a20a0030040c0080881000000050000000a00424408000000400041102000000060010040c0000003001001030000000d501048040082882d010520182882400004004180000001800c0103002002020040041c0086882b0040203
  | 5, 2 => 0xa2a004020030440800000004004020100100207404148040000003800000000020020c002044080082882800401030010a2040032040c0080881000000000000000e000000200000004000c0105a8988400004004068860900800000000008220400000008004288100000007002002080000001a0060101d14802000020020e000000040000001404c120200202204004144040000003d40812010000000c0000000e8a8010000100106001802060020040c0000000000000030018a20a0000002000200818008010400000004000000180000003000c110200000002000000140042080d14c0205a020a4020030040e9a40100000c0104
  | 5, 3 => 0x202204003204098a6210000000008429084020000001ea0031008000000500202204000000180082883000801040010a205502048068082903000c01040020020e0030440a8a801000008510480080403481048028a80103800000040020020600000004006088100000001000000040000001800800830000000300200208003044080040080400c020300180208004044080080081d24402010021a2000040040c00000028008510200000004000000080080081800000010020020800400404000000100101102a020a4000041441280829008000000600000010004004040060081801001030000000548304800000000200100103
  | 5, 4 => 0x1802060040040c00628828000000342908403001008040000000000c51040020a20145400804008008300000000002002014d2008040000002c24c82000020020e000000140084083000c1102a6880400002044080060881001051010020020c00414414000000200000003001802070030080c00828800000000000202204004144140000001000000070008020600414400000000380000000000000100000000ea060900800c1102002022040030040c0060881000c010300212200000000080000003515002000020a20a004144140060881000000030018a20800424400006088100041102000000040030441e0260901404c1202
  | 5, 5 => 0xa418240e000000040080082800c0104a020a400000000080080083800c51040000000f45400800000000180085102000000080000000c008288200000002429084000030041000000038000000642908402004004100062882000c110200202204000000000020081800c11020018220400304408000000400101102a800c4020030040c00600820000000000000004000000140000000d3500200a020a4000040440800000008010110240900400000000140000002800000020020020750018804008088100000001000000060040041400628828000000500000004003144108220100000000020018a208411008028a6010280100104
  | 5, 6 => 0x200209452008000000001000c01030018220400424400008288300101102002002060043441400000020000000200000003510088000000003800000010000000800400418000000180000001001022040000001c008088100105101a418240200424408006008251480200001802060040440aa262100000000070020020a00414400000000000000003001802060000001e8a8010000109102a020a40305104800000000380085102a4182400003104040000001c00c0203001822040040040c000000280000003a2a0040000000014008008353480200809824040041441aa060900801011028098240540414800000000180000006
  | 5, 7 => 0xa2a00400003144100082880000000030018a20800434414008008000000000a408240000300410008488000100101001822040000001c0000003001011020020a2000030040c00828838000000200182205013048080062083510c1201002022050030080c0000002000000040000000e0040041e90209000010010300182204c010080e922010000000006000000040000000c00608810010110200180207513208080000002d15002010020a20a000000000000004001011026499040000404408008288080105107801804060040040400600818000000880982404004344000060081800000020010a20400000010000000200109107
  | 5, 8 => 0x80180406c130080400808810010510480180406004144000060081d0105201a2a004000000001a8082900800000030020a2080000000d8020101800c81030010a204003044080060881000c0103000000080020040c0060082800c5104a020a40cc9320802a02090080105100001822040010040c0040082501052060018a20a00300412002010080041102000000100000001c00000018000000000080206000000068a40100544842000020020600414404008088153081200001002070030080c0000001001051050021a211512008010a421000000000700080208003144168082900800c010300000007404148000060081d0105200
  | 5, 9 => 0xa0000000a8860903d01052010020a2020000001c0082880000c110200000000c1104808006008180100103a4182400000000000020082000000060000000200104408000000180081102a020a40000000014000000400040103000000020042441c0000001400c0203a2a0040e0040440800000010008510280080402003004140060081a048020000212200004144180000002000811008298a4080000000800600825108120100202204000000080040081800c01030018a20a003004160a20900304c0200002002030030080c0000001001051050018a20a003044080080082314c4201809824040000001e026090100081102
  | 5, 10 => 0x18820c00100404000000300080104a020a4020020040c0000003d20c120000200206004144140000000000000070018020600304408000000080101102a29004000041441400600820000000364990400000000140060082800000020020220551100800008288280101102a8880400004004040000001800000070000000745400800000000000100103a020a40d05104800000000354484200a2a00401491008058a62100801011020000000a000000198260100d15002000020020f454008000000001304c0200002002060000000c0040881000000050000001000000018000000352041201a020a40200400418002008180000000
  | 5, 11 => 0x202204000000028082900d010520000202204002144080086882801001050000000800104408002008200000004a2a004020041441c0080080525002000000000685210800006288200000002000802060000000c0000001d14802000019020441100804006408180000007000822050d3048000080081800c1102000802080000001800000030000000600202204003204180000001534802000000000e00000008004288100000006000802060000001400428810000000500202204003144140080881534402010018020600104400008288353041200a818240200000018000000200000003000822040032040c006288280100103
  | 5, 12 => 0xa800c4020000001c008408080000001409004020040040c00000030010110200000006004044080080082000000030000000a000000200042881000000040020a2000000000e8082900000c0103002022054c1048040082883d1500207000822040040040c0060082d25002070000000c0040440aa003100d010520600082204c93208068a801038010510500080207452008000000001540062010018020600000008008008000000001000000060040440a02209010004110240900400004044080080083800411020021a20000300410006088151500201001022054041480400608830000000200202204000000000000003000c1102
  | 5, 13 => 0x5512108029020900800c010400180206002144040060081d4484200001802060031441400800820004110200080208004144180000001d44022000020220400000012a201100000c110200212200000000040082882d01052060020a20c000000028082900800000020010a2040040041ea201100000c1102001822000040040c0082880000c110200202205051048000082883800c010384908400004044080060881000000060000000e0000001e8a80100800c110200200206000000128082900800000000020020e00000020008288380101102828824000000000e8a80100c04c120200200208003044080060081d1500200
  | 5, 14 => 0x20a208003044080082883800c01030000000e00000014000000300100103828824015100880000600828010d10500000007013048080060081800000040020a20e004004000000002001011020018020600320408000000300081102a2a0040e0032040e8a801008000000000100207404148040000000801011020000000a000000140042881000c5105a69004000000001a026090100100100a020a403454008060020100800c5105a298040a0000001c00000038008510200202204001044000000002800000060000000e0040040c0000003d20c1200001822040000001800800830010110200202204c93208040060881000c0103
  | 5, 15 => 0xa020a40c0010040c0080082324c820000202204000000200082883001001040000001000000008002088100000005a2102400004004000062882801001030000000a003044080000000000c11020010a20540414800008008380000001a02124000041441400800830000000300190204004144119264100d1500207801804060043040400000020000000380982404000000140080881324c820000200206812008018260100800801040000000400000020008688280000006000802060000001290209008004010300200206004044080080881000c11020000000c0030040c000000100000006a610240200400410008288080000007
  | 5, 16 => 0x200207404148040080081800851030018020a0040041c000000400109102000000100021440a9060900801011028098240549400800000000052440200001002090030080c0000001000c010300000000000000068082900800000020020a200002144080040082514c0205a6102402852108040020880000c81030000000800404408002088100101102a6102400000000140082883800c01030000000f4041480000848810000000200200202000000180060881414c520400000009454008050a42100000000070020a2080040041c00608815408120100200206000000160060101800c010400182204000000080000001d1500200
  | 5, 17 => 0x42908402c53108000000000000c110700182204004044080064081801051040010a204003044080060881001001010010a204812008040060081800c01040020a20c004004000020080800000030020a2020030040c00808810010010500200206003044080040081800c51050000000a00304408008688451500200a020a40c002144080082882515002000000000e004144040000003000c010300080206c53108068a4010000105105a60824020000000c0000001515002000000001140414804006008200105106000000074540081c000000100000004a2a004034540081c0000001000000060020a20c00414414008288300080103
  | 5, 18 => 0x2022040040041c0000003d01052010000000940434800006088100100101000000100000000c00000015010520100102204000000180000001414412000020a20a004144180000003000c010300202204000000000080081800c8102002022040000001c0000001800c01030000000c000000080000001800c1102208804020020040c004008253480200a6880400812008000000004000000000000000b454008040082880000000060000000a0030040c008008180000002a41824034d2008040080080d150020700180208000000040060881520c1200800804020000000c0000000000851020008220400400404000000180000003
  | 5, 19 => 0xe0040040400000028000000600202204000000218220901400c020300000010003044080080081801001070018820c003204080080080000c0104a2980400000000080080881515002000000000f4540080000000038010d10500000004003004129a4010080100103a88044000040041e9a40100000000070000000600400418008088100000005001022040030040c0042881000c11020020020a0020040d024010000105105000802080040040c0000001000000020020020c00400411824090151500207000000028120080000828828000000240900402c93208058240901001051050020020e0030040c000000380100103
  | 5, 20 => 0x1454008000000001520c12010020a20d4041480000000018000000600180207011048080000000000c110200000008002004100060081d3480200
  | 6, 0 => 0x600300404004008080000007a6102402000000080000003001051000020a20a0000001800000038000000300000002c5310804000000100000003000000060000001c0000001000000000000000a00000000000000180000003000000040000000c0080881000000050019220200400404000708080000005000000060020440000000028000000800000000003244000000000000c8102002002020000001c000000300000001000142000000001c00600828000000500100206000000080000002801051010018020b5010480400000010000000200000006004004040000000800000040000420081200804000000451500201
  | 6, 1 => 0xa2102402000000100080081800000020000000c0041441c0000001000000020000000c0000001c008208080000002409004020000000800600818000e10000202204000000080000003000000040018020600300400000000380000007000000060000002000828800000000200200202003004129220100000000030000000600400404000000380104101001922014041480000000020000000800000002000000200000003800000020000000e0000000c0000003800000070000000a0000000c00000040000000100200206000000080000003800c51010000000c000284000000003800000010010a20400000014002088000105100
  | 6, 2 => 0x40041040400050800000000400182204c93208000000001000000030020a20000000014000000353440201000000060041441400000028000000700192202000000100000001000000020000000e0041441000000028000000100000002000000080084880000c41000001c202000000140001080000000050000000a00000018000000300000005a8988400004144040000000801001040020a2080040440000400818010510000000006004144140000003000000030020020e0000001c0062882544842000000001000000020002088080000007a4182400004004040000001000000030000000200400404000000300000005
  | 6, 3 => 0x1c20000000010000000400000008a020a40200204402982090080000005000000060000000c0080081801001010000000a0021440000800820000000600182204004144180000000800851040000000600000000000000100100103001822040000000c00000018000000300180208000000080000003800000000020a200000000000000001800c51000000000a003144100080881000121000000000400038404000000280000003000000000000000400800838000e10060980400000000200000001000000020020a20a0010040e9020900000c51040000000c0000001000000000000000200200206000000140000003800c8100
  | 6, 4 => 0x4200003044090240100000c0104000000080031441000828820010010100180206000000140000003000000030000000600000018008008080000003a48804020000001c00800808010510100000006000000080082883000c01010018a20200000014006008180000005001802080000001c000000280000008000000060000000c0000001000000020000000c000484029020900800000020000000600300400000000100000006000000020000001800000018010010000000000004044080000001800c110200000004000000080000004000411020000000e0042440e8860900801011020000000e0000000c000000380000005
  | 6, 5 => 0xa6900400004004040080881000c110100000008002044080086880520412010000000400100404000000280000002000000040031441400600800008110200000006000000000000001000000020000000e00000008000000100000007000000080000000800000018000000300000006000000140000001000000020020a20a0000000690609008010510142908402000000040000001000c81010000000c003144040000001000000030000000c00000008000000280000002000000040000001c0060881000841010000000c0032040c000908000006101000000040000001c0080082800000080000000600000008000908000101102
  | 6, 6 => 0x60000000c000000200105104000000040032040000000010000610000000008000000080000000800000050000000600018400000000200000003000000060000000800000010000000300000000000000000020080800000030000000c0030440000000010000000600000004000384040000003000000000020020a0000001c0080081800c51040000000c0000001c0082882800000030000000e00400400008088100000003002002020000001400000018000e100000000040001840400000028000000800000002000000000000004000000060010a206000000080000000800000020020a20e00320418000000200000006
  | 6, 7 => 0x6003004100000002800000020018a20a0040040c0000003000401030000000400000004000000300000002001802060000000c000000380000002000000080000000800828800000e1010000c2020000001c0000002001001070001c20000000014000000080100104000142000000001c0080881000000070010820200000018000000200000007a88804000000000400400800000e101a2a00400000000100000004000c01050020a208000000080000001800411000000000400300414000000380000004000000080000000c000708000000003000000080000000c0000002001001010000000400000008000000200100101
  | 6, 8 => 0x14200000000140000001800000040000000000434400000000280000004000000100000001e982090000101102000000100000001400000018000000300000010000000080080881000000060000000e0000000800000010000000700000010000000080000001000000060000000400424401024010000100104000000100040040c0000004000000020000000c0000001c00648800000e1000000000e000000140000001800000030000000a0000000c000000180000002001802060040041c00608810000000000024200004004000062882000c510500000001502048040060082800000000000000a00028404000000180000008
  | 6, 9 => 0x142020000001400208810000000660980400003044040080080000c1102000000060000000c00000010000000200212204000000000080881000c1100002002000000000000420808010c1010020a20c0000000000000028000000000000004003004169a40100800000050001420200048400000000300000007000000080000001800000010000000700000004004144000080080000000040000000200000018000000380105100000000080000000c0000001000000000000000c852108040082880000000010000000e0000000c002008180000005000000080030040c0000003000000040018020749300804004208080105101
  | 6, 10 => 0x20a2020032040400000020000000300000000002004040000000800000020020a20000000010008008280000008000000060000001c000000180101102000000060000001c00828800000000200200200000000140000001000801030020a20a00000018000000100000003000000055001880400000030010010100100206003044080000002800000000000000e0032440400000020000000700000004000000180000003000c110200000008000000110a42100000061000000000600000010000000380000003a81024020043440000000000010510700200200004144040060081800000020000000c00000008000000100105100
  | 6, 11 => 0x20041441c0080083000000040000c202000000000000001204802010020a202000000140000002000000000000000c000000040000002b14c420100000008000000080000003800000070018a20945400804008008000105104001022000000000c0000004000000040020020e0020440000800808000000000004202003004100000001d1480200000042000000001c000000200105101000000060030040c0000004000061010000001000000014000000400000006000142014830480000000020000a1000000000400000018000000300000001a4082400000284040000002800000030000000600400418000000000000006
  | 6, 12 => 0x10020200314410000000300000006000000000000000c008088100108101a218240000000008002008180000004001922000000000c0000000000c110200000008000000140001080000000020020a20c0002840000640800010510100200208000000080000002b24c8201000000060030040c0000001800000030000000c00000018000000200000001002002020000000c0000000800000060000000a0000000c006008180000000002002060000000c0000001001041010000000c0030040400000040010510100014200003144140082882800401030000000a0040440800000030000a1010018020600404408000000180000002
  | 6, 13 => 0xa000000100007080d34402010010a20400000008000000180000006000000060041441aa22010000000002001822055030480400000010000000200000010004304040060881000021000000000a000000140080080800c0105000042020000001c00000010000000400000006000000000000003000411020000000c003144140000002801011020000001000414410000000100081101000000020000000c00000010000a101000000040000001800000018000210100210202000000000000002000000010000000a0000000400000038010c10100000006004144000060082000c01030000000600000014000000200105106
  | 6, 14 => 0x20880402004144140000001000000020000000c0000000c000000280000005000000000000001000000038000e1010000000a00000010000000100000002002002060032440400848818008510100210202000000000000001800000040018220400000004006008252041200000000080000000800800808010510400000006000000140060881000021000020020000214408000108000000005000000060000000c008288080000006000000060000001e808290000000004000000040000000800010800010110200000004000000140080080800c810600100202000000000082880000000030020a20000000010000000100000006
  | 6, 15 => 0xb510088000000003000c0104002022040000000c00000028000a101000000040000000c006008180000004000000055030480400620808000a1000000000e0041441000000018000000500000004004004000000001000000050000000a000000000040080001051070000000a0000000800000010010010000000008004344000082880000000030020020e0000001c000000300000003a6102402000000200000001800000030000000400000000000000180000001000000060000000800000025304120000000004000000040060082800c4101001022040000001c0060081800c11020020020c00000000000000180000005
  | 6, 16 => 0xe000384040000002800000060000000e00300400000000400101102000000060002840400800808000a10000000006000284000082880001001000020020c004144028a80100800c81010018820e00000020008008080000007000000060040041400000010010510600000004000000140000002000c010400000002003004140000003800c8106000000100000000c0020081d108120100000006000000040042880000c010500000004004044080060081d44842000001c202000000080000001000c0103a21824020021440400000040000000300000008000000140000000000000020000000400018404000000180000002
  | 6, 17 => 0xa00300404000000080000004000000020020040000000018000000800100200000000140000000801091000000000c0000001c000000280000006a80824020004840400000038000000600102204004144040000002000401030000000e0041440690209008000000700000001404148040000002000000010000000600434400008288280105100000242020020040000640808000000700212200002004100040080801051010000c202000084040000001800000050020a20e00000014000000180000004000000040000000c0000002800000020000420000000000000000180000003000000040000001d926410000000005
  | 6, 18 => 0x20220400400404000000100000007001882020000000e9220100801051010000000c004004140009080800000020020a2020000001800000018010110200000006000000080000002001001010000000600304408000000380000002002002060040041c0000003800c01010020a2000040440800000008000a101000000040000001c0000003800000030020a2080010040400600818000000400000008000000140000001000401030000000c00000018008288200000005000000080000001400010808010510100000004000000000001080000000060000000a000000080000001801051060000000c00000014000000400000006
  | 6, 19 => 0xc0000000c0000000000000010000000c0000001400000010010010100000010000000158a621000000e10100080206000000180000001000000030000000c0031040400800830000000200000004000000040080081801051050000000000400402a04090080000007a210240200038404000000180100101a41824024110080000208800000000300188202000000080000001530812000000000a0000002000030808008010400000004000000200000002000c5104000000060003840000000018000000800000006000000180080083800000040020a202000000000000001000000070000001000000008000000180000000
  | 6, 20 => 0x20a200004004140000001000000010001c2020000001c0060881000801010021a200004004100000002000000010000420000304408000000400000002000000100000001400600820010510600000004000000180000001000801000000001000000002884090000109100000822020000000c0082882001051000020220400038404008008080100100002002094d200800000708000000000002022040040040400800800000000342908402000000080080082800000070001c202004004040000003000000000000000c004004100060081800000080000000a000000080000002800121000000000c0030040c000000380101100
  | 6, 21 => 0x4000000040000001000c81000010020000000000008008180109100000822040000000800000010000000300202204000000180000004001051000000000c002144000060881000c8107a020a402004244000064081801001000000000600000008000000380000003000000020000000c0000001000c11000000000c0000000e8082900000000020010a202000000080000003000000060001420200000008000000180000004000000060030040c0000003000000020010a208000384000000001800000070000000e000000140000003800c810100000006000000000080881000000030000000a00000008000000280000006
  | 6, 22 => 0xa0000001400000030000a10100000006000000180000001800000060000000e003044040060082000000010000000e00200400000000180000002000000040040040c000000200105105002002060000000c0080082800000040010a20600000008008288300105101a4880402000000080000001000000070000000c000000080000001000000030000000151210800004208080000002002022040000000800000018000a1000020220400000008000000000080104000802060000000c0080881000c11020020a208c13008029a20100515002010000000a0042440aa201100000000020000000e00400418006088100000006
  | 6, 23 => 0xd483048000000001800c0103000000060000000800000028010910000200202000000080000000800000050000000e0000001000000028010010100000002000000080000001800c01030000000a00018404000000180105101002002020000000c0080082800000020000000e00000008006288080000001a48804000000000c008288080040100001822054d2008040000001000000080000000400414400002008000000008000000040000001400000030000000300000006c531080400000038010510100000010000000180082882800c11020000000a000000080003080801001040000000200434400822010020480200
  | 6, 24 => 0xa0040040000000010010010100000006003144169a40100800000030018a200003204040000001000000070000000200000018000000280100101000000060041440400840808000000700000002000000080000002800851020000000c0000001c0000002000c8100000000060030041400000008000000500000006000000080003080800000060000000a0000000400000028000000800000008004004058260100801011000020020600000014000000080100101000000040003840400000010008010000000004002104040082880001001040020a2080000000c000000380000001000000040000000c000000100000002
  | 6, 25 => 0x100010040c8220100800000060000000e0000000c0000001000000040000000a00214404008008380000008000000080000001800000028000000600000006000284000000001800000070000000600000010000000100100103001902000000001400828800000000500000010000000180000001800000000019020600314415024010080000001000000080000001400000008000000200200200000000080000002000c01030018220400028400000000080000001001802060002840400000010000000400000000000000029a201008000000500000008000000100000001800000020001420200000016a06090080000003
  | 6, 26 => 0xa0000001800000028000a10000000006000000140000002000000030000000600210404000000300000002000000020040040d02401008000000200000004003144100080083324c8201a6082400003144140080080000c01050020a20c0000000c0082883800000060020a20e0000000c0020880000841010000000400000014000000380000003000802060040040000000040000000000100206000000080000004000000000000000c002144080000000800c01050010a202c1300804000000300000005000000060040041c0080080000801000020a200000000080000000000000060020020200414400000000100105105
  | 6, 27 => 0x180208000000080000001000c010500108202004144000000001800000040000000400300410000000180100107000000060000001000000038010010700180206004144000080080000000050020a20000000008006088100000002002002000000000c00000038000000300102204004004140000003801051000018020600100404000000100105106000000040000000c000000180000002001822040000001d8a621000000000200000000000000100080080001051000000000600000000000000080000006a69004000041440000808815400620100200200000000100000002001051000000000e00400404006288200101102
  | 6, 28 => 0xa60824020000001800000018000210000000006000000200005080001011020000000800414418000000300006101000000000000001c0000001800000070000000e0000001400000028000610100024202000000180060081800000030000000000400410000000100081100000142020000000c0080881000000060020a2020000001c0040880800000030000000a000084000084880000000020000000600008405024010080108101000142020000001c0000001000c010400014202000084000000002001051000018220e00000008000000180000005000000100021040000000010000a1000000000000414410008408080000004
  | 6, 29 => 0x182204000000180000002000000030000000a0000000c0000001800c51000010a20800000014000000180105100000000040000001400208800010110200000006000000180000002520c1200001002080040040c00010808000000600192200812008000000001801051070020020200000020004088100100103000000080000000c00600818000a1000000000e00000010000000400000005000000054430480400000018000000500000010000000000042881000c110200000004000000100000001000000020000000a000000040040880000021000020a208000000080082880800000080000000400018404000000300000004
  | 6, 30 => 0x202205481048040080081801051040020020c000000180000003800000050000001000000004000000300100100000000040000002000000008000000800000006000000140009080800000050000c20000000014000000300000002000000060000000c0001080000c110200000010000000080000003214842010000000c0000000c0082880800000020000c202000000180042880001041010000000e000000200000001800000010020a20200000008000000100000008000000060000001800808810010010100200206000000140001080800c01050020020c0000000c0000001001091030000000400000008000000100000003
  | 6, 31 => 0x1922000000000800000028010810100000006004004000080080800000070000000800000000000000300000006001802080000000800000005150020000000006004004060a20900000000070000000e0041441c00600828000000600000006004044080082882800000020020a202000000140000000000000030000c2000000000800828800000000700000004004144180000001000000020000000e0002840400000010000000400000006000000000000003000000070000000c004004000000001001001000000000a0000001000010800000000200000004000000100000003800801030000000c0040041c00000038010c101
  | 6, 32 => 0x40000000c0000004000000070000000800000000000508080000005a8880400000000140000001000000020000000000048404000000100000004002002000000000c000000380000003000000060000000c0000003000c0100a020a4020000000c0000004000000040020a20000000000000000280040103001022020041441c0000002801051000000000e004144100001080b04c02000000000a004044080040080000000020000001000000008008488000000003001022000000001c00600818010010300000008000000180000001000000020000000600008400000000180000002000000040030040e002010080000002
  | 6, 33 => 0x20020348104800000000180000003000000060000000c000000100080101002082020000001c000000100100100000000060041441400000008008410000000011443048000064080800000040020020c003004000000001d4402200001802020000000400000020000000700000002000000080080080d20c1201000000060030040c0080081800000040000001000000014000000180000002a6900400002004040000004001051070000000351310800000000252440201000000040000000800000000000000300192200000000000000001000000030020020e000000140000002515002010020020200000000000000100040101
  | 6, 34 => 0x2852108000080080800000030000000200000010000708000000004a4082400000000100080083001011020018220400414404000000300000006001822040041441000400818000000700000004000000080000002800401030018020800000008000000180000002000000060000000e808290080000002000000060000000800640838000000200000006c93208000042882000000060020020e000000100000002000811020000000c003144040080080000000040020820200414400006288280000007000000094810480400010808010010700100200004244000000000800061000020020600000010008488100100107
  | 6, 35 => 0x2002020000001800000018004110000000004004144100000001b14c42010008220400000010008008080000002a81024020000001c0009080800c0103000000040000001800000038000000300000004003204000000001800000040001c2000040040c0000001800000060000c2000000000c000000100000008002022040000001c00828808004110200000004004044080080081801051040018020a0000000c0080881000000020000001000000004000000100000002000000060040041000000010000000700014202004004040084880000c81010020a202000000000000001800c5104609804020000000c000000000000002
  | 6, 36 => 0x18820c000000080000003801001070000000e00404400000908080000000a61024000000000c0080080d3041200000000040040041c0000000000000020019020200314405926410080000005002002020000001c000000380000004000000060000001800000008000000700000006000000180009080000000040000000c000000080082880000000000000000c0010040c000000380000006000802080000000c0080082800c410100180208000000180000000801001030000000e004144180000002000000060000000400414404000000000000003001822040000001c0000003800000030000000800104400000000080000002
  | 6, 37 => 0x600414400000000400000007000000075001880400000000000000000000004000000200060880000000030000000c0040040c0060081800000040000000e003104028a80100000000020000000c00038404000000200100100000000100000001000000038000000100000006000000200064080801011000000000c000000140086080800000020000000c0000000c00000020000000400202200004004180005080800000050000000d454008000000000000c81010000000c001044000086880000000030000000a00400404008288280000002001802060030040c00000018000e1010020a20c000000129a4010080000000
  | 6, 38 => 0xa0000000c0000000800000020020a200000000088220100800000050000000e0000001400000018000e1000018a2080040040c0000001000000030008020200000014000000100000007000000040040440800000018000000400000000004144040000003000c51000000000cc932080400800808000000700180206000000100082882d4041201000000040000000800070800000000200000006000000140080082000000040010a20000414400000000100080101000000060000000c002008080000008000000040000001000828838000e1000000000a003244010a42100000000010000000a0000000a9a2010080000002
  | 6, 39 => 0xa6082402002144040000003800061010020a200000000100082880000000030000000a0000000c008008000000007000000060000000800828828010110200000006000000080000002000851020001420000000014008008380085102001802080000000c0000003000000030020020600000008000000100000001000000040000001000000020010110200000004000000028082900000000070000000400000018008288200000001a2182400000384029840900800000060020020c000000100082883800000040000000a000384000000001800c11020020020c000000040000003800000020000000e00000010006008200000003
  | 6, 40 => 0x20a20000000004000000200000001000822000000001e902090054484200000000020000000800000040010d10000000010001004040080082000000030018220400314414008408080000001000000060041441c0000002800c01050020020e0000001800000030000000200000004000000080000001000000080000000a0000000400400825440220000000006000000200000003d10812010000000a0001840400208810000000700180206000000080080081b14c420000000004000000080080880000000010000000c00018404000000100000005000242000000000c0000000800000010020020200000000000000100085101
  | 6, 41 => 0xc002044080000003801001070018020800304408000000100000007001802060001840400640810000e10000000008004304040086880000000030000000600304408000000000000004000000040000000c00000018000000600000000000184000000002000000030018a2080000002000000030000a1000020020a000000200000002800000000000c202000000140000002801051000000000200000008000000100085100002002060002840400000020000000000000004000000090a42100d20c12000000000a00000014000000080000006000000060000001698409008000000600000006000000140009080000c0103
  | 6, 42 => 0x64110080000000010000000500202204004144000062080001001040000c200000000200000004000401030000000e00000014006008200000005000000074910080400628828000000200000004003144100000001000000070010a2040032440400000038000000300200206000000080000001800c01030000000e000000180000002000000010000000e000000140000004000000070000000c0000000c000000180084100a6880400003044080080080000000030020a20b404148040000001800841000010a20200320400822010080000003000000080000000c0082880000000030000000800000020000000180000006
  | 6, 43 => 0xe003044080060081800000010000000e0000000000000038000000800000004004144000020881000000070000000c004144100000002000c51040000000200038400000000380105104000000040040040000000018000000100000006000000080005080000000040000000f4830480400090800010010600000008000000100082883001001030000000e000000000000001800000050000000c00000008000000180081100000000040000001c00800818000000600000006000000080080881000000030000000800008400000000100000003000000040030040c0000003000c11020000000800000000000000380000004
  | 6, 44 => 0x2002000000001c0000002534802000000000400000014000000200000003000000060000001000828830000000300200206c9320800000000080108101000000040000001000030800000000200000004000000100000003800851000000000e0001840000000010000e1000020020c0031441400828800000000400004202000000080000001800c11020000000c003004140000001000c010300200201453008000000003000000040020020000000008000000000105104001802060000000c000000300101102001802060000000800840808000000300080202000184040000000000000030020220400104408006288000000002
  | 6, 45 => 0x4004004050a42100000000050018020a0030040c00000028000000700000008000284040000001800411020000000e000000180086080800c51050000000e0000001400428818000000600000000000000200000000000000050002420148304804000000380000005000142020000001c0000002800000070000000c00000010000000180000006000042000040041c0000002001001040020a2014420480000000040000000000004200000000140000001000000030002420200000008000000150105200002022040000000800828808000000500182204000000140080080001051060020a20000000008000000200000003
  | 6, 46 => 0x400000010000000180101102000000040000000c0060081800c410600000010000000080000001001001030000000c0000000800000030000000700000006003244040000000800000030020a202000000180000002000000040000000400414404008008180000005001802080000000000828830000000400180208c5310800004288080000003002022040000000c00000010000000700000006000000180000002001001040000000a004144040000003800000070020a2080000001800000010010d100000000060000001c0000001800000030000000551310800000000380000002001802060030040c000000400000006
  | 6, 47 => 0x649904020000001292201000010010100000002000000100000000d2440201000000000000000c0082880800000040000000800000008000000180000006000000040000000c0000001800000060020020200000010000000100000004002002060000000800600818000000400000008000000140000002530812000000000e00314410000000380000003000142014d2008040000002800000050000000c0002840000000018000000600000004000000210240100000c1102000000080000000c0000003800c41010000c2000000000800800800000000200014202000000080082880000000030020220400008404004288100105100
  | 6, 48 => 0x60000000c0000003801051000020a200000000040082880800801000000000a0000000c00800818000000200000004004244000060082000000020000000e0000001c0003080800000030018020a0000000800000010010010500000006c13008040009080800000050000000200304400000000380105106000000060000000c008288080000007001002060040440a884090053440200001822040003840400000020000000300000006000000180000002000000020010a20400400400006008180105100a800c40200414404008288300000003000000040032041c0000002800000030001420000000020008008080000003
  | 6, 49 => 0x2002060000001c0000003d150020000000006004304040080080000c01030020a200003144168a801000000000500000008000000188220100001001000000000a00400404000000300100104000000080000000800000030000e101000242034d2008040080080800000000000000e00400400000000180000005000000020000001000608800000000300000000000000090a4210080000006
  | 7, 0 => 0x4000000000020080800000000000000600000014000000000000003000000000003840000420800000000500000004003204000000000800000030000000800000000000508080000002000000000000001c0000001800c5101000000060000000c000000300006100000000000000001c00000020000000500200200000000000064880800000030010a2020030040000010800000000700000002000000040000002000000040000000e0000001400000010010c1010000000400000004000000000000001000000060000000000000028000000700000008000000040000001000000020000000600100404002088080000000
  | 7, 1 => 0x1822000000000c0000000000000020001420200000010000000000000002000000080000000c0000001000c0101000000000000000000000000000000700000006000384040000003000021010021a200000000040000001800000020000c20000000010000000000000006001002000000000c0000004000000070020020200000004006208080000000000000040000000c000908000000005000000040000000800000010000000400000004000000080000000800000060000000600000004002008000000001000000060000001000050808000000000000000003004040007080000000010000000200000018008288080000004
  | 7, 2 => 0x1002020000000000000008000000600190200000000040000000800061010020a20000000010008288000006101001822020000000c000000200000007000000080000000800000018000000100000004000000080000004000000020001c20200000020000000100000004000000020032440000000008000000000000002000000000000001800000050000000a0021440400000010000e1010000000e000000000000000000c5100000000080000000800000018000a1000020020200000010000000180000003000000040000000000000000000000000000006002044040001080800841010000000800000014000708080000003
  | 7, 3 => 0x600000004000000000000005001802000002840000000018000000000000002002144000000001000000080000000400000000000000100000007000000080032440400000018000000100000000000000080042080000851010000000600000010000000180000008001022000000000c0001080000000080000000a00000018000000400040100000000060000001400608808010c101000000000000000800050808000000500000004000000140000001800000030000000e0000000000000018000000400102202000000100000001800000010020820200008404000000280000002000000080000000c008408080000003
  | 7, 4 => 0xa0000000000000030010510100000008004144000000001800000030000000600000008000000180000004000802020000000800000020000a1010001c20000000008000000080000002000000000000001000000030000000300000008000484040003080000000040000000a0000000c0000001000411010001c2000000000800000018000000200000006000000000001080000000050000000c000184000000004000000020000000c0000000c0000002000000000019020200000000006208000000008000000080000002000000008000000200000004000000180000002800000000000000c00000004000000280012100
  | 7, 5 => 0xa0010440000000008000000800000008000084040000000800000000001c2020000001800000028000000100000000000000080000001800000020000000e0002840400400800010910000000002001044040000002000000030000c20000038404000000100000008000000020000840000608800000000400000000000000080080080800000000000000a004004040005080800c41010000000800314404000000080105100000042020000000800648800000000100000000000000100000000800000030000000400000010000000380000006000000020000000c0000001800000040018020200000018000000080000002
  | 7, 6 => 0x1400000018000000200210202000000140000000800c51000000000c00000010000308080000000000000060000000000000010010410100108202000000080000001000000080000000e00000000006088080000002000000080000000c000000200000000000000020020040400000010000000700000008000000100000003000000010000000600404400000000280000004000142000000000c00000008000000100000006000000080000000000000040000000a00000004000000280000007000000000000001400000000000000500000006000000100000001000000030000000600000004000000180000000
  | 7, 7 => 0xc0000000c00000010000000100000000003204040000001000000030010820200000008000000180000001000242000000002000000010000000100000004000000080000000000000050000000a0000001000000010000a100000000040000000c000000280000001000000080000000400000018000e1000000c2020000000c000000200085101000000080000000800000018000000200000010000000140007080000000020000000a0000001000400808000000100000002000000000000002000000040000000e0000002000640800000000200000004000000000062080000000020000000e00000000000108000000007
  | 7, 8 => 0x80000001c000000080000001000000060000000800000020000000400014202000184040000002000000030020220000000018006408080000003000000000000001000000000000a100000000080000001000000040000000500000000000484040020080800000030000c2000000000c0000004000c9101000000060000001c00000030000000300000004000000080000002000000060000000600000008000000280000004001002000042440000000028000000500108200000000040000003000000010008220000000000000000000002100000000060000000800000010010d1000000000400000010000000200000004
  | 7, 9 => 0xc000000040000001800c9100000000000000000000000020000000600102200003004040001080000000020000000a000284000000002000000020000000c000000000000000000000070000000200000000000000200000003000000060000001000000010000000000000008000000080000002000000070000000800000008000000300000007001002000000000400800808000a1010000000a000000100000000800000000000420200000000000000080105100000000060000000c000000180105100000000060000001000000010000000300000004000000080000002000000050000c20000314400000000280100100
  | 7, 10 => 0x400000008008288080000005000000040000001400000018000000400000000003204000082080800811010001c202000000100000003000021010000000200000004000000100000001000000060000000c000000100080101002102020000000400628808000e10100000004000000040000002800000050000000000000010000508000084100000000040000001c00000028000000800000004000000040042880000000000000000c000000100000000800c410100000004000000000020080000000000000c202000000100000000800000010000000c0000000c00000020000a1010000000400000004000000200000003
  | 7, 11 => 0xc000384000000000000c810100000008000000000042080800000000000000600000000006208000000007000000080041440000000020000000100000004000000100003080800000030000000e000000040060880800000010000000200000010008008080000004000000000000000000600800000000400000004002044040000001800000050000420200100400000000100000003000000060000001400000010000000300000002000000080000001001081010000000800018400000000180000003000000020021440400000028000a10000200200000000080000002800000000000000800000008000000380000004
  | 7, 12 => 0x80040440000000018000000700000002000000000042880000061010000000200000000008688000000003000242020000000800000020000000100000006000000100000003000000020000000000018404000908000000002000000000000000400000018004010100000002002044000000001800411000000420000000004000000000000006000000060000001c0000001800000010000000e000000040000000000000030000000a00028400000708000000004000000000000000c000000000000001000000040042440000000038000000200000004000484040000001800000080000000600000018000000200000000
  | 7, 13 => 0x2002144000000000800000030020a2000000000c000000000000007000000100000000800620800000000200000000000000080000000800000040000000600000010008008080000006000000040000001000000008008110000000006003204000005080800c910100004200000000140000002000c01000000000c0000000800000010000000700000004000000000000001000000010001420200314400000000000041101000000040043040400000010000000300000002000000200000000000000040000c2000000000c0080080800c11000000000000000018000000100000004000000020000001c000108000000002
  | 7, 14 => 0xa00214404000508000000003000000040000001800050800004110000180202004344000000004000000030000000a000000140082880800000010000000400000010000000180000000000142020000001c0000003800121000010220200008404000000180000003000000060000001000000020000000300210202000000000000004000000030000000600000020000000100080100000000020000000400050800000e1000000000000000004000000300000002000000040000000400000030000000500000006000000040000001800000010018a202000384000000001000021010000000400000000000000180000004
  | 7, 15 => 0x2000000080020880000000030002420200000000008288000000000000000040000000c00000010008010100000000000000100000001000000050000000a0000001c00070808000000100000008000000100000001800000000000000a00000014008288000000000000000080000001c00010800000000700000006000000000007080800000020010820200404400000000180006100000000040000001800000018000000000000006002004040000001801001010000000200000018006208080000002002002000000001c00000008000000200000004000184000001080800000000000000a00304400000000000000001
  | 7, 16 => 0x60000000800000018000000400000006004004040000002800000050018a2000000000c000000180000002000000020000000c00000020000000100218202002004000084880000000020000000a0000001000428800010410100190202000184040000002800000030000000e00000008000000100000001000000000020040400000010000000100000008000000040000001000000020000000e0000000c000000080000007000000020000000400000028000000100000004000000000064880000000020000000a00000008000000180006101000000040000000c0000001800000020000000000000008000000300000003
  | 7, 17 => 0x8000a1000010820000324404000000000000002
  | 8, 0 => 0x20000000000000008000000000000000000000040000000800000000000000200000000000000000000001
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
def facts : List SliceFact := [(Restriction2.dom, Restriction2.roots, Restriction2.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 6), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 6), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 6), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 6), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 365, 9, 64, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction2.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction19.lower⟩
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
end Restriction20
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeaaae8a8eaaac888eaaae8a8eaa8c888
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 17, 81)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (311926760381606541226780692517195663496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115237

theorem PEqualNP.Outside.L_meta_115237 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 311926760381606541226780692517195663496 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 311926760381606541226780692517195663496 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 311926760381606541226780692517195663496 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (311926760381606541226780692517195663496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115237.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [14, 1]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [16, 13]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
