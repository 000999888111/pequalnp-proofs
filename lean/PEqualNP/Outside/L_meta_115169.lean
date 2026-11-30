import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115169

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
def dom : Nat := 0xff00ff00
def goal : Nat := 0xec00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15), (13, 29), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30),
  (8, 11), (8, 14), (8, 15), (8, 26), (8, 27), (8, 29), (8, 30), (9, 31), (10, 31), (12, 31), (13, 31), (24, 31),
  (25, 31), (28, 31), (8, 31)]
def dictW : Nat → Nat
  | 0 => 0xaa000000a800a800a000a0008800880055005500330033000f000f000000ff00
  | 1 => 0xee000000ea00ea00e000e000cc00cc00cc000000c000c000aa00aa00aa008800
  | 2 => 0xfc000000fa00fa00f800f800f000f000f000c000f0000000ee00ee00ee00aa00
  | 3 => 0xff00f000ff00cc00ff00c000ff00aa00ff008800ff000000fc00fc00fc00f000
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
  | 3, 0 => 0xd51884fc9894e51874d520c4d35894d65494a3d894d51864dd1894d52244bd1894d59854d61894d55894d4d894d51cc4f51694d51894ed1894
  | 4, 0 => 0x1aa31495d51893aea9262579aa312a0d51834d518912ea8c4957daa312bab51895d51892283544893546240bfd51895d51891aeb3462541a62429aa31215d522c4a828c48101aa3129aa31695
  | 5, 0 => 0xd51894
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf08d146ddd7e94c1dc4c292fd53fb79ac3fb8601c0836d5ebb4b0e9cb8141af4a01475909a059ba981ad17417a832ed043db53a03f3e58543ab0b58c3604851e0c2bdc0c0919428e0222fa64
  | 4, 0 => 0xed5949e2d289bee8c1ae82bbc128a58aaf480411a73e5e11929c87b88e1956b67b693b3261fdd6824ba2695247f03bc1472da5f13a810083370fafe32c6ebf822b9f149c27f5f8e624dc3f7e0919428e05dbb8e6
  | 5, 0 => 0x919428e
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
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xec00e800ec00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374966855136706560, 13, 45)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xec00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (73, 75), (74, 75), (74, 78), (74, 90), (76, 78), (77, 79), (77, 93), (88, 90), (89, 91), (89, 93), (92, 93), (92, 94),
  (72, 75), (72, 78), (72, 79), (72, 90), (72, 91), (72, 93), (72, 94), (73, 95), (74, 95), (76, 95), (77, 95), (88, 95),
  (89, 95), (92, 95), (72, 95)]
def dictW : Nat → Nat
  | 0 => 0xaa0000000000000000000000a800a8000000000000000000a000a00000000000000000008800880000000000000000005500550000000000000000003300330000000000000000000f000f0000000000000000000000ff000000000000000000
  | 1 => 0xee0000000000000000000000ea00ea000000000000000000e000e0000000000000000000cc00cc000000000000000000cc0000000000000000000000c000c0000000000000000000aa00aa000000000000000000aa0088000000000000000000
  | 2 => 0xfc0000000000000000000000fa00fa000000000000000000f800f8000000000000000000f000f0000000000000000000f000c0000000000000000000f00000000000000000000000ee00ee000000000000000000ee00aa000000000000000000
  | 3 => 0xff00f0000000000000000000ff00cc000000000000000000ff00c0000000000000000000ff00aa000000000000000000ff0088000000000000000000ff0000000000000000000000fc00fc000000000000000000fc00f0000000000000000000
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
  | 3, 0 => 0xdd1894ed1894d51864f51694a3d894d51884d55894d35894e51874d520c4d61894bd1894d51894d59854d4d894d65494d51cc4fc9894d52244
  | 4, 0 => 0xd51834d522c4aea8c5a541a62429aa31495d668c4aea8c49d7546244bfd51895d51891af3546257549312bab51895f6a8c4a828c4813546242a0d5189406a89126a8c4817546248baa31255
  | 5, 0 => 0xd51894
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xf0412cb6d39f0cb0cefedc479fe11d6f9f435305961574c376982d6a58784df85569d32054a3502c50952dec3decd2d82522c6a6242bf2b4209f710618b573ea0fad7c6e0c1a99af0b8719ae
  | 4, 0 => 0xf2e51e25c8bb0048b453ddd593ae1b028f65e7918d3249f9745c5a416c35f7a1657b42a857606f294c930f31455236b3419704b039aee184327ef3c62b56b5602522c6a6251e9b051466726e13818dac03dba00c
  | 5, 0 => 0x2522c6a6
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
  ⟨dom, goal, roots, pairs, 32, 5, 96, widthAt, 1, 32, 0,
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
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xee00ea00ec00c8000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 73, 105)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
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
end Restriction4
namespace Restriction5
def dom : Nat := 0xaaaa000000000000aaaa00000000
def goal : Nat := 0xaa80000000000000a88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909461935190179840, 41, 105)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def goal : Nat := 0xaa80000088800000a88000008880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478420248208909649582311342080, 13, 45)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000c8000000e8000000c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction7
namespace Restriction8
def dom : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000
def goal : Nat := 0xaaa0aa8000000000a8a0a88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226851449749386619102795026356114554880, 37, 53)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction8
namespace Restriction9
def dom : Nat := 0xff00ff0000000000ff00ff0000000000
def goal : Nat := 0xee00ea0000000000ec00e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction8.lower
end Restriction9
namespace Restriction10
def dom : Nat := 0x22002200220022002200220022002200
def goal : Nat := 0x22002200200000002000200020000000
def roots : List Nat := [320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (13, 29), (13, 45), (25, 29), (41, 45), (41, 105), (57, 61), (57, 121), (73, 105), (77, 93), (77, 109), (89, 93), (89, 121),
  (9, 29), (9, 45), (9, 61), (9, 93), (9, 105), (9, 109), (9, 121), (13, 125), (25, 125), (41, 125), (57, 125), (73, 125),
  (77, 125), (89, 125), (9, 125)]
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
end Restriction10
namespace Restriction11
def dom : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00
def goal : Nat := 0xaa00aa00a8008800a800a800a8008800
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(180777765876545258929439998967642359808, 9, 11)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction11
namespace Restriction12
def dom : Nat := 0x33003300330033003300330033003300
def goal : Nat := 0x22002200200000002000200020000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45194441469136314732359999741910589952, 28, 29)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xf000f00000000000f000f0000000000
def goal : Nat := 0xe000a00000000000c00080000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff0000000000ff00ff00, 24)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xf000f000f000f000f000f000f000f00
def goal : Nat := 0xe000a000c0008000c0008000c000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(19938724172917792869694345516217794560, 73, 105)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction13.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xee00ea00ec00c800ec00e800ec00c800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (9, 11), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15), (13, 29), (13, 45), (24, 26), (25, 27), (25, 29), (28, 29),
  (28, 30), (41, 43), (41, 45), (41, 105), (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (56, 58), (57, 59), (57, 61),
  (57, 121), (60, 61), (60, 62), (73, 75), (73, 105), (74, 75), (74, 78), (74, 90), (76, 78), (77, 79), (77, 93), (77, 109),
  (88, 90), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (104, 105), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110),
  (120, 121), (120, 122), (124, 125), (124, 126), (8, 11), (8, 14), (8, 15), (8, 26), (8, 27), (8, 29), (8, 30), (8, 43),
  (8, 45), (8, 46), (8, 58), (8, 59), (8, 61), (8, 62), (8, 75), (8, 78), (8, 79), (8, 90), (8, 91), (8, 93),
  (8, 94), (8, 105), (8, 107), (8, 109), (8, 110), (8, 121), (8, 122), (8, 125), (8, 126), (9, 127), (10, 127), (12, 127),
  (13, 127), (24, 127), (25, 127), (28, 127), (41, 127), (42, 127), (44, 127), (56, 127), (57, 127), (60, 127), (73, 127), (74, 127),
  (76, 127), (77, 127), (88, 127), (89, 127), (92, 127), (104, 127), (106, 127), (108, 127), (120, 127), (124, 127), (8, 127)]
def dictW : Nat → Nat
  | 0 => 0x33003300330033003300330033003300220022002200220022002200220022000f000f000f000f000f000f000f000f000a000a000a000a000a000a000a000a00030003000300030003000300030003000000ff000000ff000000ff000000ff000000330000003300000033000000330000000f0000000f0000000f0000000f00
  | 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa0088008800aa00aa0088008800aa00a000aa00a000aa00a000aa00a000aa008800aa008800aa008800aa008800a800a800a800a800a800a800a800a800a000a000a000a000a000a000a000a0008800880088008800880088008800880055005500550055005500550055005500
  | 2 => 0xf000f000f000f000f000f000f000f000ee00ee00ee00ee00ee00ee00ee00ee00ec00ec00ec00ec00ec00ec00ec00ec00ea00ea00ea00ea00ea00ea00ea00ea00e000e000e000e000e000e000e000e000dd00dd00dd00dd00dd00dd00dd00dd00cc00cc00cc00cc00cc00cc00cc00cc00c000c000c000c000c000c000c000c000
  | 3 => 0xff000300ff000300ff000300ff000300ff000000ff000000ff000000ff000000fc00fc00fc00fc00fc00fc00fc00fc00fc000000fc000000fc000000fc000000fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00c800c800fa00fa00c800c800f800f800f800f800f800f800f800f800f500f500f500f500f500f500f500f500
  | 4 => 0xff00c000ff00c000ff00c000ff00c000ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff008800ff00aa00ff008800ff00aa00cc008800ff00aa00cc008800ff00a000ff00a000ff00a000ff00a000ff008800ff008800ff008800ff008800ff005500ff005500ff005500ff005500ff000a00ff000a00ff000a00ff000a00
  | 5 => 0xff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ff00ff0055005500ff00ff0055005500ff00ff0000000000ff00ff0000000000ff00fc00ff00fc00ff00fc00ff00fc00ff00f000ff00f000ff00f000ff00f000ff00cc00ff00cc00ff00cc00ff00cc00
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xa58b2c7ffffffe609e033c1ce0338f1c7fffffffc3f03fe07f83fe51a28dfffffff862078c0c7078c60c307fffffff03c00f807e00f
  | 1 => 0xf7efbf7ffffffff8ffe3ff1ffe202945480000000003b867039b86b66db3fffffff99e787cf3f38780851420000000000e019c0e601
  | 2 => 0x4002000000000001c000001c0008004000000000003800000380000000000000000000000000007f5aeadffffffffff11e63f191e
  | 3 => 0x14a2a40000000001dc3381cdc200044000000000000000703800005082800000000007700e0037000810400000000000e001c00600
  | 4 => 0x4002000000000001c000001c1fd6bab7fffffffffc4798fc6478204102000000001c0070038007000000000000000000000000000
  | 5 => 0x526493000000019861e0c3031e012b4d5800000000e3bbe71f9bbc21410a000000001c077003807700a51520000000000ee19c0e6e1
  | 6 => 0x536ebb40000001987de3fb1fde2a00d4000000003300001f63800149924c000000066187830c0c787f7aebdffffffffff1fe63f19fe
  | 7 => 0xe78f3c7fffffffe0fe03fc1fe02c70e3800000003c0fc01f807c0169d34e000000067d87f30f8c7f21020800000000c030006001800
  | 8 => 0x63c71e00000001e07fc0fc03fc0c70e3800000003c0fc01f807c03fedf76fffffffffff8f3ff8f8f31c79e20000000f03f01fe0ff01
  | 9 => 0x63871c00000001e07e00fc03e00c79e7c80000003c0ff87f83ff858e1cf00000000781f803f07f8030039000000000f000007e0e000
  | 10 => 0x7c07e000000001ff8000fffc000f7efbf00000003fefff9ffc7ff9cf9e7c00000007e1ff83fc0ff835cbae40000000f3bf0e7e71f0e
  | 11 => 0x7ff84080000001ffffff00e001cfff00000000003fffffe0000001f05f8200000007fe0073fff0077f5bfadffffffffff11e7fff91e
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x4400000209002201000000000007870e1c3702de06f82dc000000050008002204080460400000000060408100c003801a003
  | 1 => 0x15502240a8b98271199800000002aa04481517304e233300000000333264c996585cb2d1858000000264489110ca03941a203
  | 2 => 0xffffffd19ab36a892dc5592ddc7ffffffa2244491105380a213383ffffff022a44a80411142091118000001512a64aab211c436111c
  | 3 => 0xffffffd5dab36aa9bdc7793ddc7ffffffab956655532a8ef278a8fffffff5468c9a2a0f701e427707fffffea4d58b5509e62bc12e63
  | 4 => 0xfffffff33366cd9a69e8d34b9e9ffffffd55fbb7eae8cfb1dcccffffffffaabf76fd5d19f63b999ffffffff111a2468920344121034
  | 5 => 0xfffffff33366cd9a69e8d34b9e9fffffffffffffffffffffffffffffffffeeffffff7dbff77fbffffffffffbfdfbf7ddfef7fdbfef7
  | 6 => 0xfffffff7fbf7efbbfdeffb7fdefffffffefd7ef5f77aadff6fcadfffffffceefdfbe6db7b76dbf7bfffffffd9bb76eef35fc6be5dfc
  | 7 => 0xfffffffc7c78f1e4fe92fc93e91fffffff878f1e3c8fd21f907d23ffffffeeffffff7dbff77fbffffffffffc1e3c78e237486e41f48
  | 8 => 0xfffffffd3e7af9ec7fd0fd8bfd1fffffff97df3f7cafdabf94fdaffffffff8f5f3d7d9fae3fb0fae7ffffffe7e7cf9f2ff4bfe5bf4b
  | 9 => 0xfffffffe3f7cfdf67ef8fec3ef9fffffffbfdf7f7dbffaffb7ffaffffffff7fbefefb7ff5ff6fff5fffffffef77dddf6ebabfedf3ab
  | 10 => 0xffffffffc07f01ff9102fffc101ffffffff7ffffffefffbffdfffffffffffcfdfbf7f9ffe3ff2ffe7fffffff5ffefffbbf7eff73f7f
  | 11 => 0xffffffffffddbfffffffaef667fffffffffff0003fffffe4020003ffffffffbffeffff5dfffff9dffffffffff2bfcaffe99d7fff19c
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xb9e6954
  | 4, 0 => 0x2eb5e6d55b9e4d1396f79758e5b9e5d5396e79a44a5
  | 5, 0 => 0xba479744f6b9e5d644e6bad79754f6bab7d744f6b9e5d138a6bab99744c6bab79b44b6b9e69744f6ba55d13ce6bad79b44a6bab75c40f6bab79b5516bab81744f6bad79344f6
  | 6, 0 => 0xbab8de5d13deeade5d13cd7bab79744f0deeade5d13cb702eade44815aeb6879744f7bab79744f01c0bab44f142602eade3c715aeade65744f7baba5e7513dc0bab5d1202602eade5c81daeb5e75744f7bab79d6d13dc0bab5cf1c2602e79744f3980bab89744f6bad7975913deeb5e5d13c8702eb5e44f15aeade5d13c6702eb1e5d121aeaea79744f702eb5e5d121aeae97913ca7bab79744f11eeae179744f7bab7974913deeb5e5d13ca702eb5744f0980bad7973c76
  | 6, 1 => 0x2eade6d129aeade5d544f7bab79744f31eeae779744f7baba265d13deeb5e5d13c5702eade4d13daeade61744f7baba685d13deeade5d13c1702eade7503daeb6679744f702eade5d625aeb6979744f702eade6513d80bab7975116bad79b5d13deeae279744f7bab75c5d13dc0bab9d744f6
  | 7, 0 => 0x2eade75744f7bab7975913deeade5d13c8702eade44f1580bab7974486bab79744f29c0bab5d13c2602eade5cf1daeade5d13c57bab79744f25c0bad79744f6bab99e5d13deeae979744f7bab79b5d13deeade5d13c77bab7974503deeae879744f7
  | 8, 0 => 0xbab79744f6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xe8b508f5
  | 4, 0 => 0xf0d9bbaaa8c1a9c0973b84ac53dc02793ac77015
  | 5, 0 => 0xd9a1b849bc5994a9b5e02ad4aa5dc593a5ee6999a1cb2d7b9aa740b27af7898c6b86d67842ec22ca3386bbc91b4d84df0de6cdbe0ac5d21b
  | 6, 0 => 0xfa9161eee053f409e0279fcfd8cc1b64d7dc471ad2adb898c26b113fc0200eb9bfdd5f98bd841c11b02c8afbaa40f3bfa88ec41092420c3d92283750851e5f72831c3c4182356bae7d066d3d7cd1bc3c7665646072e5aa9260ed0ffe5fadafdc5dd90e5556c92d9d53d749054e6c04694db811ca4da7dbd04b95e9ee4b1c65a84a6873094206fd4b3c7019f23afb691d2a9ede90263b0c861e5dbd041ba8c204172e141815afae1a148cad0d146196bc13de755711817e970de9a7fb0d661e470b69cbfd07f291f404716b6b03bd78cc
  | 7, 0 => 0xf9ac3c6fd602fc28d34e0128ced3533ccb83b47bbf97d118bc16aa8fbb62b7f08a52f7bc89a2980884d8ba3e61e632e349e74b613ac17b652e314201214c767f0e6e6cc1
  | 8, 0 => 0x3c7df962
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xe540539f8d49c555516b0ec1
  | 5, 0 => 0x9c4b88e797532aca96d4429596d0e0b293f7a5a9924bd7349237d90e922837508fb563df8f93d39f8c9fe9b28b88093f86ccfdff8586f1f484d8ba3e7e805ac97cd1bc3c7c7ac4fa7b5d1ace794ed71f784f58a47757cf0573eb869a71b24c747092bfa36e95cd626c44ff41693afc6164cdec6863f85c0b620663c5614c18f55b45ad4559dfb29656e1db3b51192f244cc2eba5492995a14841dc02446bef723e0b824e3c7df9622f4faa9c2e7bdbed2bc3d858293c0028263b0c8623e2ed6921f8c7bd219460a01e1ac6a21c998e0e198552141303f782127bb70b11c1d7af101b8b530d61ac550c01f9320b0b774f09f2e4ea0832eb0c060e903b0310595b
  | 5, 1 => 0xfe3901fefd6870bafc8854bdfb80fe69f93fad07f8ccf10bf8874bd7f60fb74ff0e984ecf0804dd5ef4dedb0eec5ad39ee8ae613ecb38162eaab2803e62a8355e3d1310be1b801bde0a0530ddfd8b164da82f82cd93592c5d9178dd5d70a43f5d2ced986d004a950cfa46281cd79204eca823650c852da9ec5ccdd60c52c7d18c311822cc2cf0605c26b113fc13c2a48c10186e2bc07e00fb7f5c29fb5df8f15b5c52e27b448a6fcb076624cad788af1a991b10ea4e66862a39acafa9c72168b
  | 6, 0 => 0x3533feec34dc7b9434316db0330259f2310deb302f744f232eb4bf712e3142012d50e27f2d041cbd2ba512492a530b242a3d69992988825b29484c7c28f098312837fec7256f71a824bb7f09249067f623b3763c2344e0b422fb150c2264e8f121e81b3420fe7b3c209f3b101dc4b56b1c83cd501c7bfd381c56f9ba1bd289581b5d4e211b0fee13199efb7f19342e8f18f15819181f601b181109b71557e1d013e806ad1269cf1f11c95acf11c07b6e10b30b1b0d484b2c0cf9f6ed0cea8c2b0b9d58e809c724a309a7a238098e3166091332040873164e07582c0106f2a73806a9cadd03f4cfdd03a6852c02ed8bfc0277f94c025bae9b00feec3a0056e66b
  | 6, 1 => 0x6efcf0936e6621756d84ce396d6b357d6c17156e6bac2f7b6b684a1a69ecdc8f69a7375b695fd36e6805ade3674f0a1f66e7c013654b78e7641385066305038861eaa01761d5e81161a03959611283ea606bca9360075e165ed810b65e4ae0195dd36ce65d5033645c2532005c1ee6d55bf014055896ff2f586a937357cf86b3569cbb685640381854f11c8f548c95ee547164fc53f819c451f34534518a7bd24f62f093490cd2b247e47ccf476f5d4c475cb68346147fc346077491433dc471421312d140f7e8304092d9eb40782f9a400b93a43fefef233f5bc3413f153b763d002cfd3ca6c8413c7df9623b204acd382c1a5537d3070835572a473535e050
  | 6, 2 => 0xa6302537a41a427ea33d4a5ea28957bfa249fd26a1817a62a092c3cc9ff3912e9f7655ce9d8d1d149c2d373c9b0688d89a31a8b7986adf489797c575978a091a958ad8f394b9444494802f0793851091928d01989157a60c8f2b9c618f1513058eaf83198e78807e8e3db9588ce8ac1f8bd17ad98aa53d988a52f7bc89d6bdb6891b8e1588a057ed8871f5798749a1a58586f1f48538593084325def8228f5e37ff819c27e9a5d557e3b9bc57deab5bf7d8bf1717be1bc157b92a4b27a8e1a1679653a2d79533ad47904efc978b2879877c733da76bd173a768c02dd754f1ae6743044df735fab2c73592e517179978b70d3c21770c937d770c2dd606f5735c6
  | 6, 3 => 0xef075e00ee4d86f3ee318157ed25d37aed2168edecbd7944ec0986a5eab104b6ea8d5ccae8e6a9b5e73dbe09e53126ffe3150011e2fcc5ebe0d2dc3ee0c5a024df4cd5f6de7c44b2dd18caf3dbab6402d9399fc4d80371d0d7d0b41dd753121cd71cc17ed63f1578d61f9b26d522816bd51e9fffd34e0128d2893452d1fd58e4d0f3184bd06f3a60cc7c317ecb3ef9fcc97f2d61c2391aa8bfd82a30bdf79dccbd473e18bd299bf7baf9c671ba96c873ba74a0f7ba4966bdb7e5fd0db632280cb611066eb5f9f30bb57f88f3b4fa18ffb340127ab2aa544ab2888b73b05910bdaf96acf7acb82bc6ac865d28aa4560f3a7b87bf5a6f32cd4a6be70e7a66aec5d
  | 6, 4 => 0xff7a21f1ff285a8bfdd566eafc2a8330fb147ce0f9d3ba98f5b29f32f5950c90f4f4c889f43c0169f3abbed5f3a0e8fcf37a0570f33c7728f2fb5f21f2924a14f0e9dc7ff03e9fcdf035e9e0efbb509f
  | 7, 0 => 0xf51684b0e8504a37e7198e47e34a516de1c35034bb551636b2b9bc04abe1408daa28c18fa5d6c07b8de4549c8a2e7376723c079771512b5270229f726d24c8175b1b94c1583802f055325c384736451946ba5229417bfcda404597113c7df96233aeb62d32802a4d251074a123b38e9423a49931181109b70f74c5d70bb22d52
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x14031480a806290143440203
  | 5, 0 => 0xa610a40285210800000000380000000000802060000001a806290100000006208804014d1008010a42100c00852030000000c000000100000001800000060000000c000000180000001d2440200a020a402000000180000003000000030000000c0000001a824210000000005000000054d210800000000380105101a020a4030d10080e9a20100800000060000000e000000190240100800000070000000a000000000000001000000050000000a0000001c00000030000000600000000003144080000002800000044290840000000014000000280000002a40824034d100802006290180000005a488040200314408000000080000006
  | 5, 1 => 0xc000000180000000d244020082882402000000180000003000000050000000c000000180062881000000030020a202000000180000002d348420042908406812008000000001000000060000000c411008040000001801051010000000c000000040000001800000060000000c0000000e1220101800000060000000d491008040000002d008520000080206000000080000003000c51020000000e000000061a4210180000007a408240000000004000000000000005
  | 6, 0 => 0x400008400000000300000000001922000000000c0000003800000060010a206000000100062881000851010000000c0000000c0000002800801000000000400038400000308000000003000822020000000c000000300000003001022000000840400000018000000400014202000000000000002800000020000000c0000000000050800000210100000002000000140000001000061000000000600018400000000380000004000000000020040400000020000000600000008000384040000002800000040000c2020021040000000018000000500082202000084040005081800000020001420600000014000000080002103
  | 6, 1 => 0xc000000140000001000000060000000e0000001c0040880800000060000000c000000180000000000000000000000c0000001c000000200085100000000080001840c0000003000000010018a2040000000c0003080800000050000000c000000080000000000c51010000000a000000140000002800000030000000a000000140042081800000010000000c0000001000000038000000300000008003044000000002000000030010a202000000000000002800000060018a2060000000c00000010000000500000004000000140000002800c51010000000a000000140000000000000050001420000000004000000200002101
  | 6, 2 => 0x2000000140007080000061000000000200000004000000180000003000000080000000c0000001800000020000000e000000100064880800061000000000a00000008000000100000000001822020000000400000030000000300000002000000000000000800000050000000a00210400000000380000003000000020000000c0040880800000000000000800000018000000100000001000000000000000c00000028000000700192206000000180000000000c910100000002000000180000000800000040018a200000000040000003000000020000000c0000001800000018000a1000000000a00100400000000380000000
  | 6, 3 => 0xc206000000100000001800000070018220600038404000308080000002000142000000001c000108000000000000000000000000c0042880000000040000000c0000001800000020000000400000004000284040007080000000060000c2000000000c0042880800c91030000000e00000014008288080000006000000080001840c000000280000005000000040000001800000010000a103000802060010440000000038000000300004200001004040000001800000020000000e00028400008288080000001001922000000840000000030000000500182202000000080000001800000040000000a00000008004008000000000
  | 6, 4 => 0x142020000840c00000028000210100000006000000140000001000c51000000000400314408000508000000005000000060020040c0020080000000040001c2060000001c00030818000e103
  | 7, 0 => 0x60000000c000000000000002000000000000000c0000000000000020000000400000000000000000000001000000000000000c00000018000000100000006000000000000000000000030000000000000000000000000000000000000060000000c0000001000000030000000000000008000000000000000
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 14
  | 6 => 52
  | 7 => 17
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 112
  | 6 => 276
  | 7 => 32
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction7.dom, Restriction7.roots, Restriction7.goal, 6), (Restriction0.dom, Restriction0.roots, Restriction0.goal, 6), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 6), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction12.dom, Restriction12.roots, Restriction12.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 48, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction12.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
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
private theorem tagChecked : ∀ i, 0 ≤ i → i < 48 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 1 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 5 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 5 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 2 12 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → dat.check 5 i = true := (range_split z5_0 z5_12)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 5 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → dat.check 7 i = true := (range_split z7_0 z7_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction15
namespace Restriction16
def dom : Nat := 0xaaaaaaaa00000000
def goal : Nat := 0xa8a0a88000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f0, 4), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xff00ff0000000000
def goal : Nat := 0xec00e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xcc00cc00cc00cc00cc00cc00cc00cc, 6), (0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction5.lower
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff00000000
def goal : Nat := 0xe8c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def essential : List (Nat × Nat × Nat) := [(187647121162240, 42, 43)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction4.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xffff000000000000
def goal : Nat := 0xece0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def moves : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa, 15), (0xcccccccccccccccc, 62), (0xff00ff0000000000ff00ff00, 24), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction19
namespace Restriction20
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xece0e8c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53), (41, 43), (41, 45), (42, 43), (42, 46), (42, 58),
  (44, 45), (44, 46), (49, 53), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54), (56, 58), (57, 59), (57, 61),
  (60, 61), (60, 62), (32, 38), (32, 39), (32, 43), (32, 45), (32, 46), (32, 53), (32, 54), (32, 55), (32, 58), (32, 59),
  (32, 61), (32, 62), (34, 63), (35, 63), (36, 63), (37, 63), (41, 63), (42, 63), (44, 63), (49, 63), (50, 63), (51, 63),
  (52, 63), (56, 63), (57, 63), (60, 63), (32, 63)]
def dictW : Nat → Nat
  | 0 => 0xfff0fff000000000f0f0f0f000000000f000f00000000000c0c0c0c000000000a0a0a0a00000000030303030000000000ff00ff000000000000ffff00000000
  | 1 => 0x3f3f3f3f000000003f003f000000000033ff33ff000000003333333300000000330033000000000030303030000000002a2a2a2a000000002222222200000000
  | 2 => 0xa000a0000000000088888888000000008800880000000000808080800000000077777777000000005f5f5f5f0000000055ff55ff000000005555555500000000
  | 3 => 0xc000c00000000000aaaaaaaa00000000aaaaa0a000000000aaaa888800000000aa00aa0000000000a8a8a8a800000000a8a0a8a000000000a0a0a0a000000000
  | 4 => 0xeccceccc00000000ec00ec0000000000eaeaeaea00000000cfcfcfcf00000000cccccccc00000000ccccc0c000000000cc00cc0000000000c0c0c0c000000000
  | 5 => 0xf8f8f8f800000000f8f0f8f000000000f3f3f3f300000000f0f0f0f000000000f0f0c0c000000000f000f00000000000eecceecc00000000ecececec00000000
  | 6 => 0xff00f00000000000ff00cc0000000000fcfcfcfc00000000fcfc000000000000fcf0fcf000000000fcccfccc00000000fc00fc0000000000faf0faf000000000
  | 7 => 0xfffff00000000000ffffcccc00000000ffffc0c000000000ffffaa0000000000ffff888800000000ffff000000000000ffc0ffc000000000ff00ff0000000000
  | 8 => 0xfffff0f000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x25240006320c35890fff38106023c7fff83f80ff01ffffc003fff
  | 1 => 0xbf7fffe7fe7ffdbb3fff39f3e1cc180001c01f000c8c000078e07
  | 2 => 0x70a0001f018c0244c000c60c1e094d00018c83ec4260000c041f0
  | 3 => 0xfffffffffffffb870000f80fe03fefffffffe3fff373ffff871f8
  | 4 => 0xfbfbffffcfffcfff7fffffffe3f7f7fffe7ffcffb597fff39be09
  | 5 => 0x202000018001800000000000000000000000000
  | 6 => 0x20200006000c0020a00001801d800400000000e00020000000070
  | 7 => 0x129a00031907d894400018c80e04a08000c64006
  | 8 => 0x64600003c703830000001e00000100000001c000000000000000
  | 9 => 0x64600003c7038020000000380094d00018c83ed6ecfffce7cf87
  | 10 => 0x48000018c00002040000c00c00099980018f1f0e0cac000078e77
  | 11 => 0x4c9c0018f183f244c000c60c1e3e6e7ffff0e3f09130003183078
  | 12 => 0x48d80018c1f3c2363000c1ef81d0300006007c00d170003d831f8
  | 13 => 0x7080001f018003820000f8038013b780063f7cfe9c000031f8000
  | 14 => 0x7f04001ffe0033f80000fff0001c380007c07f00e1c0003e03f80
  | 15 => 0x7f80001fff8003fa3000fff381dfc00007ff8000fe40003ffc180
  | 16 => 0xff30003fff078
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x4082201420000000000000000007183580b6000007c0037bf
  | 1 => 0x7ce3fe56f80003041942a100001820ca15080000c10650a84
  | 2 => 0x810c0089000004286214580000316398a7c800010a1885160
  | 3 => 0xe58f6adf2000070c7946e90000275b35a2f600010a1885160
  | 4 => 0x1af3dcfeb48000b559d6ba340004f9c77d8b6000254631ac09
  | 5 => 0xfffe810c008907fff2861180a5bfff9020880509fffc208020012
  | 6 => 0xfffec18e209d27fff6ae7394fdbfffb5739ca7edfffd2a98a5172
  | 7 => 0xffff0210012007fff6ae7394fdbfffb5539ca2e5fffda99ce42d6
  | 8 => 0xffff7af3bd74fffffbd39deb06ffffd8a4ca5d09fffe34e12a41b
  | 9 => 0xfffffbffbdfdffffff1cf94fe93ffff7ffbdeffffffef5e77ae9f
  | 10 => 0xffff9e7cd722dffffc18e00d483ffffeffef7f7ffffffffffffff
  | 11 => 0xffffdffef7bffffffefff7bdffffffe7df35eaf7ffff3ef9af57b
  | 12 => 0xffffffffffffffffffdffdefeffffff8e7ca7f49ffffbffdef7ff
  | 13 => 0xffffe31f29e907ffff14f94ba13ffffffffffffffffff83ffc840
  | 14 => 0xfffffcdffe56b7ffffe0fff2103ffffeffef7f7fffffc73e53fa4
  | 15 => 0xffffff1fffeb07fffff7fffbb7ffffff9fffd8b7fffffb3ffdbe4
  | 16 => 0x1fffffeffffd7b
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x74c501a47ecd19e476e1628474e5aa5468c501e470d101a4
  | 4, 0 => 0x74e562546af1c2c46615d38588c4aba72d501e574e162332af5cac46795d325884f2b462b119e574e14203cafd62342795d384680d2b86ad101e574b119e1cae1a2c46695d31588cf2ba66a919e574e1aa03cae9c2f46615d386680f2ba70b119a574e182330af162342795d386a9502bd70b12a3574d58a03cae9c2c4e795d3858a0b2ba58a509e574c562334aedc2c46615eb86a80f2ba589919e5
  | 4, 1 => 0xe98ac40795d385c8cf2ba70d501a5
  | 5, 0 => 0x74e16254681803a70d501e574e16294679803a70b0f0c500f5c2c46795d2c548d09e674e162330599d38588cf04600e9c2c4669403b70b119e574e16ac46799d38588cf0f674e16233c759d3562b119e674e17ac46799eb8588d01e674e16214079803c70b119e574e16233c1d9d3858ad19e674e182c46799d38588cf9e67ee162a46799db8588cf16600e9c1e18195d2c4684f1b674e192c46799d386ab119a674e16233c159d38588cf06674e16233c519d39588d01e6
  | 5, 1 => 0x74e162846799d386a8d01e674e16233c31803a4678301500e161e1801403a70b080c574e162336619d38588cf03674e16233c21803a5878601570d5a2c46799d38588cf15674e16233c5d9d38588cf11674e16234079803f70b119e574e16233c299d38588cf13600e98ac46794038588c800574e1aac46799d38588cf0b600e9c233c195d3866b119e674e16233c099d38588cf1a674e1b2c46799d38588d11e600b119e0201403a588c801578e16233c6d9d3862b119e6
  | 5, 2 => 0x1d386ab101e674e16233c719d384680f18674e1bac467980384678300500e9c2320195d38588cf0d674e16233c499d38589119e6
  | 6, 0 => 0x1f3a70b119e600e9c2c46795d38588cf0c674e162342799d38588cf18674e162340799d38588cf16680e9c2c46799d386ab119e600e9c233c19403a70b0f0c574e162a46798038588cf00500e9c2c4641403a588cf01574e16233c199d38588cf1b6
  | 7, 0 => 0x3a70b119e5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfa7d1293d847f93fcccb7f1ebcdc8a759d99590c6ee15286
  | 4, 0 => 0xfdc0077ff7e734ebf649fc75f481481af17ae98bd6203247c89771fec4360840c1760d20c1161fbab5a9510cb256e21dae7c794b9e696f95996642ee9915332686f14a86864ab4fa85b9925b6a07a6dc67c50e85627251d25792ae7451e6866342ba733934a8caf92d87661b250202fb1f0a095f1df3954c193e6ae6128d0a930a8eed17019d8fff00fd076e
  | 5, 0 => 0xca66da1dc8ee5ffdc7a95918c66af452c592e74cc39714fec37e053db9ada3f1b54d51dab3ec336ab1763aeeafda3073afc0af2daa553329a1ac64819f8f249e9f2a12149690a3ad864ab4fa82f5153782179edc81736b787b4160df7a8249d2789b2be977d8198f75df633b74925b83734a33a3714e61556e4cffef6d3e86cb6c4d889e6a07a6dc6937cf5a68c29ff762e641fe5bee12675bb7034559e1078f5792ae744ce122184cd5ff05482a51af43ba2b0c3d11fafb399c8e0b39424da438a6d1de33cd1e8c297be6142531e9d023be05e92170acf6213f897d1f9a018318b3a7fb14bd8eeb110f842e0e59f4750e04d0880ac6ab6406fc9ee1003c2fa3
  | 5, 1 => 0xf98cf161f7c2be4af01a5016e3d03938d811a834d615d5e6d28681f4d09c6dceccc5ad0c
  | 6, 0 => 0xe6e264accb5058dbc7a95918c1317f59a9438ef5a1ac64819e0938469b9c987282179edc7b4160df68c29ff74d00bdba2820a0302624cde21679ec4e0ac6ab6405d03a3e
  | 7, 0 => 0xcb5058db
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfaaef4edeac9b533e95dfcb0e85d2f08e45f688dd8dd15e8cbe3beeecb60a481cb5058dbc0da915ab5f203d4b36224499f8f249e9b3737b895f17cf890b34312904dc6998b50a49a8b04351c854012e6781411e8764426866bf23b336a3f2c426838df2063d26fcb63b1639d63341f7462e641fe5b9295ea5b09e81f558008ce4dc774f54ce1221834d9c0ad3302a38f321775d22f66e89829e023fd29a5ee602655c3552319b76d0c520bd608465ec10272003c0195ed24000efc97
  | 5, 0 => 0xa126a21a9fc999109e0938469b9c98729600607f95f17cf895e4f9289474b50a8ac917f689f3ce09886c2e39884c27bc8792177386bd6ae17cf4325079ecfb6978e87517753a3ce76fa73b586e80a8a56c82f4996a94af7a671f6adb664c34906622dd58626c4d755fb4155f59e2945757b71912539a166a4d00bdba46a7e730466a38fd455253a1450ed66b440cda8143bfa17c390affdd38915a47354d07ed34d24ccf340607e130d1077b306abf262f73741d2b0d14e829e023fd2820a0302624cde22585ab0423f9ff8f228c3a611f939a9e1e08803c1679ec4e14f8c86410d3f5ce10abdce00a716f01097836d505d03a3e048b5e8f02fe6f9f00b82d31
  | 5, 1 => 0xff898614ff2c85ddfdcbb879fd6dbe1ffaaef4edf6231671f4b35d49f3fdf22ff3240c55e6e264ace1838bfade552788dbe8a029d689c777d5a26ecad05a0d36ce4f48adcb5058dbcb03efa9c813f0ffc4663467c1317f59c00f042bbe9ace80bceed3fbbb611862b636e813b4ba2025b0d1d754afad79d3a9787eafa9438ef5
  | 6, 0 => 0xfdcbb879fd6dbe1ff3240c55dbe8a029afad79d3a126a21a8ac917f66c82f499664c3490466a38fd440cda8134d24ccf340607e1048b5e8f
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x200002c91000000100000000030000200000000000000100003000000000300001000000000300003000010000000002c9101c110000001c9101000000000300001000030000300003000000000200001000030000300003000030000200001000030000200003c1101c9100c11000000000003
  | 5, 0 => 0x20000100000000020000000001000020000300002c0102000000000100002000010000300002000010000000002000000000000003000000000100001000020000000001000010000000002000000000200001000030000300002000010000100001000010000300002000010000200000000010000000003000000000300001000000000100001000000000300000000020000200002
  | 5, 1 => 0x200002000020000100002c01020000000003000000000200003000010000000002000000000200000000000000200003000010000100000000010000300000000000000000000000010000300000
  | 6, 0 => 0x200001000000000200001000000000100000000000000000002000010000200002
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 46
  | 6 => 46
  | 7 => 39
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 35
  | 5 => 73
  | 6 => 17
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 47
  | 5 => 96
  | 6 => 14
  | _ => 0
def facts : List SliceFact := [(Restriction16.dom, Restriction16.roots, Restriction16.goal, 5), (Restriction17.dom, Restriction17.roots, Restriction17.goal, 5), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 5), (Restriction19.dom, Restriction19.roots, Restriction19.goal, 4)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 65, 7, 64, widthAt, 20, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction17.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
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
private theorem tagChecked_60 : ∀ i, 60 ≤ i → i < 65 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 60 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 65 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60)))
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
private theorem z5_72 : ∀ i, 72 ≤ i → i < 73 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 1 72 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 73 → dat.check 5 i = true := (range_split (range_split z5_0 (range_split z5_12 z5_24)) (range_split (range_split z5_36 z5_48) (range_split z5_60 z5_72)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_12 : ∀ i, 12 ≤ i → i < 17 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 5 12 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 17 → dat.check 6 i = true := (range_split z6_0 z6_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 1 0 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → dat.check 7 i = true := z7_0
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, dat.check s i = true := by
  interval_cases s
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
  · intro i hi; change i < 0 at hi; omega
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
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeee0eac000000000ece0e8c000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 41, 105)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xece0e8c0ece0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18446744069414584320, 13, 45)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction22
namespace Restriction23
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xece0c8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(78919881707896124284348661760, 67, 75)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction23
namespace Restriction24
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeee0eac0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def pairs : List (Nat × Nat) := [
  (97, 105), (98, 102), (99, 103), (99, 107), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (106, 122),
  (108, 109), (108, 110), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (120, 121), (120, 122),
  (124, 125), (124, 126), (96, 102), (96, 103), (96, 105), (96, 107), (96, 109), (96, 110), (96, 117), (96, 118), (96, 119), (96, 121),
  (96, 122), (96, 123), (96, 125), (96, 126), (97, 127), (98, 127), (99, 127), (100, 127), (101, 127), (104, 127), (106, 127), (108, 127),
  (113, 127), (114, 127), (115, 127), (116, 127), (120, 127), (124, 127), (96, 127)]
def dictW : Nat → Nat
  | 0 => 0xaa00aa00000000000000000000000000a0a0a0a00000000000000000000000008888888800000000000000000000000055555555000000000000000000000000333333330000000000000000000000000f0f0f0f00000000000000000000000000ff00ff0000000000000000000000000000ffff000000000000000000000000
  | 1 => 0xcccc0000000000000000000000000000ccc0ccc0000000000000000000000000cc00cc00000000000000000000000000c0c0c0c0000000000000000000000000aaaaaaaa000000000000000000000000aaaaaa00000000000000000000000000aaaa0000000000000000000000000000aaa0aaa0000000000000000000000000
  | 2 => 0xeeeeaaaa000000000000000000000000eeee0000000000000000000000000000eecceecc000000000000000000000000ee00ee00000000000000000000000000eaeaeaea000000000000000000000000e0e0e0e0000000000000000000000000cccccccc000000000000000000000000ccccc0c0000000000000000000000000
  | 3 => 0xfafafafa000000000000000000000000faf0faf0000000000000000000000000f0f0f0f0000000000000000000000000f0f0c0c0000000000000000000000000f0f00000000000000000000000000000f000f000000000000000000000000000eeeeeeee000000000000000000000000eeeecccc000000000000000000000000
  | 4 => 0xffc0ffc0000000000000000000000000ffaaffaa000000000000000000000000ffaa0000000000000000000000000000ff00ff00000000000000000000000000ff00aa00000000000000000000000000ff000000000000000000000000000000fcfcfcfc000000000000000000000000fcfc0000000000000000000000000000
  | 5 => 0xffffaa00000000000000000000000000ffff8888000000000000000000000000ffff0000000000000000000000000000fff0fff0000000000000000000000000fff0ff00000000000000000000000000fff0f0f0000000000000000000000000fff00000000000000000000000000000ffccffcc000000000000000000000000
  | 6 => 0xffffff00000000000000000000000000fffff0f0000000000000000000000000fffff000000000000000000000000000ffffcccc000000000000000000000000ffffc0c0000000000000000000000000ffffaaaa000000000000000000000000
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
  | 2, 0 => 0xa9128e3758391c5ceb40b3
  | 3, 0 => 0x89d44a491c3cb4ca4757492030b491b40b4cec44b4c247584d2b44b48dd449495d4474d6a44b4ba47594
  | 4, 0 => 0xb6a9112d6d91244b5a647512d7391d44b5c647512d6d91f4465b5d5112d6da1d34b5d246d12d6481d44b5b647512d6d91d44a5b647582d6d8dd44b5b647502d6d91d4485ba47512d6d91c44b5b647552d6d91d4d15b6484c2d6591d44b5b647912d7589d44b5ca474f2d6d9dd44b5c24751256d99d4475b6474e2d6db1a44b5be47512d6d91d6455
  | 4, 1 => 0x2d91d5d15b6b7512d6475644b5
  | 5, 0 => 0xb647512c36d6d91d44b6cad91d44b60247512c05d2d91d44b602d91d2c3502d91d4445b647512c26b6485d44b602d91d44b502d7512c15b647513cb6c2d91d44b6b647512c46b6c91d44b6b647512c56b647512c66b6475a44b6b6691d44b6b647512c96b647512c16b6475b44b6b647dd44b6b6475134b6b6475944b602d9112c25b6891d44b6b6489d44b6b6475130b6b647512c06b647512c76
  | 6, 0 => 0x2d91d44b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xbfdf13756d1e50cd469ca9f710fce020
  | 3, 0 => 0xfedc01fee2c9565dba56592b78fcf1997610da886b4ab39162ab05aa4c986b2a3a4a8539213faffc1978593d0d5ee836
  | 4, 0 => 0xf9e99c84f865214ef3b00967ec3a3705e944f476e216ed5fce94f07cce6bb3d6ce002f7bc8d947f2c1fee900b1ac6592b11a74bfa9f9a293a18ae995a0d09075a07bfd38905a3c588945a0688803384882e516ad78f9b2d37722f7ad756609f66eb819b76a2d9a25587547c656830591447ef39e2fd73a162a2a49cb247391a7153de7e11520bad8107dc813
  | 5, 0 => 0xfecd0aa3fb242f5df69ec5e1cc2fed68cbf5c762c74cda9ebbfac6a2ae46dba6ad838d1ca9f9a2939a776a22961648ea9608b21591772a4d8ef43de98b2218257e6d1ef7788824cc77a2b3866dfcc4e169ab9e125d791bb64819bb133e385e7e3c51e631353637553474910a2b37258e226cf3c320e8240a0131d073
  | 6, 0 => 0xa9f9a293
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
end Restriction24
namespace Restriction25
def dom : Nat := 0xaaaa0000aaaa0000000000000000
def goal : Nat := 0xaa80000088800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff00ff00ff00, 56), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction10.lower
end Restriction25
namespace Restriction26
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaaa0aa80a8a088800000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(226851449802204588149460533266538823680, 69, 85)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction25.lower)
end Restriction26
namespace Restriction27
def dom : Nat := 0xf0f0f0f0f0f0f0f0000000000000000
def goal : Nat := 0xe000a000c0008000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa, 7), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff00ff00ff00ff00, 56), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction27
namespace Restriction28
def dom : Nat := 0x22222222222222222222222222222222
def goal : Nat := 0x22202200202000002020200020200000
def roots : List Nat := [320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45194441469136314732359999741910589952, 37, 45)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction10.lower)
end Restriction28
namespace Restriction29
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeac00000c8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 63), (0xcccc0000cccc0000cccc0000cccc, 14), (0xf0f00000f0f00000f0f00000f0f0, 12), (0xff00ff00ff00ff00, 56), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction28.lower
end Restriction29
namespace Restriction30
def dom : Nat := 0xffff000000000000ffff000000000000
def goal : Nat := 0xeee0000000000000ece0000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928635746076935438991360, 57, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction19.lower)
end Restriction30
namespace Restriction31
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeee00000ece000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction30.lower
end Restriction31
namespace Restriction32
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeee0eac0ece0c8c00000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (66, 70), (67, 71), (67, 75), (68, 70), (69, 71), (69, 85), (73, 75), (73, 105), (74, 75), (74, 78), (74, 90), (76, 78),
  (77, 79), (77, 93), (77, 109), (81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (84, 85), (84, 86), (88, 90), (89, 91),
  (89, 93), (89, 121), (92, 93), (92, 94), (97, 105), (98, 102), (99, 103), (99, 107), (100, 102), (101, 103), (101, 109), (101, 117),
  (104, 105), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123),
  (116, 117), (116, 118), (120, 121), (120, 122), (124, 125), (124, 126), (64, 70), (64, 71), (64, 75), (64, 78), (64, 79), (64, 85),
  (64, 86), (64, 87), (64, 90), (64, 91), (64, 93), (64, 94), (64, 102), (64, 103), (64, 105), (64, 107), (64, 109), (64, 110),
  (64, 117), (64, 118), (64, 119), (64, 121), (64, 122), (64, 123), (64, 125), (64, 126), (66, 127), (67, 127), (68, 127), (69, 127),
  (73, 127), (74, 127), (76, 127), (77, 127), (81, 127), (82, 127), (83, 127), (84, 127), (88, 127), (89, 127), (92, 127), (97, 127),
  (98, 127), (99, 127), (100, 127), (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (115, 127), (116, 127), (120, 127),
  (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0x5555555555555555000000000000000033333333333333330000000000000000222222222222222200000000000000000f0f0f0f0f0f0f0f00000000000000000c0c0c0c0c0c0c0c00000000000000000a0a0a0a0a0a0a0a0000000000000000030303030303030300000000000000000000ffff0000ffff0000000000000000
  | 1 => 0xaaaaaaaaaaaaaaaa0000000000000000aaaaa0a0aaaaa0a00000000000000000aaaa8888aaaa88880000000000000000aaaa0000aaaa00000000000000000000a8a8a8a8a8a8a8a80000000000000000a0a0a0a0a0a0a0a000000000000000008888888888888888000000000000000077777777777777770000000000000000
  | 2 => 0xe0e0e0e0e0e0e0e00000000000000000dddddddddddddddd0000000000000000cccccccccccccccc0000000000000000ccccc0c0ccccc0c00000000000000000cccc8888cccc88880000000000000000cccc0000cccc00000000000000000000c8c8c8c8c8c8c8c80000000000000000c0c0c0c0c0c0c0c00000000000000000
  | 3 => 0xf0f00000f0f000000000000000000000eeeeeeeeeeeeeeee0000000000000000eeeecccceeeecccc0000000000000000eeeeaaaaeeeeaaaa0000000000000000eeee0000eeee00000000000000000000ee00ee00ee00ee000000000000000000ecececececececec0000000000000000eaeaeaeaeaeaeaea0000000000000000
  | 4 => 0xfcfc0000fcfc00000000000000000000fafafafafafafafa0000000000000000fafaf0f0fafaf0f00000000000000000f8f8f8f8f8f8f8f80000000000000000f5f5f5f5f5f5f5f50000000000000000f3f3f3f3f3f3f3f30000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0c0c0f0f0c0c00000000000000000
  | 5 => 0xff00ff00ff00ff000000000000000000ff00ff00cc00cc000000000000000000ff00aa00ff00aa000000000000000000ff00aa00cc0088000000000000000000ff00aa00000000000000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcf0f0fcfcf0f00000000000000000fcfcccccfcfccccc0000000000000000
  | 6 => 0xfffff0f0fffff0f00000000000000000ffffccccffffcccc0000000000000000ffffc0c0ffffc0c00000000000000000ffffaaaaffffaaaa0000000000000000ffffaaaacccc88880000000000000000ffff8888ffff88880000000000000000ffff0000ffff00000000000000000000fff0ff00fcf0cc000000000000000000
  | 7 => 0xffffffffcccccccc0000000000000000ffffffff888888880000000000000000ffffffff000000000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xc8c188c00000003c383803c1c1c282a51200000000cc00d38c80c6a242c443ffffff3030404f02030207f80ffffffffc003fff0007fff
  | 1 => 0xf5d56997fffffffccfc4b1cc3c27cdcf9dcffffffff0f1f1ff0f8f8022286600000000030384e03c3c2bb3b733ffffffccfcf0f3cf87c7
  | 2 => 0x828122800000003003b0031c0d8008008800000000000e00007030080810080000000300030030001bdfdfbfdffffffff3fff3ff3fff9
  | 3 => 0xa2a966800000003303b4e33c3d8288258800000000cc0e038cf0300a0894080000000330030e320018280250000000000cc00038c8000
  | 4 => 0xc08180800000003c003003c0018300060000000000f000000f00000808100800000003000300300018000000000000000000000000000
  | 5 => 0x2002200000000000380001c0c3f775e67fffffffff3f1ec7f0f0f0c8c188c00000003c383803c1c1c300060000000000f000000f0000
  | 6 => 0xe009c0000000003f0000e3e000002020b00000000000e0038077c00cac1aac00000003c3bb803ddcdc28aa59a00000000cc0ed38cf0f6
  | 7 => 0x50012000000000cc000030c000003aba7bb00000000fceef38ff7f70e8c9c8c00000003f3838e3e1c1c38aa79a00000000fc0ed38ff0f6
  | 8 => 0xf5f56bb7fffffffccffcb1cdfce7cdcf9dcffffffff0f1f1ff0f8f851312330000000cc0c3c30c1e0e140048000000003300000c300000
  | 9 => 0x5c013800000000cfc00030fc00016ceedde00000033cf0fdfbcf8fe5b31b730000000cf3c3c3ef3e0e164e4cce00000033c30fcc3c783e
  | 10 => 0x60000000000000f000000000000176f4eef00000033f3efec3f7f3f5d313b30000000cfcc3c30fde0e17234e2300000033f0e0ec3f0707
  | 11 => 0x61c1c3c0000000f00fc03f01ff0187000200000003c03f0000007006001c240000000f000003f01c30180000000000003c000000000000
  | 12 => 0x7e2a1808000000fff03b403c0019f827f020000003ffc00cfff80067e01fc00000000fff0003ffe0001c7048200000003f03f00c300700
  | 13 => 0x7f31ff30000000fffc3c3fffe0e1fa37f230000003ffce0efff87077e01fc00000000fff0003ffe0001f8aff9a0000003ffc0edffff0f6
  | 14 => 0x1fff86230000003ffffff00f07077ffe1008000000ffffffc0300019fff80000000003ffffff0000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xc08304228282032815100000000283081048830928801c40000000020400010204048000200000000000fc07c00377f0005bdf
  | 1 => 0x24a1949a8cb04a18c38240000000495108150d1c1710e0a0000000012544205434705c43828000000003830c10ca8b092ca05c4
  | 2 => 0xfffffffd95a6b64714bb1673c5dbfffffff45492c91450e4514f032fffffffc90a29603008b023045580000000dbd75a7f3fdd3f73eea9
  | 3 => 0xfffffffdb5e6b65734fb5e73c7dbfffffff6d49ac95cd0e479cf032fffffffdb4a6b65730ab1e72c5dbfffffff6d01a815cc08079ca020
  | 4 => 0xfffffffed8abd6abc28b23bc555bfffffffb602f02af08008ef0400fffffffe9abadf8b498fa2b46d7ffffffff868e36e2524368251a1b
  | 5 => 0xffffffff1f3cfbcd5d3db4d7e8effffffffb6aef7eaf2e3e8ef1f5ffffffffedabbdfabcb8fa3bc7d7ffffffffb68ef6eaf2c368ef1e1b
  | 6 => 0xfffffffffc0fe0fff2203ffe9083ffffffff8f3c73cabf49fca7fc4ffffffffdfbfffefdfbfb7fffdfffffffffefffbff7df7fffbdfbff
  | 7 => 0xffffffff1c0ce0cd502034d68083ffffffffffffffffffffffffffffffffffffebffffffbafbffefdfffffffffff7bfdbffdbedffff5f6
  | 8 => 0xffffffff5f3dfbeddf3db5dff8effffffffcfdf3ef75f5f7f35fabbffffffff1f3cfbcd5d3db4d7e8effffffffc78f3ef3564b6d35ba3b
  | 9 => 0xffffffffdc0fe0efd22037fe9083fffffffefffbff7df7fffbdfbffffffffffbf3efbdf7d3dbef7e8effffffffe7efbff3d76fedbdfb7f
  | 10 => 0xffffffffe1c000f2a6d248010203ffffffff7effffbf7efedffff7fffffffffdf3ffbefdf3db7fff8efffffffff7affffbf6ebedffbf7f
  | 11 => 0xffffffffe3cf1cf2afd27f29ff13ffffffff8f2c73cabf49aca5fc4ffffffffe1cf14f2a6d27f29d713ffffffff872c53ca9b49aca55c4
  | 12 => 0xfffffffffdebd6fff6fb6bbd575bfffffffff2bfdbffcaacfffb576fffffffffc0fe0fff2203ffe9083ffffffffff3ff3ffffc9fffffe4
  | 13 => 0xffffffffff3ffbffff3dbffff8effffffffffaffffffeebefffbf7ffffffffffe3ffbfffb2dbffef8effffffffff7bfdbffdbedffff5f6
  | 14 => 0x3ffffffffffef7fffffffaef5fdffffffffffff296ffffffca31475bffffffffffc003ffffff2004080
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0x2c85d3c143cee81c3
  | 3, 0 => 0xcae85e4b9f50f4ba048f4ead85d4ba740f4dae85c4eaf81c4cef85d4b2154c4d2e85d4
  | 4, 0 => 0x3acaf85e5eaf7d43d7abe048f5b6b8553178b617555e72be1797abe740f5eb6be17178be07155ead855317ad2f85d5
  | 5, 0 => 0xe32be17956e2f7d550f6e2f81548f6038b6154c5e2f9d540f6e2d85f54f6e36be17156e32be17896e2faa740f6e34be17556
  | 6, 0 => 0xe31be38553dc0e31bcf1846e31bea5503dc0e31be654a6038be154701b8c6f85d54f7e31be154f15f8c6fa2154f7038def7d53db8c6f8553c27e2faa78553df8caf8553c97038c6f8585580e31be11c66038daf8523db8c6f85e5497038caf8553d80e2f84f1806038c616953db8c6f8553c87e31be154f2df8c6f85550f7e31be16553df8c6f85544f7038c6fa903d80e31bd754f6e31be98553dc0e2f9e154f6e31be154f05f8c6f8553cd7e31be48553df8daf85548f7
  | 6, 1 => 0xe31bd51c46038c6f8153db8def8553cc7038c6f85e2580e31be17156038c6d8553d80e34be154c6038d6f8553db8c6f8553c37e31be28553dc0e2f54f1006e31be58553df8c6f8553ce7038be16d53db8c6f85654f7e31be15533df8d2f85f54f7
  | 7, 0 => 0xe31be154f29f8c6f8553c07e31be68553df8c6f8553c47e31be154f19c0e31bd53c46e31be154f31f8c6f8553c77e31be17953df8c6f85548f7e31be15503dc0e31be15476e31bea8553df8c6f85f54f7038be154f01b8db1be154f7e34c6f8553df8df1be154f7038c6f84f19b8c6f8553c97
  | 8, 0 => 0xe31be154f6
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xdd85ce718c3bff60555161ff
  | 3, 0 => 0xeb7a143fe84e7084dd18da02caccfdf69ebb848d94f2397b4753669145b727ff40f8c9561f7df92d
  | 4, 0 => 0xdd7c18d1da507516cf1ade94cee7400fbcb50440bbfeaea290bd891f86f43e0d393b6cdb2e3ff8db117ffdbf
  | 5, 0 => 0xcf641f1bcc387b60c102e4de9e1a3e1682a58f697b4e881878dc44576aa4ca87650d588d03680409
  | 6, 0 => 0xfe74ba7af8f19e8af64bcbf5efabaa76e994b30ee625dddee4cd3ddfe2df9440e226a750e151a343dd9ecafddb6f16d1d963705cd0e010e3cfa739f2c6e59fd3c20187e1bbb2f9c5b5580abab0d88737ad013c87a887e7ada61db1449d8792829d57554c9c8ce1e4998d69fa8a5999e687e909da849563ce8041276a7e95fb4b71b96b856a9a9d5f5f6b37ed598e704954f0091e4d7f529747bf5f1445eef3ef41670dbd2ecac6282b779e7827d2d1f425e40fb3237f80f31b5e6d210c1a782c00a3bc5a
  | 7, 0 => 0xf84c2d51f553222edb49c097a2461b7a9570bb8b91968d8c8782eb1a82c350617aaea52f715c2b115d128af25c7faa3c541707813e738ef73ba9babf389276062cd8dda71813c5981362fa7c0cefe9c9
  | 8, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 5, 0 => 0x87e61c878627d237849563ce7fd1653b7ebd5d487c7f97747a17840e79ba6dd378a8bfe67889310b780b13f3764b98a375c3ee66756d6f2774f2f8a473054f056f5d9d376c0a75876a9a9d5f69156d7c67ce83816676e6c265c245cc6105cba8602eb7075e53fb0c59989d7157c3a585569a538d563fc84b55d758ca54f92f4e4aef5f9a4580d51f44463a933d26f74c3ca3a8143bf2c0c53984759935ad9e0b34aefc8f333c45de2cb29ca92b81cba02b779e7829f651ca28b7779126b8b4ed25e40fb32422ce6a23e8596323df5a6223726b4f2210c9cc2208dd1a20a2b2961f17e5331d2a3b9416f2dfd714bb1e931172e7f20f6563aa0ebbb6100b2ab837
  | 5, 1 => 0xfe928788fc02c5f8fac05824f8f19e8af1cbc30aefa17d4eef8997d7ed1a6178ec2fb57cec213689e9b42b0ee994b30ee74be3dbe35ada91e2df9440dd1fb8f3db519e6fdb2e0efdd942edf5d6d78938d41f700dd0ea3e0bd0e010e3d0da094acde4c8c7cad346a3c8912337c45de43bc3beaca8c38ffca9c0711028c06b84f8bf28d25abef080edbee00b22bc2e775abb9d593db8e0a29fb75a013fb637c86bb609ca78b435aafab33d84f7b2b8bcfcb0b1d84cac4bee40ab2d746eaab748e0a9a16080a54a657ba4e544b3a406e1a39a21475892518ff79210339d8917594f
  | 6, 0 => 0x419c046a4111efac401342533ff3b0c23f7a54163f7774333dafbaaa3c46a09c3c272c663b51cf553a22940739aeb8e838df0460383f62ba35e5f93d3296d4a5326bd63f3132d0342f9dc9822eb6289e2c79dc412b862b142a1f679829dd6802281bb1332596765024a5767f244404ce23eea4b423c45027236ee266235d3e3722f24b18227ab9b221bc48511fcb35da1d3f22fa1bdc97a61b2931cf1a728e0b19992de31966636f17a8a5df176c148516ae892915ef509b159467eb14db623012e90b2612b537ef119da21d0fd859330f48b5ec0cfe4fee0bae98a50b10e4040ad45ff40ab03b9709a12c780684d54b06578c450622d9a503c673b60181e5d6
  | 6, 1 => 0x8a89785289c82b008967da5d8871e81687c3bb4d8757ab4f85a05ec88578dcf383fe608d83e7120f83affe0382c3506181f9c0ec7f0666067e832c367d655db77ce380927c3c91ce7b983a5f79254d1578be364b781d5c3175f4621373c899e97307da7572dd1d5a72c0b65d72b265a071756e7e70e5eac66d6bb4b66b6f7b5c6b4f60d16960e1146814ce7e67e6d614672384fb668ffec5644507ed609d0e645e49cde45d253cfa5bed38c458a69ca756364953555a96ff550dad0753f5d18b5307bb3f5298855f525e6cec5050a1e44f94316e4e4911e44dada1d04d82c0d84cbcdbe84bbeb15c4b83592c473a911d46c70034469487e94474e55e41e29742
  | 6, 2 => 0xce3371ffcbe134e0cbcf7584c9e893c2c8b830cbc815c229c72ebb62c719fbe5c414f9b2c3d68f07c3562770c1cd926ebdb0ca75bd0df7b5bcfe986cbc206ef0bb6075b4bb417c3eb8d83150b684c659b4f94c83b3a49f9cb2a5a02fb1ef0220b0177bebaf8b58c2af11787aad3c6fd2aba6d265aad909f3aa8de797a839805da8113b9da75b56e1a671e36fa5d15a44a3f9d106a388b541a320f671a2461b7aa20e1cdea0f9aeb49f3a29c09e76a54e9da562019d15a48e9d12814b9c88fbaf9b4118e19b350ead9854aaeb975d324696ca5190963883fd9570bb8b95231b6794f3db6694a9de90921495bd91a25f638e61aed58dc195ce8d93e2e28ab70a54
  | 6, 3 => 0xfccb11c7f93803aff8d80932f8aaa4eaf6d8e801f553222ef3eeb661f34782eaf3335a80f32b67d7f2067172efa17d4eef8e932fee596d49ed3845b7ed103450eca56501ebd407d7e49b982ae4804c7be43cc246e2d8f289e2697b54e23aba35df8d7722ddc1ca9edc90c2cedbbe23a5dbb08cd0d9360f9bd793c3a8d71f0508d6ee0c7ad6dac616d603929ad50839f5d462a8d3d3734fa1d34cd5f0d344e2acd2d78723d229649bd1ce41fad0c9f2e0cfbb62dfcf9f8124ceb8a3b2ce9949bcce61ee99
  | 7, 0 => 0xf9ddd615f49f80c6efa17d4ec51de0f9bed5b13ebea7fe26b9a1e78cb1be7e3fa34381329a3d12338b06a46882b0664181a34e67815f13d5808f4afe7fc738136abdfa6268b2219f53918ac24e6626c94459b3f04107d8883034545d29ec24a22721ad5314b0c4af
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 5, 0 => 0xcc13008000000001904402020000000a000000180000001d05042020000000c00000014000000253101202000000080000001a028010154484202429084020000000c000000321484200a010a40350214806902090054041202a610a40041100808000000180000006a4082400000000068884901000000060000000600000012906290020480202000000040000000e9082900d01052010000000b4831480212841010000000300000006411008000000002800000030000000a0000000c0000002d04c4200a890840200000010000000200000004609804014d2108029880900d048420200000006000000160a8210153041200
  | 5, 1 => 0xd4c104802a220101000000040000000600000000000000100000003000000080000001698209010000000340900400000000140000002425082010000000600000006a220101324c82000000000c0000000c000000180000004000000020000000c000000200000003000000080000000800000028000000382a084028521080a824210000000003a4082404c5310800000000100000003a810a405454008080000003530412010000000800000016a22010080000006000000060000000a9a2010000000002000000060000000c000000252105202
  | 6, 0 => 0x8220000000008000000180000006000000080000000800000018000000100000008000000000000001800000020010020200000014000908080080100000142040000000800070800000610000000000000084040000001000000020000000000018408000508000000006000000040000001000400800000000300000000000284000005081000000040000000a0000000c0040880000c910000000006000000180080081000021020000000a0000000c0040880000000050000420400000014000000080000003000802000000001000000020000000300082204000484040000002000000050000000400000018000000000104102
  | 6, 1 => 0xa000000140000000000801020000000c00000008004208000012102000000060031440000000020000000300000002004204040000000000000040000000000048404002008100105101001902000000000c000708000000004000000060031440000000020000000000000000000000080000001800811020000000a00000000000000080000005001822000000000400000018000a10100000004000000180000001801091010000000a0001840400000020000610100000006000000100064880000000040000000a0000000c0003080000401010000000a00000000000000300040100000000020000000c000000080000006
  | 6, 2 => 0x182200000284000009081000000040020a2040040040400000030000000500000002003144000000001800c010000000008000084000080881000000060000000c0000000c00000010000000300082200000000040060080001041010000000800000004000000180000004001882000000000c0000001001091020000000c000000180003080000411000000000800018408000000080000004000000040000000800000018000000500108202001004080001080800000060000000400000010000000180084100000042000000001000030800000000400000004002144040000002000000030010a20000000004000000280000005
  | 6, 3 => 0x20010a200000000040000001000000040000000a0000000400000000000000200000002000000100000000000021000000000a00210408000000080002102000000000000000c00000018008510200014202000184040000002000000050000000000028400000000080000001000000060000000800000008000000300000000000184040000001800000000000000a0001840400000018000000500014202000000000000000800061000000000800038400008408100000003
  | 7, 0 => 0x400000000000000100000000000000000000000800000000000000000000000000000080000001000000000000000800000000000000100000002000000000000000800000000000000200000000000000080000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def NN : Nat → Nat
  | 2 => 3
  | 3 => 10
  | 4 => 11
  | 5 => 10
  | 6 => 49
  | 7 => 20
  | 8 => 1
  | _ => 0
def CN : Nat → Nat
  | 5 => 120
  | 6 => 241
  | 7 => 26
  | _ => 0
def facts : List SliceFact := [(Restriction3.dom, Restriction3.roots, Restriction3.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 7), (Restriction24.dom, Restriction24.roots, Restriction24.goal, 7), (Restriction26.dom, Restriction26.roots, Restriction26.goal, 5), (Restriction27.dom, Restriction27.roots, Restriction27.goal, 5), (Restriction29.dom, Restriction29.roots, Restriction29.goal, 5), (Restriction31.dom, Restriction31.roots, Restriction31.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 59, 6, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction24.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction26.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction27.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction29.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction31.lower⟩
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
private theorem tagChecked_48 : ∀ i, 48 ≤ i → i < 59 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 11 48 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 59 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 (range_split tagChecked_36 tagChecked_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2_0 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true :=
  span_ok (by decide +kernel : span (dat.check 2) 3 0 = true)
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → dat.check 2 i = true := z2_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 10 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 10 → dat.check 3 i = true := z3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 11 0 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → dat.check 4 i = true := z4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 10 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 0 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → dat.check 5 i = true := z5_0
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → dat.check 6 i = true := (range_split (range_split z6_0 z6_12) (range_split z6_24 (range_split z6_36 z6_48)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_12 : ∀ i, 12 ≤ i → i < 20 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 8 12 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → dat.check 7 i = true := (range_split z7_0 z7_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 0 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → dat.check 8 i = true := z8_0
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, dat.check s i = true := by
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_5 : ∀ i, 5 ≤ i → i < 9 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 4 5 = true)
private theorem rootChecked : ∀ i, 5 ≤ i → i < 9 → dat.root i = true := rootChecked_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 9 :=
  dat.lower 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Restriction32
namespace Restriction33
def dom : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def goal : Nat := 0xaaa0aa80a8a08880a8a0a880a8a08880
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(226851449802204588161758175001890652160, 5, 21)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction33
namespace Restriction34
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeac00000c8c00000e8c00000c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(3461478421054147158229952621488810, 10, 11)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction34
namespace Restriction35
def dom : Nat := 0xffffffff
def goal : Nat := 0xece0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(4278255360, 3, 11)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction35
namespace Restriction36
def dom : Nat := 0x33333333333333333333333333333333
def goal : Nat := 0x22202200202000002020200020200000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(45370982256125128461783280990902428194, 20, 21)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction28.lower)
end Restriction36
namespace Restriction37
def dom : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal : Nat := 0xe000a000c0008000c0008000c000800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(19938724177560138852511764592019377920, 3, 11)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction37
namespace Restriction38
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeee00000ece00000ece00000ece00000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340277174624079928654192539534171832320, 89, 121)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction30.lower)
end Restriction38
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeee0eac0ece0c8c0ece0e8c0ece0c8c0
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (2, 6), (3, 7), (3, 11), (4, 6), (5, 7), (5, 21), (9, 11), (10, 11), (10, 14), (10, 26), (12, 14), (13, 15),
  (13, 29), (13, 45), (17, 21), (18, 22), (18, 26), (19, 23), (19, 27), (20, 21), (20, 22), (24, 26), (25, 27), (25, 29),
  (28, 29), (28, 30), (34, 38), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (37, 53), (41, 43), (41, 45), (41, 105),
  (42, 43), (42, 46), (42, 58), (44, 45), (44, 46), (49, 53), (50, 54), (50, 58), (51, 55), (51, 59), (52, 53), (52, 54),
  (56, 58), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (66, 70), (67, 71), (67, 75), (68, 70), (69, 71), (69, 85),
  (73, 75), (73, 105), (74, 75), (74, 78), (74, 90), (76, 78), (77, 79), (77, 93), (77, 109), (81, 85), (82, 86), (82, 90),
  (83, 87), (83, 91), (84, 85), (84, 86), (88, 90), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (97, 105), (98, 102),
  (99, 103), (99, 107), (100, 102), (101, 103), (101, 109), (101, 117), (104, 105), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110),
  (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123), (116, 117), (116, 118), (120, 121), (120, 122), (124, 125), (124, 126),
  (0, 6), (0, 7), (0, 11), (0, 14), (0, 15), (0, 21), (0, 22), (0, 23), (0, 26), (0, 27), (0, 29), (0, 30),
  (0, 38), (0, 39), (0, 43), (0, 45), (0, 46), (0, 53), (0, 54), (0, 55), (0, 58), (0, 59), (0, 61), (0, 62),
  (0, 70), (0, 71), (0, 75), (0, 78), (0, 79), (0, 85), (0, 86), (0, 87), (0, 90), (0, 91), (0, 93), (0, 94),
  (0, 102), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 117), (0, 118), (0, 119), (0, 121), (0, 122), (0, 123),
  (0, 125), (0, 126), (2, 127), (3, 127), (4, 127), (5, 127), (9, 127), (10, 127), (12, 127), (13, 127), (17, 127), (18, 127),
  (19, 127), (20, 127), (24, 127), (25, 127), (28, 127), (34, 127), (35, 127), (36, 127), (37, 127), (41, 127), (42, 127), (44, 127),
  (49, 127), (50, 127), (51, 127), (52, 127), (56, 127), (57, 127), (60, 127), (66, 127), (67, 127), (68, 127), (69, 127), (73, 127),
  (74, 127), (76, 127), (77, 127), (81, 127), (82, 127), (83, 127), (84, 127), (88, 127), (89, 127), (92, 127), (97, 127), (98, 127),
  (99, 127), (100, 127), (101, 127), (104, 127), (106, 127), (108, 127), (113, 127), (114, 127), (115, 127), (116, 127), (120, 127), (124, 127),
  (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000777700007777000077770000777700003f3f00003f3f00003f3f00003f3f0000333300003333000033330000333300000f0f00000f0f00000f0f00000f0f00000000ffffffff00000000ffffffff0000000000000000ffffffffffffffff
  | 1 => 0x3030303030303030303030303030303030303030303030300000000000000000202020202020202020202020202020200ff55ff00ff55ff00ff55ff00ff55ff0000ffff0000ffff0000ffff0000ffff0000fcfc0000fcfc0000fcfc0000fcfc0000f0f00000f0f00000f0f00000f0f00000eeee0000eeee0000eeee0000eeee
  | 2 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000707070707070707070707070707070705050f0f05050f0f05050f0f05050f0f0303333303033333030333330303333303030f0f03030f0f03030f0f03030f0f
  | 3 => 0x11ff11ff11ff11ff11ff11ff11ff11ff11113333111133331111333311113333111111113333333311111111333333330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f0000
  | 4 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a00000000000000002a2a2a2a000000002a2a2a2a0000000022222222222222222222222222222222222222220000000022222222000000001f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1313131313131313131313131313131311ff11ff33ff33ff11ff11ff33ff33ff
  | 5 => 0x3333333333333333333333333333333333333333333333330000000000000000333333330000000033333333000000003333303033333030333330303333303033332222333322223333222233332222333300003333000033330000333300003232323232323232323232323232323230303030303030303030303030303030
  | 6 => 0x575757575757575757575757575757575555777755557777555577775555777755555f5f55555f5f55555f5f55555f5f555555555555555555555555555555553f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f003f003f003f003f003f003f003f003f003f003f003f0000000000000000003f003f00000000003f003f0000000000
  | 7 => 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8888888888888888888888888888888880808080808080808080808080808080777777777777777777777777777777775f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 8 => 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000a0a00000a0a00000aaa0aaa0a8a0a8a0aaa0aaa0a8a0a8a0aa00aa00aa00aa00aa00aa00aa00aa00aa00aa0088008800aa00aa0088008800a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a8a88888a8a88888a8a88888a8a88888
  | 9 => 0xaaaaaaaa00000000aaaaaaaa00000000aaaaaa00aaaa8800aaaaaa00aaaa8800aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888aaaa8080aaaa8080aaaa8080aaaa8080aaaa2222aaaa2222aaaa2222aaaa2222aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
  | 10 => 0xaaaaeeee0000ccccaaaaeeee0000ccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8aaaaaaaa88888888aaaaaaaa88888888
  | 11 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbafafafafafafafafafafafafafafafafafaf0000afaf0000afaf0000afaf0000af00af00af00af00af00af00af00af00aeaeaeae0c0c0c0caeaeaeae0c0c0c0cae00ae000c000c00ae00ae000c000c00
  | 12 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888cccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000ccc0c8c0ccc0c8c0ccc0c8c0ccc0c8c0cc00cc00cc00cc00cc00cc00cc00cc00cc008800cc008800cc008800cc008800c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 13 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcececececececececececececececececcccfcfcccccfcfcccccfcfcccccfcfccccceeeecccceeeecccceeeecccceeeecccccfcfcccccfcfcccccfcfcccccfcfcccccccccccccccccccccccccccccccccccccccccccccccc0000000000000000cccccccc00000000cccccccc00000000
  | 14 => 0xea00ea00c000c000ea00ea00c000c000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0c0c0c0c0e0e0e0e0c0c0c0c0e000e000e000e000e000e000e000e000e000e000c000c000e000e000c000c000dddddddddddddddddddddddddddddddddddd5555dddd5555dddd5555dddd5555d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5
  | 15 => 0xececa0a0ececa0a0ececa0a0ececa0a0ecec0000ecec0000ecec0000ecec0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae8e8e8e8e8e8e8e8eaeaeaeaeaeaeaea0000000000000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0eaeaeaea00000000eaeaeaea00000000eaeac0c0eaeac0c0eaeac0c0eaeac0c0
  | 16 => 0xee00ee00ee00ee00ee00ee00ee00ee00ee00ee00cc00cc00ee00ee00cc00cc00ee00ee00cc00cc00e000e000c000c000ee00ee0000000000ee00ee0000000000ee00aa00cc000000ee00aa00cc000000ee000000ee000000ee000000ee000000ee000000cc000000ee000000cc000000ecececececececececececececececec
  | 17 => 0xeeeec0c0eeeec0c0eeeec0c0eeeec0c0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaacccc0000eeeeaaaacccc0000eeeeaaaacccc0000e0e0a0a0c0c00000eeee0000eeee0000eeee0000eeee0000eeee0000cccc0000eeee0000cccc0000eecceecccccccccceecceecccccccccceeaa8800eeaa8800eeaa8800eeaa8800
  | 18 => 0xeeeeeeeecccccccce0e0e0e0c0c0c0c0eeeeececeeeeececeeeeececeeeeececeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaeaccccc0c0eeeeeaeaccccc0c0eeeee0e0eeeee0e0eeeee0e0eeeee0e0eeeecccceeeecccceeeecccceeeecccceeeecccceeeeccccaaaa0000aaaa0000eeeeccccaaaa0000eeeeccccaaaa0000
  | 19 => 0xf0f08080f0f08080f0f08080f0f08080f0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00000f0f00000f0f00000f0f00000f000a000f000a000f000a000f000a000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0eeeeeeeeeeeeeeeecccccccccccccccceeeeeeeecccccccceeeeeeeecccccccc
  | 20 => 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f0f0f000000000f0f0f0f000000000f0f0e0e0f0f0c0c0f0f0e0e0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 21 => 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f88888f8f88888f8f88888f8f88888f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f55555f5f55555f5f55555f5f55555f5f50000f5f50000f5f50000f5f50000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
  | 22 => 0xfafafafafafafafafafafafafafafafafafafafafafafafaf0f0f0f0f0f0f0f0fafaf8f8fafaf8f8fafaf8f8fafaf8f8fafaf0f0fafaf0f0fafaf0f0fafaf0f0fafaeaeaf0f0c0c0fafaeaeaf0f0c0c0fafac8c8fafac8c8fafac8c8fafac8c8fafaaaaaf0f00000fafaaaaaf0f00000fa00aa00f0000000fa00aa00f0000000
  | 23 => 0xfcfcececfcfcececfcfcececfcfcececfcfcccccfcfcccccfcfcccccfcfcccccfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfca8a8fcfca8a8fcfca8a8fcfca8a8fcfc8888fcfc8888fcfc8888fcfc8888fcfc0000fcfc0000fcfc0000fcfc0000fcf0f8f0fcf0f8f0fcf0f8f0fcf0f8f0fc00fc00fc00fc00fc00fc00fc00fc00
  | 24 => 0xfe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fe00fc00fc00fc00fc00fe00fe00fc00fc00fe00fe00fc00fc00fe00ee00fc00cc00fe00ee00fc00cc00fdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf8f8fcfcf8f8fcfcf8f8fcfcf8f8fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 25 => 0xfefe0000fefe0000fefe0000fefe0000fefe0000fcfc0000fefe0000fcfc0000fef0fef0fef0fef0fef0fef0fef0fef0fef0fef0fcf0fcf0fef0fef0fcf0fcf0fef0ee00fef0ee00fef0ee00fef0ee00fef0ee00fcf0cc00fef0ee00fcf0cc00fef00000fef00000fef00000fef00000fef00000fcf00000fef00000fcf00000
  | 26 => 0xff00aa0000000000f000a00000000000ff00aa00000000000000000000000000ff000000ff000000ff000000ff000000fefefefefefefefefefefefefefefefefefefefefefefefefcfcfcfcfcfcfcfcfefefefefcfcfcfcfefefefefcfcfcfcfefefcfcfefefcfcfefefcfcfefefcfcfefeeeeefcfcccccfefeeeeefcfccccc
  | 27 => 0xff00aa00ff00aa00fc00a800fc00a800ff00aa00ff00aa00f000a000f000a000ff00aa00ff00aa00cc008800cc008800ff00aa00ff00aa000000000000000000ff00aa00cc008800ff00aa00cc008800ff00aa00cc008800fc00a800cc008800ff00aa00cc0088000000000000000000ff00aa0000000000ff00aa0000000000
  | 28 => 0xff00ff00ff00ff000000000000000000ff00ff00fc00fc00fc00fc00fc00fc00ff00ff00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc00fc00fc00cc00cc00ff00ff0000000000ff00ff0000000000ff00f000ff00f000ff00f000ff00f000ff00ee00ff00cc00ff00ee00ff00cc00ff00aa00ff00aa00ff00aa00ff00aa00
  | 29 => 0xffcceeccccccccccffcceeccccccccccffcceecc00000000ffcceecc00000000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffc0eac0ffc0eac0ffc0eac0ffc0eac0ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00ec00ec00ec00ec00
  | 30 => 0xfff0faf0f0f0f0f0f0f0f0f0f0f0f0f0fff0faf000000000fff0faf000000000fff0faf000000000f0f0f0f000000000fff0aa00fcf08800fff0aa00fcf08800fff0aa00f0f00000fff0aa00f0f00000ffcceeccffcceeccffcceeccffcceeccffcceeccffcceeccccccccccccccccccffcceeccffcceecc0000000000000000
  | 31 => 0xffff0a0affff0a0affff0a0affff0a0affff0303ffff0303ffff0303ffff0303ffff0000ffff0000ffff0000ffff0000fff0ff00fcf0cc00fcf0fc00fcf0cc00fff0faf0fff0faf0fff0faf0fff0faf0fff0faf0fff0faf0f0f0f0f0f0f0f0f0fff0faf0fff0faf00000000000000000fff0faf0fcf0f8f0f0f0f0f0f0f0f0f0
  | 32 => 0xffffaaaacccc8888fcfca8a8cccc8888ffffaa00ffff8800ffffaa00ffff8800ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff8080ffff8080ffff8080ffff8080ffff5555ffff5555ffff5555ffff5555ffff3333ffff3333ffff3333ffff3333ffff0f0fffff0f0fffff0f0fffff0f0f
  | 33 => 0xffffee00ffffcc00ffffee00ffffcc00ffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe000ffffc000ffffe000ffffc000ffffccccffffccccffffccccffffccccffffc8c8ffffc8c8ffffc8c8ffffc8c8ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaacccc8888ffffaaaacccc8888
  | 34 => 0xffffffff00000000ecececec00000000ffffffff00000000cccccccc00000000ffffffff00000000a0a0a0a000000000ffffffff000000000000000000000000fffffcfcfffffcfcfffffcfcfffffcfcfffff0f0fffff0f0fffff0f0fffff0f0ffffeeeeffffccccffffeeeeffffccccffffee00ffffee00ffffee00ffffee00
  | 35 => 0xffffffff888888888888888888888888ffffffff00ff55ffffffffff00ff55ffffffffff00000000ffffffff00000000ffffffff00000000ff00aa0000000000ffffffff00000000fcfcfcfc00000000ffffffff00000000f5f5f5f500000000ffffffff00000000f0f0f0f000000000ffffffff00000000f000a00000000000
  | 36 => 0xffffffffccccccccffffffff00000000ffffffffccccccccfcfcfcfcccccccccffffffffccccccccf0f0f0f0c0c0c0c0ffffffffccccccccccccccccccccccccffffffffcccccccc0000000000000000ffffffffcc008800ffffffffcc008800ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffff88888888f8f8f8f888888888
  | 37 => 0xffffffffff00aa00ffffffffff00aa00ffffffffff00aa000000000000000000fffffffffcfcfcfcfcfcfcfcfcfcfcfcfffffffffcfc0000fffffffffcfc0000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffffccccccccffffffffcccccccc
  | 38 => 0xffffffffffffffffa8a8a8a8a8a8a8a8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff11ff11ff33ff33ffffffffffffffffff1111111133333333ffffffffffffffff00ff55ff00ff55ffffffffffffffffff00000000ffffffffffffffffffffffff0000000000000000
  | 39 => 0xffffffffffffffffececececececececffffffffffffffffe0e0e0e0c0c0c0c0ffffffffffffffffe000e000c000c000ffffffffffffffffccccccccccccccccffffffffffffffffcccccccc00000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffcc008800cc008800ffffffffffffffffc0c0c0c0c0c0c0c0
  | 40 => 0xffffffffffffffffff00aa00ff00aa00fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffcfc0000fcfc0000fffffffffffffffff5f5f5f5f5f5f5f5fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f000000000fffffffffffffffff0f00000f0f00000fffffffffffffffff000a000f000a000
  | 41 => 0xffffffffffffffffffffffff00000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8172037005c01b9ffffffffffff80063e2000f1f0000c7f0001e3c406700660198033ffffffffffffc000f0f00007c70001f870000f1e0007fff0003fffffffffffffffe0000007ffffff80000007ffffff00000007fffffffffffffffffff00000000000003fffffffffffff
  | 1 => 0x8c008c02300460000000000000001c1c0000e0e000380e0001c38015013400d009a00000000000000000ed00070f600003f6000e1da07d80fd01f407effffffffffffe001ff98003ffc8003ffc8007ff303fc07f80fe03ffffffffffffff000fffc001fffc001fffc003fff
  | 2 => 0x81fe03fc07f01ffffffffffffff8007ffe000fffe000fffe001fff80de01de03780ef0000000000000003efe0007f3f0007c7f000fefc04c00cc013006600000000000000018780003c1c000303c0007870015c05d807602ec0000000000000003bbc001dfdc0007fdc003bf7
  | 3 => 0xa242c4418906221ffffffffffff9818202781018078107007020201121622000000000000000000000c0c1013c080c000000000000000080a110424108800000000000000060009c040601c041c018080813ffc7b78fde3dbfffffffffffff0fffffc0fe3cfc0fff1fc1fc7bf
  | 4 => 0xa6c6ccc59b16663ffffffffffff9879e067870f827873f0270e1e0d26724664999233ffffffffffffcc30f0f04307c70431f870860f1e8dcb1dc63718ee7fffffffffffe6078f89e07c7c1e071fc1c0f8f1459d899b166c4cfffffffffffff3033c3cf021f1cf027e1ce043c7
  | 5 => 0xe8e9ccd3b34e6600000000000001f9c1e71f0f8e71f3f0e63e1e386460c46191862300000000000000f0e0e00f070700f1c0701e0e1c282a5124a4928900000000000000660069c640631c641c318c808c1415289000000000000000000000330034e3203180000000000000
  | 6 => 0x2ecedccc000000000000000000019f9e1e79f0f8e000000000000017466e46dd1b7230000000000000cfce0e3cf87073cf9c0739f0e1cb82b7126e49b89000000000000067e0069e7c0631e7c1c31cf808c5c01b803700dc0000000000000033f0000f3e0000f3e0000e7c000
  | 7 => 0xff7f7d3efcfbe9ffffffffffffffffe3ff8ff107f8ffc0ff9fe21ff8b9b1b962e58dcffffffffffffff031f1c7078f8c7063f8ce0f1e3c5479dcb113cee7fffffffffffff818887f87c7c63830047f0f8f15d9db99b766dccfffffffffffff33f3c3cf3e1f1cf3e7e1ce7c3c7
  | 8 => 0x2220001098000000000000000000181c2000000070107e00000007feffeefffbff77fffffffffffffffff1ffff8fcffffff8ffff1f3fcd4f954f353caa7fffffffffffff87888ff844647f871c47f08891fefffefdf9fff7ffffffffffffffffc7fffffe3ff1ff81fffffc7f
  | 9 => 0xa2a966929a4b3400000000000001981da719e1ec71907ec633c3b05154b34000000000000000000000cc0ed38cf0f60000000000000028a80004a68000000000000000006607680000001c641fb000000004450cc213086600000000000000030384e03c3c0e020fc0c07870
  | 10 => 0x7223e663c98f3300000000000007e181c3fe1e1e1fe107e1fc3c383900f201e4079000000000000003f0c000ff08000ff08000fe100014cce9dcd3734ee0000000000001987878fd87c7c7d871fc7b0f8f0a26246648992330000000000000cc0c3c30c1e0e30c181e3183c38
  | 11 => 0xf373e773cdcf3b9fffffffffffffe1e3e3fe1f1f1fe1c7f1fc3e3c39b9f3b800000000000000000003f0f1f1ff0f8f800000000000001cdc8000f3700000000000000001f878f880000007f871fc0000000e663ce67999e730000000000000fc3c3c3fc3e0e3fc381e3f87c38
  | 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffb0e0e1e1c3870f00000000000003c03f00fc07fc0fc07f80f80ff0187070f000000000000000000001e01f807e03fe000000000000000c38000070e00000000000000000f00fc000000003f01fe00000000
  | 13 => 0xf7d7edd7df5f6ebfffffffffffffe7fe27fe71f93fe7ff13fce3e4fafbb5fb6bedafdffffffffffffff33ff3c737ff9c737ff9ce6ffe7d77da77b5ded3bffffffffffffff99f8fe3987e7e39bfc7e730f9febaad32dacb6997fffffffffffffccfc4b1cc3c271cdf027398789
  | 14 => 0x7bfbf7fbefefbfdffffffffffffff3fff3ff3fff9ff3fff9fe7ffe7ff7ff77ffdffbbfffffffffffffffff8ffffc7e7fffffc7fff8f9eb6376ab6dadb558000000000000cf3c077ef2233bef38e3bde444e
  | 15 => 0x2228661098433000000000000000181c2701e1e070107e0603c3800100110004008800000000000000000e000070300000070000e0c0282a5124a4928900000000000000660069c640631c641c318c808c101020104041008000000000000030003003000180300018060006
  | 16 => 0x1010000000000000000000000000000000700070000000004140914105048a00000000000000c00ec00c703600c0076018e0d82080488082024400000000000000600700063818006003800c7060101020104041008000000000000030003003000180300018060006
  | 17 => 0xa0094012804a0000000000000001980007190000719000063200005004a00000000000000000000000cc00038c80000000000000000000800884060044000000000000000007000038181c001f800070600001048202082400000000000000000000e01c300e000e00c03840
  | 18 => 0xa0894092824a040000000000000198018719000c719000c63200305004a00940250000000000000000cc00038c800038c80003190000288a5984a612cc00000000000000660709c678781c641f818cf0e01415289252494480000000000000330034e320318e320e18c64046
  | 19 => 0xa2a000129a000000000000000001981da000000071907ec00000005004a00948250000000000000000cc00038c800038c8380319000028a258a4a292c500000000000000660761c6781b1c6403b18cf06c14412c4251096200000000000000330380e33c0c0e3201c0c67830
  | 20 => 0xa2a9668202080400000000000001981da719e1ec018000c03000305154b34000000000000000000000cc0ed38cf0f60000000000000028a848a08282450000000000000066076806381b006003b00c706c14542012534100800000000000003303b40300018e320fd8060006
  | 21 => 0xaae008d2bb00460000000000000199dde0000e0e7193fee0001c385154b3494d259a00000000000000cc0ed38cf0f638c83f6319e1d828aa59a082824500000000000000660769c6787b006003b00c706c14552cd0010022000000000000003303b4e33c3d800001c0003830
  | 22 => 0x2e00dc01b806e0000000000000019f800079f000079f000073e00010606160c1830b00000000000000c00f003c077c03c01f80380ef003ab86234eec311800000000000007e77780783839c7cffb80f070e01000102060008000000000000000038000001c00e007e00000380
  | 23 => 0xa242c4418906221ffffffffffff9818202781018078107007020200000000000000000000000000000000000000000000000000000003edefddefb7beef7fffffffffffffe78feffe7c7f7fe71ff7fcf8fd5dddbddb776deefffffffffffff33f3fbcf3fdfdcf3e7fdce7fbf7
  | 24 => 0x40004001000200000000000000000e0000007000001c000000e00000000000000000000000000000000000000000000000000000000101020104041008000000000000030003003000180300018060006
  | 25 => 0xc0018003000c0000000000000001e000001e000001e000003c00006040c04181060200000000000000f000c00f000600f000601e001a35c86dc0d7036e7fffffffffffe0798f8807bc7c007b1fc00f78f018003000600180000000000000003c000003c000003c0000078000
  | 26 => 0x8cce18cc3330c67ffffffffffff81e1e1e01e0f8e01e3f0e03c1e386460c46191862300000000000000f0e0e00f070700f1c0701e0e1c32306230000000000000000000007870700783838000000000000019180000646000000000000000003c3838000000003c701c000000
  | 27 => 0xaecedccdbb36e67ffffffffffff99f9e1e79f0f8e79f3f0e73e1e387474e669d9a73300000000000000fce0f38f87c738f9f8731f0f1c36f06ef0dbc3778000000000000079f7f007bf9f807be3f80f7f7e195c35d86761aec00000000000003c3bbc03ddfdc03c7fdc07bbf7
  | 28 => 0x7eeebccf7b3de67fffffffffffffff3f1ec7f0f0fc7f7c0fcfe1e3ff755e65bd96f32fffffffffffffff9f8963f8784e3fbe04e7f0f13ebaad32dacb6997fffffffffffffccfc4b1cc3c271cdf027398789
  | 29 => 0x1010000000000000000000000000000000700070000000000100110004008800000000000000000e000070300000070000e0c00080000002000000000000000000000700000000000003800000000000040000002000000000000000000000001c0000000000003800
  | 30 => 0xa2a9668000000000000000000001981da719e1ec00000000000000515000094d000000000000000000cc0ed000000038c83f6000000028a80004a68000000000000000006607680000001c641fb00000001401280250094000000000000000330000e320000e320000c64000
  | 31 => 0xc201a203080d1000000000000001e01c001ee06001e00e003dc1806000c00180060000000000000000f000000f000000f000001e000028aa59a4a692cd00000000000000660769c6787b1c641fb18cf0ec14552cd0414122800000000000003303b4e33c3d803001d8063836
  | 32 => 0x10100000000000000000000000000000007000700000000000040008002000000000000000000000038000003800000300000000000004000000000000000000000000000000001c000000000000195835586561aac00000000000003c3bb803ddcdc03c71dc07bbb7
  | 33 => 0x8082c103041600000000000000001c00700ef807003f00601de00040004081800200000000000000000e0000007003801f800000e0002000200000000000000000000000070000003800000000000000001000002060000000000000000000038000000000e007e00000000
  | 34 => 0xe009c013804e0000000000000001f800071f000071f000063e00007000c009c0060000000000000000fc00000f000038f800001e000032306234ccc311800000000000007870700783839c78fc380f070e1401280250094000000000000000330000e320000e320000c64000
  | 35 => 0xe009c013804e0000000000000001f800071f000071f000063e00007154f349cd279a00000000000000fc0ed38ff0f638f83f631fe1d838a86004e68300000000000000007e07680780001c7c1fb00f00001c543000010000000000000000003f03b403c000000001c0000000
  | 36 => 0xe209e213884f1000000000000001f81c071fe06071f00e063fc1807464e469d1a72300000000000000fce0e38f870738f9c0731f0e1c3a327234a01280000000000000007e7071c7c3839c6400018c80001d192802746940000000000000003f3838e320000e3e701cc64000
  | 37 => 0xeae188c008000000000000000001f9dde01e0e0e00000e000000007564f569d5a7ab00000000000000fceee38ff73738f9c7731feedc38aa79a4e693cd000000000000007e0769c7f87b1c7c1fb18ff0ec1c543002734180000000000000003f03b403c0000e3e0fd8078000
  | 38 => 0xeae9eed3bb4f7600000000000001f9dde71fefee71f3fee63fdfb87574f76004008800000000000000fceef38ff7f70000070000e0c03aba7bb0c8c311800000000000007e7779c7fbfb8078e0380f070e1d5c311a776188c00000000000003f3bbc03c1c1ce3e7fdc078387
  | 39 => 0x5001200240090000000000000006600001860000186000018c000068679067219c833fffffffffffff300f0fc3007c7c301f87c600f1d400480090024000000000000001980000618000061800006300000800204040010200000000000000c000003001c0030000003003800
  | 40 => 0x5130000244c000000000000000066061e00000001860c0f000000028109001204480000000000000033000e0c300000c300070c600001400480090024000000000000001980000618000061800006300000a04244448112220000000000000cc003830c1c0c30c001c3183830
  | 41 => 0x513b237a45e91bc00000000000066061fb860f1fd860c7fd8c1e3f68b991b922e48dcfffffffffffff3031f1c3078f8c3063f8c60f1e144c48cc913246600000000000019818786183c1c618303c6307870a26246600000000000000000000cc0c3c30c1e0e00000000000000
  | 42 => 0x74016802d00b4000000000000007e600018e600018e600019cc00079b9f3b9e6e79dcffffffffffffff0f1f1ff0f8f8ff0e3f8fe1f1e14cce9dcd3734ee0000000000001987878fd87c7c7d871fc7b0f8f0a37a477c8df23bc000000000000cc0fbfb0c1fcff0c1f1ff183fbf
  | 43 => 0x5939333a64e999c00000000000067861f9878f07d878c0fd8f1e1f2c0498053014c0200000000000033c000cc3c0006c3c0006c78001bd7d5aedb5b6d76ffffffffffffff99ff9639bf9ce39be3ce737f73ebaad32dacb6997fffffffffffffccfc4b1cc3c271cdf027398789
  | 44 => 0x5a2b200369a900000000000000067981db8600001f7907ed8c00002d04da05b416d0200000000000033cc00cfbc8006fbc8006f79001968ac800da6a40000000000000019e6076e1800007de41fb6300000800200060210000000000000000c0000030000003e000e03000000
  | 45 => 0x5b3bb77b6dedbbc000000000000679e1fbf79f1fdf79c7fdef3e3f2d9ddbbd22648cc00000000000033cf0fdfbcf8fec306078c60f0e16ce6dcedb3b6e700000000000019e787e7de7c1f7de703f7bcf87cb6636e66d99b730000000000000cf3c3c3ef3e0e3ef381e3de7c38
  | 46 => 0x5c09380a7029c0400000000000067e001987e000d87e000d8fc0032e009c013804e0000000000000033f0000c3f0000c3f0000c7e000144c48cc913246600000000000019818786183c1c618303c6307870830207040c10380000000000000c00f803001fc03001f003003f80
  | 47 => 0x5cad3aae72b9d5600000000000067e1ddd87eee6f87e38ef8fdddbae469c47391ce2300000000000033f0e0ec3f0707c3f1c07c7e0e1d7004e009c0270000000000000019f800061f800061f800063f0000b8527454e153a28000000000000cfc03b30fdc0db0fc01db1fb836
  | 48 => 0xfdfd7bbef6fbddfffffffffffffffe7ffd8fefe7f8fef8ff9fdfdfaede9ddf3b7ceef00000000000033f3efec3f7f3fc3f7c7fc7efefd74e4ece9d3a76700000000000019f987e61fbc1f61fb03f63f787cba627664e993b30000000000000cfcc3c30fde0e30fd81e31fbc38
  | 49 => 0x418183c3070c1e00000000000006007c01f00ff81f00ff01e01fe020c0c1e103040e00000000000003003e00f807fc0c007c00c00fe0106040e0c1c20700000000000001801f006003f807c03fc06007f00810201060610080000000000000c0038030001c03e007e03000380
  | 50 => 0x5081a2c3430d1600000000000006601c01f60ef81f603f01ec1de028409041a1848200000000000003300e00c300700fb01f80c600e014006800d00340000000000000019800007d800007d800007b00000a00240068012000000000000000cc000030c00003ec00003180000
  | 51 => 0x5e01bc03780de0000000000000067f8001f7f0001f7f0001efe0002f009c01bc04e0000000000000033fc000c3f0000fbf8000c7e000146c68fcd1f347e0000000000001981f787d83ffc7d83ffc7b07ff0a36247668f923b0000000000000cc0fbc30c1fce3ec1ffe3183fb8
  | 52 => 0x5fbfbffe76f9dde00000000000067ffdfff7fffff87ef8ff8fdfdfafdf9ddfbffceef00000000000033ffeffc3f7f3ffbfffffc7efefd7ef6fefdfbf7f780000000000019fff7f7dfff9ffdffe3ffbfff7ebd5e711ef77388c000000000000cff3bbf0fc1c1fefe7fdf1f8387
  | 53 => 0x6000000200000000000000000007800000000000180000000000003000000000000000000000000003c000000000000000000000000018007000e0038000000000000001e000007e000007e000007c00000bf7f7ffefffbffc000000000000cfffbffeffffffeffffffdfffff
  | 54 => 0x60000003810000000000000000078000000000001f8007000000003000000100000000000000000003c000000000000c0000000000001800000000000000000000000001e00000000000000000000000000c00000070200000000000000000f0000000000003f000e00000000
  | 55 => 0x6001c24200081000000000000007800001f80e1818000001801c003000e12100040800000000000003c00000fc070c0c000000c00e001800709000000000000000000001e000007e0386000000000000000c00384800000000000000000000f000003f01c3000000000000000
  | 56 => 0x61c0000387000000000000000007807e000000001f80ff000000003080e181c2070c00000000000003c03000fc07800fc06000f80f0018207020e0c38100000000000001e007007e003807e00fc07c00700c0038487021c240000000000000f000003f01c303f000e03e03840
  | 57 => 0x61c1c3c000000000000000000007807e01f80ff80000000000000030e081c103040e00000000000003c03f00c007f00c007c00c00fe018700020e1c00100000000000001e01f8000003807e03fc00000700c38001040c00080000000000000f00fc000001c03001f000000380
  | 58 => 0x6001c243810e1200000000000007800001f80e181f800701f01c2030e0e1e1c3870f00000000000003c03f00fc07fc0fc07f80f80ff0187070f081820700000000000001e01f807e03fe06003e006007f00c38387800400280000000000000f00fc03f01ff000007000003b80
  | 59 => 0x6c8c188fb330c4600000000000079e1c1c01e0e0ff9e3f0e03c1c3b6460001d9980000000000000003cf0e0e0000000fcf1f87000000187070f0e1c38780000000000001e01f807e03fe07e03fc07c07f80c38000070e00000000000000000f00fc000000003f01fe00000000
  | 60 => 0x70012003c1090000000000000007e000018600001fe007018c00003646ed67d99f6b30000000000003cf0e0efcf77c7fcf1f87f9eef1db2376b30c8c3118000000000001e787077e7bbe38078e0380f070ed91bb5980000000000000000000f3c383bf3ddf1c0000000000000
  | 61 => 0x7131233244c91980000000000007e061e1860f071860c0f18c1e1c38980001e2e00000000000000003f030f00000000ff063f80000001c4c000091300000000000000001f818780000000618303c0000000e00240078212000000000000000fc000030c00003fc00e03180000
  | 62 => 0x7131e373c5cf1b80000000000007e061e1fe0f1f1fe0c7f1fc1e3c3898f1b922648cc0000000000003f030f0ff078f8c306078c60f0e1c4c78dc00000000000000000001f818787f83c7c00000000000000e26246648992330000000000000fc0c3c30c1e0e30c181e3183c38
  | 63 => 0x7e0bfc4bf92fe240000000000007ff801bfff018dfff070dffe0237f21fe21fc87f10fffffffffffffffc101fff80c0fff8380fff0101f807f00fe03f800000000000001ffe0007ffc0007ffc0007ff8000e38241048c12080000000000000fc0fc030c01c030c1f003180380
  | 64 => 0x7e01fc03f80fe000000000000007ff8001fff0001fff0001ffe0007feafecbff2ff65fffffffffffffffff12fff8f09ffffc09fff1e27fdcffdcff73fee7fffffffffffffff8f8ffffc7c7fff1fc7fff8f1fd9ff99ff67fccffffffffffffffff3c3fffe1f1fffe7e1fffc3c7
  | 65 => 0x7e2a180a70a0c040000000000007ff81da01e000d87e00ec03c0033f00fe01fc87f000000000000003ffc000fff8000fff8380fff0001f887f88fe23fc40000000000001ffe0707fff8187ffc0387fff060fc13f817f05fc08000000000000fff0033ffe001bffe001bffc006
  | 66 => 0x7e09fc0bf82fe040000000000007ff8019fff000dfff000dffe0033f00fe01fc07f000000000000003ffc000fff8000fff8000fff0001f8aff9afe6bfcd0000000000001ffe076ffff87b7ffc1fb7fff0ecfc543017f341808000000000000fff03b403c001bffe0fd8078006
  | 67 => 0x7e81fc83fb0fe400000000000007ff9c01fff0e01fff3f01ffe1c03f10ff11fc47f880000000000003ffc0e0ffff030fff8070fffe0c1f807f00fe03f800000000000001ffe0007ffc0007ffc0007ff8000fd1bf91ff47fc8c000000000000fff383bffe1c1fffe701fffc387
  | 68 => 0x7fbdffbffefffde0000000000007fffdfdffffe7fffff8ffffffdfbf98ff99fe67fcc0000000000003fff0f0ffff838fffe078ffff0e1fabff23feeff918000000000001ffe777fffc383fffcffbfff870efd03fd87f61fec0000000000000fff3803fffdf03ffe7e03fffbc0
  | 69 => 0x7ffe000032b00000000000000007fffffe000000001e38ee0000003fff000019180000000000000003ffffff000000000f1c070000001fff800000200000000000000001ffffff800000000000380000000fffc00000000000000000000000ffffffc00000000000000000000
  | 70 => 0x7ffe000276f00000000000000007fffffe000000187ef8fe0000003fff00016b680000000000000003ffffff0000000c737c790000001fff800091300000000000000001ffffff8000000618303c0000000fffc00040000000000000000000ffffffc00000030000000000000
  | 71 => 0x7ffe100820208040000000000007fffffe018000c018000c0300037fff1edffff8f6ffffffffffffffffffff03f8f3ffffffff07f1efdfff8000fffc0000000000000001ffffff80000007ffffff8000000fffc00070200000000000000000ffffffc0000003f000e00000000
  | 72 => 0x7ffe188c00000000000000000007fffffe01e0e0e00000000000003fff0001fff80000000000000003ffffff0000000fffffff0000001fff8000fffc0000000000000001ffffff80000007ffffff8000000fffc2014c9c1008000000000000ffffffc030001b0f181f8060006
  | 73 => 0x7ffe188ffff00000000000000007fffffe01e0e0fffffffe0000003fff0c473b786230000000000003ffffff00f0707c3f7c7f01e0e1dfff862391300000000000000001ffffff8078383e18303c0000000fffc3118646188c000000000000ffffffc03c1c1c03c701c078387
  | 74 => 0x7fff2333fff91980000000000007ffffff860f071fffffff8c1e1c3fff919922648cc0000000000003ffffffc307838c306078c60f0e1fffc8cc00000000000000000001ffffffe183c1c00000000000000fffc311fffe188c000000000000ffffffc03c1c1fffffffc078387
  | 75 => 0x7fffc243fffe1200000000000007fffffff80e181ffffffff01c203fffe12000000000000000000003fffffffc070c000000000000001fffceef9dbe7778000000000001ffffffe1fbf9fe1fbe3fe3f7f7efffe7007fff3800000000000000fffffff0fc0003fffffff1f8000
  | 76 => 0xfffffffec44f3b9ffffffffffffffffffffffffff8e0c011fc3e3c7ffffffe3f78f6fffffffffffffffffffffffffff03ffc7f07f1efffffffff0003fffffffffffffffffffffffffffff80000007fffffefffffff80000000000000000000fffffffffffffc0000000000000
  | 77 => 0x7ffffffc20a09140000000000007ffffffffffffe01800ec031c1b3ffffffe00400880000000000003fffffffffffff0000070000e0c1fffffff08082010000000000001fffffffffffff806000300c000dfffffffdf9fff7fffffffffffffffffffffffffff1ff81fffffc7f
  | 78 => 0x7ffffffc32300000000000000007ffffffffffffe01e380e0000003ffffffe18006000000000000003fffffffffffff00f000001e0001fffffff00000000000000000001fffffffffffff80000000000000fffffff80000000000000000000fffffffffffffc0000000000000
  | 79 => 0x7ffffffc32b0d560000000000007ffffffffffffe01e38ee03dddbbffffffe00400000000000000003fffffffffffff00000700000001fffffff00000000000000000001fffffffffffff80000000000000fffffff8646188c000000000000fffffffffffffc03c701c078387
  | 80 => 0x7ffffffe44c91980000000000007fffffffffffff860c0f18c1e1c3fffffff22600000000000000003fffffffffffffc3060780000001fffffff90024000000000000001fffffffffffffe1800006300000fffffffc0010200000000000000ffffffffffffff0000003003800
  | 81 => 0x7fffffff810e1200000000000007ffffffffffffff800701f01c203fffffff3b7ceef0000000000003fffffffffffffc3f7c7fc7efefdfffffff9c027000000000000001fffffffffffffe1f800063f0001fffffffdadb6bb7ffffffffffffffffffffffffff1cdf1e739bfb9
  | 82 => 0xffffffffffe0000000000000000ffffffffffffffffffffc000000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xa000004000000228200081000004640001000000000000000000003001001001000030900001c400006840000310000000000000000001ffe001ffe0000006ffdfbf80000007ffbffe000000000000000000000ffffff000000000000037fff7ffffffff
  | 1 => 0x1580f80b80f8004c7c00036be000993e0006ef800000000000000007805803805800136d00051d600027b6000a35800000000000000006a012032012001aa9800254480035948004a1200000000000000001c00400c0040004d2400107100009e900020c4
  | 2 => 0x1f80f80f80f8006efe000b7be000df7e0016ef80000000000000000ec07c07c07c00367e0005b5f0006dbf000b77c000000000000000066036036036001a3b0002d0d800349d8005a3600000000000000003f01f01f01f000ddfc0016f7c001befc002ddf
  | 3 => 0x10200000000008102024000100400040000000000000000000000008100000000004081012000080200020000000000000000000000004080000000002040809000040100010000000000000000000000001e30eb0f30eb0d592d80d628ec0d7216c1ac53b
  | 4 => 0x3020800800801851202484090048424001081000000000000000001030410410410820b0904205c404216840840b100000000000000004280000100002048a090020401001190000400000000000000000020c0040040041020c2480007108001a100000c4
  | 5 => 0x70618218218219516125940b885942d083281620000000000000003020c10c10c108a0a080ca05440ca14841940b1000000000000000141840840840824418494400e214403420880188000000000000000a0c2040000001220c24a2007108000800000000
  | 6 => 0x70618200000019516125940b8840004000000000000000000000003820c10c10c10ca8a082ca05442ca14841940b10000000000000001c1860860860865458496502e21650b420ca0588000000000000000e0030030030032a2000b281000b284000650200
  | 7 => 0xe187187187186a816c06b007606b00b60d601d800000000000000005000002000000114100040800002320000800000000000000000000084000084000000028850100000000310a040000000000000000e0c30430430432a2c24b281710b285a106502c4
  | 8 => 0x92a0002140002a1a3824008100e2146c00010000000000000000003830c10c10c10ca8b092ca05c42ca16841940b100000000000000004080000000002040809000040100010000000000000000000000001c34e30e34e30d502d94d680ec0d6016d9ad03b
  | 9 => 0xd2e3123163122b1a792f31c3c8f314fc8e63872000000000000000697189000000158d3c9798e1e4200020000000000000000000000034b8000c58000ac69e490020403cc53f200040000000000000000012544204284205434705c438281c428d81887020
  | 10 => 0x92a2102142102a1a382e21c140e2146c0c43810000000000000000490108108108150c080710a020710804062140800000000000000024a8840850840a868e0b88705038851b0310e040000000000000001050420428420441430144380814428581887020
  | 11 => 0x92a2102142102a1a382e21c140e2146c0c43810000000000000000495108000000150d1c1710e0a0200020000000000000000000000024a8000850000a868e0900204038851b000040000000000000000012504204284205434301c438081c428581887020
  | 12 => 0xf2e3923963923b5b792fb5cbc8fb56fc8f6b9720000000000000007871c11c31c11ca9b497ca65c47ca37a4794cb10000000000000003c38e08000000e54da4be532e210001000000000000000000000001e1c00070c00072a6d248010201f28de90002000
  | 13 => 0x1352ca4ca8ca4dc75a274c61d134c6b41318c38480000000000000092d6526566526a33d538634e898637b298c69c2400000000000000495b29b2ab29b51978dc3187e6c31af46c630f9a0000000000000024a1949951949a8cb04a18c382618d6026318709
  | 14 => 0xffffffffffffffe081049041049008004800820240080024010409000000000000000dbd75a75e75a7f3fdd3f73eea9f73fb69ee7dca4000000000000005d5b69b6ab69b75d78dd7587e6d75af46ceb0f9a000000000000002aada4da55a4d9a69c6eaa42f36aa53a365485cd
  | 15 => 0xffffffffffffffe9ab2592552592a9a3cae29e164e2946e4c53c197ffffffffffffff45492c92a92c91450e4514f032514a172629e0cbffffffffffffff961c52c50c52c26419694608eb146034b08c11adffffffffffffffc90a29628629603008b0230455823012584608d6
  | 16 => 0xffffffffffffffed0e10a30610a2912692510a388f104f482214627ffffffffffffff6569ad9ab9ad91c52ec59cf17659ca5f6739e3dbffffffffffffffb2a4d64d54d648e28722ce78192ce50b939cf065ffffffffffffffd94a6b66a66b64710ab1672c5d96721359ce58f6
  | 17 => 0xffffffffffffffeda03503503502b98100f394040f390080e728107ffffffffffffff6d01a812812815cc08079ca02071480406294083ffffffffffffffb6bcd6cd5cd6cae69f6bce78fb3ce53fb39cf1edffffffffffffffda1c61460c6145224d25e21c711e209e91c438c4
  | 18 => 0xffffffffffffffeda535b35335b2b98558f3962ecf3909ace72c7b7ffffffffffffff6d09ac9a89ac95cc0a479cb03279c805273960cbffffffffffffffb6a8d40d50d40ae68e0bce70503ce51b039ce041ffffffffffffffdb4c6a46a46a45730e25e728791e721b11ce50e4
  | 19 => 0xffffffffffffffedaf0003570002b9a7da4008100f394fec0010007ffffffffffffff6d71ad1ab1ad15cd3c979cf1e479ca7e4739e393ffffffffffffffb6b4d6cd5cd6cae69763ce78bb3ce52fb39cf1edffffffffffffffdb526b26aa6b25734391e73c0c9e7285c9ce7832
  | 20 => 0xffffffffffffffedaf35b14314b2b9a7daf39e3ec5180d2c23046b7ffffffffffffff6d79ad80000015cd3ed79cf1f620002000000003ffffffffffffffb6bcd6cd5cd6cae69f6bce78fb3ce53fb39cf1edffffffffffffffdb5e2966ae2965734fb4a314759e729fd84628d6
  | 21 => 0xffffffffffffffedbf80fb5f80fab9effe400b7bef39dffe0016effffffffffffffff6d79ad9ab9ad95cd3ed79cf1f679ca7f6739e3dbffffffffffffffb6bcd6cd5cd6cae69f6bce78fb3ce53fb39cf1edffffffffffffffdb5e6b64aa4b25734fb5e73c7d9c528dc98a7832
  | 22 => 0xffffffffffffffefa03d03d03d03bd9100fbd4840fbd2080f7a9107ffffffffffffff7871c51c31c51ca9b497ca75c47ca37a4794eb13ffffffffffffffbebc608f5c608ef6df696522e23ef5bfb0ca4589ffffffffffffffde1c30470c30472a6d24b291711f28de906522c4
  | 23 => 0xfffffffffffffff1d3c6dc69c6dccb4a6f44a353744a943709468dfffffffffffffff868e36e34e36e2524368251a1b825481b84a346fffffffffffffffb6bcd6cd5cd6cae69f6bce78fb3ce53fb39cf1edffffffffffffffdf5e7b67ae7b677b6fb5f7bd7d9f7adfd9ef7af6
  | 24 => 0xfffffffffffffff6d5defdebdefd5e5c7d1de3ebf1deb93f3bc7effffffffffffffffb0a2c72c52c728a2e088ca1f448ca5c849943f13ffffffffffffffd8116296096294505044650aa24650a424ca1589ffffffffffffffe9abadfad7adf8b498fa2b46d7e2b5327e568ddf
  | 25 => 0xfffffffffffffff6d1dedde9dedd5e586d1de3c371deb0373bc78dfffffffffffffffb62af5af1af5aaf0a2c8ef15568ef14969de2b5bffffffffffffffdb29781791781578ca0c77a24047799904ef4401ffffffffffffffed80bc0bc0bc0abc20023bc10023bc4002778200
  | 26 => 0xfffffffffffffff6d7defdebdefd5e5e7f1de3fbf1debd3f3bc7effffffffffffffffb6aef7ef5ef7eaf2e3e8ef1f5f8ef5c9f9de3f7fffffffffffffffdb577be00000157971f4778faf80000000000001ffffffffffffffedab000bd7000abcb8f800000023bd727c000000
  | 27 => 0xfffffffffffffff7d7defdebdefddf5e7f5de3fbf5debd3f3bc7effffffffffffffffbebef7ef5ef7eefaf3faef1fdfaef5e9f9de3f7fffffffffffffffdb777bf7bf7bf579f3f477afafc77bedfcef5fbfffffffffffffffedbfbdfbdfbdfabcfdfe3bd7f7e3bdfefe77afdf
  | 28 => 0xfffffffffffffff81840c60c40c6006881000b401a00d2410016807ffffffffffffffb6aef7ef5ef7eaf2e3e8ef1f5f8ef5c9f9de3f7fffffffffffffffdb437937a37935796094778704c77ac04cef0e13ffffffffffffffe5a39db9d39dba9cb0da19c786e19d606e338f1b
  | 29 => 0xfffffffffffffffd1e40c70e40c6916e93400b501f10df490016807ffffffffffffffc7cf3ef3ef3ef3574f6d35fa3bd35e97be6bf4efffffffffffffffe3e71b79f71b79aba7b412ad0de9af4bdc255a37fffffffffffffff030c18c18c18c00d103401e803401a483803d00
  | 30 => 0xfffffffffffffffdfff7f8000006fbeffff7bf7fe40004000000007ffffffffffffffeffe36fbfe36f7df7ffa255a9bfbdefff84ab46ffffffffffffffff7fe001dfe001befbff90020407def7ff8004001fffffffffffffffbe3efbef3efbdf792dbef6e8efef7216fdedd3b
  | 31 => 0xfffffffffffffffee97f97f57f977eb1c9bffe865bff62e5fffd197fffffffffffffff703f83f83f83bf4880dffa420dff9040fff4883fffffffffffffff7ffdffdffdffbefbfffdefdfffdef7fffbdfbfffffffffffffffffbffeffeffeffdf7dfffef7efffef7bfffdefdff
  | 32 => 0xffffffffffffffff0e58078658079536935948901f946f493291007fffffffffffffff803c03c03c03ca8800fca2400fca1000f944803fffffffffffffffc01601e01601e5440056502007e508004ca0401fffffffffffffffdfbfffffffffefdfbfb7fffdff7fff7ffffffff
  | 33 => 0xffffffffffffffff1e78e78e78e7957e93f94ff89f94ff49f29fe27fffffffffffffff8f2c73c72c73cabf49aca5fc4fca7fa4994bf13fffffffffffffffc79639831031e55fa4d652fe278035904005a01fffffffffffffffe3c000f1c000f2afd248010203f29fe90002000
  | 34 => 0xffffffffffffffffe07f07f07f07ff9101fff4841fff2081ffe9107ffffffffffffffff02f03f82f03ffc880aef0400fff90409de0803ffffffffffffffff7f7bffbf7bff7dfbfd77afefff7bfdfcef5fbfffffffffffffffff48fb4fa4fb4f7b2a23f7ad593f7a5313ef5ae4
  | 35 => 0xfffffffffffffffff1ffdff9ffdfffd96dfff7c77fffb0b7ffef9dfffffffffffffffff7bfdbfbbfdbffdbedffff5f6fffb7f6fffebdbffffffffffffffffbd781fdd781ffedf6d77a2407ffdbfb4ef4401ffffffffffffffffdebc0cea8c0fff6fb6bbd1203cd68dca12a000
  | 36 => 0xfffffffffffffffff9ffdffdffdffff9edffffc77ffff2f7ffff9dfffffffffffffffffafffffdffffffeebefffbf7ffffdcdffff7fffffffffffffffffffd7ffed40d41fff75f7ffdfbfbce402039ca041ffffffffffffffffeb6a0ff76a0fffbaf9e728083fff737dce5020
  | 37 => 0xffffffffffffffffffdefe7dc6dfffffff5debfbfe6bd6f709568dfffffffffffffffffefffffffffffffefefffff7fffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbdbfffbdbffffffebbd7a6fffffffe77af1b
  | 38 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ef3efffffffffffffff35eb7be6bf4effffffffffffffffffffff7af7bffffffffffffffd77af4fcef1fbfffffffffffffffffffbdffffbdfffffffebbd7f7fffffffe77afdf
  | 39 => 0xfffffffffffffff8e167967167966a8149a6b6065a6b00a5cd6c197ffffffffffffffc733393393393354389d35a1e4d3586c4e6b4393ffffffffffffffe3819c19c19c19aa04069ad01069ac020735a041fffffffffffffff010c10c08c10c004103401c0034008483803800
  | 40 => 0xfffffffffffffff8f980067d80066ae9ec0008001a6bd2f60010007ffffffffffffffc7cf3ef3ef3ef3574f6d35fa3bd35e97be6bf4efffffffffffffffe3c79f79e79f79ab25b69add1de9ae42df35ba77fffffffffffffff1d2cf2ceacf2cd543934d7c0cb4d685cb9af832
  | 41 => 0xfffffffffffffff8ffe7fe7fe7fe6aefffa6bf7ffa6bdfffcd7efffffffffffffffffc7df3ef3ef3ef3575f7d35fabbd35eb7be6bf4efffffffffffffffe3e79f79f79f79aba7b69afd1de9af4bdf35fa77fffffffffffffff1f3cfb000000cd5d3db4d7e8ec0000000000000
  | 42 => 0xfffffffffffffffae06f06f06f076e9101aef4841aef2081dde9107ffffffffffffffcfdf3ef3ef3ef75f5f7f35fabbf35eb7be6bf4efffffffffffffffe7ef9f79f79f7bafafbf9afd5df9af5bdf35fa77fffffffffffffff1fbcffcffcffcd5dbfb4d7edff4d7b7ff9afdff
  | 43 => 0xfffffffffffffffcfdf7ff7ff7fe7aedfdb7bf6ffb7bdbffef7efffffffffffffffffe72bbdbb9bbdb3d42acdbdb176dbd84d6f7b63dbffffffffffffffebe7bf7bf7bf7dbbe7b6bbff1debbfcbdf77fe77fffffffffffffff5e1de9df1de9eddb24b5deb8a75df6127bbd729
  | 44 => 0xfffffffffffffffdffe7df7fe7defbefffe6bf577f7bdfffcd7e9dfffffffffffffffefafbffbdfbff7de6befbdbb7ffbdccdff7b77fffffffffffffffff7bd9c1ddd9c1bee9f6f9af0507ded3fb735e041fffffffffffffffa1cc00e0cc00d224d27c018203e209e93803000
  | 45 => 0xfffffffffffffffdfff7ff7ff7fefbeffff7bf7fff7bdfffef7efffffffffffffffffefffbff3ef3ef7df7fffbdfbfff35eb7be6bf4effffffffffffffff7f7dffdffdffbefb7f7defdbffdef6fffbdfbfffffffffffffffffbf3efbefbefbdf7d3dbef7e8efef7a5efdefd3b
  | 46 => 0xfffffffffffffffee57fb7f37fb77e9559bff6aedbff29adffed7b7fffffffffffffff703f83f83f83bf4880dffa420dff9040fff4883fffffffffffffffbf7fffffffffdfbf7f6ffffbfefffeffffffffffffffffffffffffc38f1cf1cf1ce28f923729fd13729f693e53fc4
  | 47 => 0xfffffffffffffffefdffffffffff7efdfdbfffeffbfffbffffffffffffffffffffffff7afffffdffffbf6ebedffbf7fdffdcdffff7ffffffffffffffffffbc7ff7fe7ff7dfb65b6ffdf1deffec2dfffbe77fffffffffffffffddaff6feeff6efd6bb37ffd5db7fed7dbfffaf6
  | 48 => 0xfffffffffffffffefdffffffffff7efdfdbfffeffbfffbffffffffffffffffffffffff7effffffffffbf7efedffff7fdfffdffffffffffffffffffffffffbf7fffffffffdfbf7f6ffffbfefffeffffffffffffffffffffffffdf3ffbffbffbefdf3db7fff8ef7ffe5efffff3b
  | 49 => 0xffffffffffffffff1e78e78e78e7957e93f94ff89f94ff49f29fe27fffffffffffffff8f3c73c73c73cabf49fca7fc4fca7fa4f94ff13fffffffffffffffc79e39e39e39e55fa4fe53fe27e53fd27ca7f89fffffffffffffffe3cf1cf1cf1cf2afd27f29ff13f29fe93e53fc4
  | 50 => 0xfffffffffffffffffe7fe7fe7fe7ffff93fffffc9fffffc9fffff27fffffffffffffffff3ff3ff3ff3ffffc9fffffe4fffffe4fffff93ffffffffffffffff81fc1fc1fc1ffe4407ffd2107ffc8207ffa441ffffffffffffffffc0fe0fe0fe0fff2203ffe9083ffe4103ffd220
  | 51 => 0xffffffffffffffffe07f07f07f07ff9101fff4841fff2081ffe9107ffffffffffffffff03f83f83f83ffc880fffa420fff9040fff4883ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 52 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffff7f7ffffbfffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 53 => 0xffffffffffffffff0e00060400079536924008101e0046400010007fffffffffffffff870000000003ca9b49200408020002000000003fffffffffffffffc01e01e01e01e544007e512007e508007ca2401ffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 54 => 0xffffffffffffffff0e58a78658a7953693594ab89f946f493295627fffffffffffffff872c53c32c53ca9b49aca55c4fca37a4994ab13fffffffffffffffc39628000001e54da4d652ae210001000000001fffffffffffffffe1c000f0c000f2a6d248010203f28de90002000
  | 55 => 0xffffffffffffffff0e78a78678a7953693f94eb89f946f49f29d627fffffffffffffff873c53023043ca9b49fca75c4f002320e00e003fffffffffffffffc39e29609629e54da4fe53ae25650b424ca1589fffffffffffffffe1cf14000000f2a6d27f29d7108000800000000
  | 56 => 0xffffffffffffffff1e00078e0007957e924008101f94ff480010007fffffffffffffff8c3c63c63c63cabc40fca7e00fca7920f94fc03fffffffffffffffc79e39e39e39e55fa4fe53fe27e53fd27ca7f89fffffffffffffffe1cf14f0cf14f2a6d27f29d713f28de93e53ac4
  | 57 => 0xffffffffffffffff1e78e0000007957e93f94ff8840004000000007fffffffffffffff8f3c73c73c73cabf49fca7fc4fca7fa4f94ff13fffffffffffffffc79639e39639e55fa4d652fe27e53fd24ca5f89fffffffffffffffe3cb1cf1cb1cf2afd26b297f13f29fe92652fc4
  | 58 => 0xffffffffffffffffdffeffeffeffdf7efffdeffbffdeff7ffbdfefffffffffffffffff8f3c73c73c73cabf49fca7fc4fca7fa4f94ff13fffffffffffffffc79e39e39e39e55fa4fe53fe27e53fd27ca7f89fffffffffffffffe3cf1cf1cf1cf2afd27f29ff13f29fe93e53fc4
  | 59 => 0xffffffffffffffffdfdeffefdeffdf7eff5debfbffdeff7f3bd7efffffffffffffffffefc003f7c003efbf7f2004080fef7fbf0008003ffffffffffffffff7ffbffbffbff7dfbfff7bfefff7bfdffef7fbfffffffffffffffffbf8dbfdf8dbfbefdfe8956a6ffbdfefe12ad1b
  | 60 => 0xffffffffffffffffee6707f66707ffb793e6bc141fff6fc9cd78107fffffffffffffffefff7ff7ff7fefbf7ffef7fdffef7fbffdeff7fffffffffffffffff7ffbf7af7bff7dfbfff7bfefd77af4fcef1fbfffffffffffffffffbffdf000000fbefdfffbdff7c8000800000000
  | 61 => 0xffffffffffffffffffe7de7de7dfffffffe6bf577e6bd6f7cd7e9dffffffffffffffffffc003ffc003ffffff2004080fffffff0008003fffffffffffffffffe0019f6001ffffff900204079af5bd8004001ffffffffffffffffdcff4fecff4fff6f27fffd793ffedf93fffae4
  | 62 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ef3efffffffffffffff35eb7be6bf4efffffffffffffffffffffe000001fffffffffffff90001000000001fffffffffffffffffffffcfbcfbffffffffffffffcd7adef9afd3b
  | 63 => 0xffffffffffffffffe67f27f27f27ff9713fff4bc9fff2d89ffe9727ffffffffffffffff13f83f83f83ffc981fffa4a0fff9240fff4883ffffffffffffffff81fc1fc1fc1ffe4407ffd2107ffc8207ffa441fffffffffffffffffcffcffcffcfffff27fffff93fffff93ffffe4
  | 64 => 0xffffffffffffffffe17f97f17f97ff9149fff6865fff20a5ffed197ffffffffffffffff87fa7fc7fa7ffec92fffae29fffd849fff5ca7ffffffffffffffffa9fc1fd1fc1ffece0ffff2507ffd9b07ffe441ffffffffffffffffccfe4fe4fe4fff2e27ffe9793ffe5b13ffd2e4
  | 65 => 0xffffffffffffffffef5eb7f75eb7ffb7db5deabadfff6fed3bd56b7ffffffffffffffff73fd3fb3fd3ffdbc9ffff5e4fffb7e4fffeb93ffffffffffffffffa5fe5fd5fe5ffec727fffa197ffd8b97fff465ffffffffffffffffcaff6fe6ff6fff2ab3ffed5dbffe535bffdaf6
  | 66 => 0xfffffffffffffffff5fffffbffffffdd7dfff7efffffb9bfffeffffffffffffffffffff8ffeffcffefffecb6fffbe3bfffd85bfff7cefffffffffffffffffbdfedfddfedffedf6ffffafb7ffdbfb7fff5edffffffffffffffffdebd6feebd6fff6fb6bbd575bffedfda77aad6
  | 67 => 0xfffffffffffffffffe7fe7fe7fe7ffff93fffffc9fffffc9fffff27ffffffffffffffffcffeffeffeffffcf6ffffe3bffff97bffffcefffffffffffffffffe1ff1ff1ff1fffe607ffff107fffcb07fffe41ffffffffffffffffebfffff7ffffffbafbffefdfffff737fffdfff
  | 68 => 0xfffffffffffffffffdfffffffffffffdfdffffeffffffbfffffffffffffffffffffffffcffeffeffeffffcf6ffffe3bffff97bffffceffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcffcffcffcfffff27fffff93fffff93ffffe4
  | 69 => 0xffffffffffffffffff8007ff8007fffffe4008101ffffffe0010007fffffffffffffffffc002f5c003ffffff2004080aef5e9f0000003fffffffffffffffffe000954001ffffff900204038a51b90004001ffffffffffffffffff000000000ffffffc80102008000800000000
  | 70 => 0xffffffffffffffffff8007ff8007fffffe4008101ffffffe0010007fffffffffffffffffc0037ec003ffffff2004080f77fb7b0008003fffffffffffffffffe0019f6001ffffff900204079af5bd8004001ffffffffffffffffff000c08000ffffffc8010203c008c80002000
  | 71 => 0xffffffffffffffffff94b14314b7fffffe518a3ac5180d2c23046b7fffffffffffffffffc3afffc3afffffff235cabbfffffff06b94effffffffffffffffffe001ffe001ffffff90020407ffffff8004001ffffffffffffffffff000f0c000ffffffc8010203f28de90002000
  | 72 => 0xffffffffffffffffffdef8000007ffffff5debfbe40004000000007fffffffffffffffffec53ffec53ffffffaca55c4fffffff994ab13ffffffffffffffffff1b7fff1b7ffffffd12ad4dfffffffc255a37ffffffffffffffffff296eff296ffffffca31475bef7bffc4628d6
  | 73 => 0xffffffffffffffffffdeffff8007ffffff5debfbfffffffe0010007fffffffffffffffffef7fffef7fffffffaef5fdffffffff9debf7fffffffffffffffffff7bf9f71b7ffffffd77afeff9af5bdc255a37ffffffffffffffffffbdfbd7bdfffffffebbd7f7ebbd7a7e778fdf
  | 74 => 0xffffffffffffffffffe7dfffe7dfffffffe6bf577fffffffcd7e9dfffffffffffffffffff3ef3ef3effffffff35fabbf35eb7be6bf4efffffffffffffffffff9f6000001fffffff9afd5d90001000000001ffffffffffffffffffbdffffbdfffffffebbd7f7fffffffe77afdf
  | 75 => 0xfffffffffffffffffff8a7fff8a7fffffff94eb89ffffffff29d627ffffffffffffffffffc50000003fffffffca75c420002000000003fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0ffffe0ffffffffff9283ffffffffff220
  | 76 => 0xfffffffffffffffffffff8002107ffffffffffffe4000400c428107ffffffffffffffffffffc3cc3affffffffffffff235ca5b06b14efffffffffffffffffffffe001ffffffffffffffff90001007ffbffffffffffffffffffffffff000000fffffffffffffc8000800000000
  | 77 => 0xfffffffffffffffffffffb5735b7ffffffffffffef394fece73c7b7ffffffffffffffffffffd2a92cbfffffffffffff714a372629e0cbffffffffffffffffffffe50c52dfffffffffffff946034b08c11adfffffffffffffffffffff0e34e3fffffffffffffc8d6096d9ad03b
  | 78 => 0xfffffffffffffffffffffdeb8007fffffffffffff5debd3e0000007ffffffffffffffffffffef02f03fffffffffffffaef12009de0803fffffffffffffffffffff609629fffffffffffffd650b424ca1589fffffffffffffffffffff8d38dbfffffffffffffe895286e128d1b
  | 79 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3ee36fffffffffffffff35eb7b84ab46ffffffffffffffffffffff831031ffffffffffffff8035904005a01fffffffffffffffffffffbd7bdffffffffffffffebbd7a7e778fdf
  | 80 => 0xfffffffffffffffffffffe7de7dffffffffffffffe6bd6f7cd7e9dffffffffffffffffffffff3ec003ffffffffffffff35eb7b0008003fffffffffffffffffffff9c19c1ffffffffffffff9ac120735a041fffffffffffffffffffffc08c10ffffffffffffffc008c83803800
  | 81 => 0xffffffffffffffffffffff8678a7ffffffffffffff946f49f29d627ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc1fc1ffffffffffffffffc9207ffa441fffffffffffffffffffffdfbdfbffffffffffffffddfedefbbff3b
  | 82 => 0x1ffffffffffffffffffffffff000ffffffffffffffffffffc002000
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xe450a38df8672b1b694a923
  | 3, 0 => 0x72ae8bc5546d294d4474933a9428e49e36d4a92484b914a924722e8bc5647c36cd4474933814a924863914a8e483ba94a924983617292472274ce564823914a9b472284c8564
  | 4, 0 => 0x8cb814a92352c99c0a53511d660d85298c8eb1d752e8bc5158ebf58c5e212c61c0a53511d679287029524b1d7bb80d447598361726a23ac75d4a133151632e0509a8acb1d6fa94d44758db814a6a23acc1b0a549185628db529a88eafd52a18d455592475c0a5492d0db6a53511d632e0529a88cb2684ba94a925983d14a6a2b2cf212e552a49679087529524b26752e8bc5659836d4a6a25ac65c0a53512d660a5409a89cb308eb8172925983bd4a6123aca1d2ba2f15963ae65d178acadd6c294d4475
  | 4, 1 => 0xe06ba94d447593431d4a5472ca1d4ba2f15568ce55d178acb236da94d447590411d4a54dac65d4a13315963ae0509a8a8adb6ca94d4475933a93a672b2c65d4a1471a9678db529a88eaf770360d447593411d4a54dac99d4a132159660fd4317884af570294d447595381466a23acc1b6a5491a95b8db529a88eb2570294d4475
  | 5, 0 => 0x8eba99ea535155a8d28752e8bc5668ebc5c0a53511da811d70294d4476983f5ca802f159a610475295004f69d3f54a86351599fae9529a89e426983a94a983212da60fd7529530406983f594a5351599d2ba529a8ac4f6a3c75b8a53511da78fd75295304b68ec51c0a5491a9a3ae75d2e0bc5668ebf5d4992f109a3ae9612e8bc566983f54a863512da611d75a94d447698381b0a5491a99c0dc6c294d44767eba94a8c35159a610f52a04d456698475d4c250a39a3afd63a94d455698c75c0a53511d801306da94d447591c75c0a53511da871d70295246a69e475c0a53512da61124ea18d4566
  | 5, 1 => 0x984a1b6a53511da610875295246a6983814a6a238b5a60fd61218bc5668eba59ea535159a611d70295246168ebe5c0a53511da871d752851c6a68cc25d4a135159a36fe75294d45668dbf5d4c23e979a3aff75294d454698475c0a53c1a9a78e06c294d44768ebf5d4d32f109a3afa70294d44768eba94a7e35155a330c752951c6a698381b6a53511da851d70294d44769e3f54a862f159a60e370295246a68eba14a7e35159a60fd76b08f4566a0bf54a8635159a60fd529a8b0566983edb0a53511da491d84ba94a9269e3f54a89439599faa543214d45669c475c0a53511da612870294d44b6
  | 5, 2 => 0x8cc11d4a54d8f1a330b75294d456698475c0a5489a9a60ea52a34d44b698475fa872f109a60ba52a18d45669836d4a9d35159a911470294d4476a1c75d4a133159a6b04752953056694451c0a53511da611d70295206a6983f5b0b935159a60fd75200bc5068cbf5d4a635159a60fd52a18d44e68cc31d4a533159a771d70294d44768cb814a9d35159a790a752953056698465c0a53511da3b0c70294d4546a1ca1c0a53511da610a52a18d4566983cdc0a535159a3af070294d44769839584ba2f159a611e70294d447698475c0b93511da612870294d047698425caa5491a9a60fd51218d4566
  | 5, 3 => 0xa33f54a8635159a791d70295246a6983b9c0a53511da491d70294d447698475fac72f109a3afd75308f85e694c75c0a53511da32ea612e8bc5668ebf9d2a535159a3afd74b08fa5e698475c0a53191da2efd75200bc5668cc25d4a5491a9a611d70308bc47698475c0a549189a611d79294c24768ec11d4a54d1a9a60ea5d1789e426a1c75c0a43511da3ae770295246a698475b6a53511da792884ba94a926983f588a535159a3afa70274d45668ec11d4b6350f9a612770294d44768ebf9d4a535155a32ea5d1a8bc5668ec65c0a53511da3ae06e295246a6983f54a8635109a5b1d752e8bc566
  | 5, 4 => 0x9838dc0a53512da610c52a18c85668eb81aca53511da611d70295106a69247608ea52a6da60fe72a94d45669e3f5daa54c159a610d52a18d4566823a94a6a2a13da791d70294d247698425c6a549189a7afd52a18d4566984a1c0a5491a9a50e06e294d44768ec51c0a53512da6cfd52a18d45668eb814a6a2386da60e06c294d44b6983a94a672792da612b7028cd44768eb81bca53511da3f1d823a94a9b68a3814aa33511da871d70294d44b6983614a6a3091da871970294d447699475c0a53511da3ae0529a88e2e68d3a956a5351599faa54ba18d4566983fdcaa535159a60fd6c294c6566
  | 5, 5 => 0x8dba984ba2f159a610c6da94d45668ebf5d0802f159a871d70284d456698471c0a53511d9faa5431a8ac5468cc31d4a533959a2eea529f8d4566983f5d4982f109a60c852a18d45668ec31d4a533151a330c70294d45668eb814a9d35151a370a75308bc56699bf54a8635159a612270294d44769cc75c0a53511da28e06c294d447698425caa53512da610875294d44b69e4a1c0a53511d9faea52a60a83c68dba9746a2f159a60ef70294d4476a1b81b0a53511d9fae06c294d45468cbfdd4a535159a551d70294d4476a3475c0a53511da3b047529500526983f5987335159a3b0975284d4546
  | 5, 6 => 0x8cc25d4a53512da611d7da70d4476983f5dea5309599c0d86b294d44767eb75b0a535159a330475295366a68ec59c0a53511da60f670294d44768cba9426a32159a790c752951a5668ec29d4c22f155a70fd52a18d45668eb9dc0a53512da330c75284c85668aba94a7e35159a491d863a94a8e69f3f54a86351599faea61178aa4f68eb81b8a53512da36fd63a94d45668eba9746a2f155a611272a84d4566983394a8635159a512370294d44768eb81baa53511da611d703094a9268cbf9d4a535159a60e35d2e0bc566983f54a8635115a3afd75200bc5568ec2dd4a535151a612170294d4476
  | 5, 7 => 0x23b0a74b08bc566984bdb0a53511da3aea5d178a44269e411d4a54c1598011970294d4475984114a8635159a5d1d70294d44768cba93a6a33959a6afd52a18d4566752e94a6a2a93da3afd75200bc5367ea950c6a2b14da3aea612e8bc5568dba99ea535159a60fd763a9847d67eba5845e2b13da610652a18d45668eba5746a2f159a68fd52a18d4566
  | 6, 0 => 0x8ebf5d4e740178acf3c7eba94a6a2792de611d752e94a7d353cc23aea5da94d4567983f54a863515840f307eba94a6a27935e3afd75294d45213bd123aea55a94d45678ec31d4e752998acf3094449d4a135159e611275275306a2b3cc23b12752752a6a7a33f5d4c22f1589ef308ebf58ea535109e78fd52a610c6a2b3d1a3aea5d1a8bc567983f5f6d8529a8acf3c893a93a6a2b13de610475295306a2b3cc1faa543204d4567984758eba529a8acf1d703714a9d35159e790475294d45627bcc23ae061294d447798475d4cf61178acf308eba94aa1471a9e611d84ba94a78353cc23ae06e294d4477983f58aa54c1a8acf1d7eba95e6a290f9e612c75309745e2b3cc1d4e3612e8bc567
  | 6, 1 => 0x983f54a89439a8acf3081ba94a6a2b13de791d702953a6a2b3c7628ff75294d456798475c0a5351a08ee00983f54a86350d1a79308eb814a6a23bd19d4ba529a8ac4f7a3475d4c25d178acf308ebf5c0b935159e610475294d44f1f3cc1feea529a8ac4f7983f5daa53d1a8acf437eba962a535159e3afd75294d427133cc23aea52a84cc567a1c75feea529a8acf3c7eba94a982b0f1e60ea529a8c84f25bc7608ea73a95363c78ec2dd4e7529a8acf307ea950c6a2b0f1e60fd75294d44f203cc23aea5ea94d456798475e4e0529a88ef307eba94a983512dc01308eba94a652b351a3b0a75308bc5679e3f5c0d8529a8acf3088bf54a8635159e3b1275284d456293cc218ea529909e4b7
  | 6, 2 => 0x98431c0d8529a8acf30863a94a672b13de60fd75295004f1e3cc23aea59294c856798475c0a5521a88ee00983814a6a23805a60fd75295244f1e3cc23b00752951c6a79843dfaa5431a8acf308eba974b7350f9e871d863a94a672b3c7612ea73a95246a79e3f5d4a54c178acf468ebf58ea535159c01437ea950c6a2b34c1faa54ea18d4567983f54a8635178acf307ea950c6a2b02de3b1481ba94a6a2b3cc1faed61178ac4f7a1c7618e0529a8acf307ebb54a7d3c9a9e791d7eba9005e2b3cc1faea59a94d45678ec29d4e761178ace00983f54a862b0bda611d823a984a54dbd19faea529a89e4279e3f5d4a53d1a8acf307ea950c7335159e611d7530942642b3cc23ae0529a88e2f7
  | 6, 3 => 0x4c23ae0529a896d30823a94a6a2791de6128702953a6a2b3cc1faea51260d4567983f9d4a5351589ef3090ba984ba2f159e60fd75308fa5e27bcc1feea71a94d45679847618a543990acf307eba984982f159e6efd75294d44f213cc23afe75308bc567a2c75d4c25d178acf438ebf9d4a535159e3b14863a94a672b3cc214ed529a8ac4f79fc75faea40178acf43863a94a642b13de611d88295046a2b3cc224ea529a89e4b79847612ea611788ef1d7fba94a6a2b051e60fd752c14a6a2b3cf1faea61178ac4f798475faea5e178acf308ec25d4a549189e611d7eb34e86a2b3c76290c70294d45678eba9cec25d178acf308eba9849d33959e60fd75295303e1e3cc23b0c75294fe567
  | 6, 4 => 0x98431d4e35299cacf308eba9747635159e61288eb814a6a23bcf1d4ba529a8ac4f78ec5214ea529f4d4f308ebf5d49b2f109e611d7eb81845e2b3cf23aea612e8bc5678ebf5d4802f158a4f308ec11d4a540159e611d7ebc94a612b3cd608ea529a8ac4f7a1c7618ea50990acf1d8a3f54a6a2b0c9e611d753814a6a25bcc23afd75308be56798429d4a53e9a89ef30853a94a9835159e791d84ba94a92353cc23aea401f8bc567984a1faea40178acf307ea950c6a2b0f9e8d1d7533d4a6a2b3cf214ea529a8ac4f79840dd4e3529a8ace00982950c6a2b02da3b147f3a94a6a2b3cc1faa5351589e3278ec51faea611f4bcf308ebb584ba2f159e3aff75294d4560dbcc23aea52a48ce567
  | 6, 5 => 0x983f5d4af3513c7cf3094425d4a5491a9e70fd75294f46a2b3802871d70294d4476983f5d4a53513c90f1d8a425d4a53512de611d70294d45e23bcc1faea52a50d45678ebf5d46a2f14884f438eba93a6a33959e610475294d44f25bc76290475295366a7004c23ae05291c5ed307f3a9c6a535159e60fd7538d847d2f3cc23ae0529a8c2477983f5d4a54c1a884f437eba94a8d35159e871d84ba94a6a25bcc23aea612f4bc5679e3f5d4a53513c84f307eba9a47535159e60fd7529530471e3cc1d4ba52a60d456798475facb529a8acf438ec11d4a54d9a9e611d70295386a23bcc23aea5f294cc567a1c75d4a135190acf308eba984ba3e979e91308eb814a6a23bcc23afd70294c6567
  | 6, 6 => 0x98425d4e3529a896f1d8a3f5d4a53509de3afd75308bc522138023ae0529a88e00698449d4a1351589ef308ec49d49d4d8f1e61047538d4a9b353c7614ea529f4f66a78ebfdd4e7529a8ace0098475faea350e1a70fd75308bc5627bcc1faea529a89e2779c3f5d4a53e9e4d4f1d75309745e2b149e611d75389426a2b3cc23ac952a1cd456798475d4ba5c178ace008ec51c0a53511da60fd6c294d4612b3d0dfaa543a10d45679b475d4a53f1a8ace0098381b0a53511da612875309745e2b3c75faea611f4f65e798429d4e3529f4d4f307ea950c6a2b11de611d75275266a2b3cc208ea52a60ac3c78ec29d4c22f158a4f308ec31d4c252a39e60fd75295066a2b3cd5faea52a60ac3c7
  | 6, 7 => 0x98475c0a5509a8acf1d7eba9cec23e979e8f308eb814a6a23bcc1faea71a94d42778eba974a53514884f3f8eba94a7e35159e611d75309745e2b3d0e3b0c752951c6a7983f54a8635190acf3c7eba962a535159e611d70295466a23bcc23b124ea1cd4567983f5d4a53b9a8acf3c8ebfdd4a535159e86fd52a610c6a2b3cc23afd752b94a9b798475fae0529a848f308ec31d4b7320f9e60fd75294d4592b3d0e24ea4e9a8ac4f78ebf54a6a2b0c862f1d863a9cea533959e711d75309745e2b3cc2571d70294d447798475c0a53511c02f43823a94a6a2b13de710a75294d45627bd1a3afe75294d4567a3475faea611f4bcf1d8a449d4a135159e3b037539d4a6a2b3c7618e06e294d4567
  | 6, 8 => 0x9e431faea52a60acf438ebf5d4a635159e871d863a94a662b3cc218fd52a18d4567a1c75c0a54e9a8acf30943fdd4a535159c01307ea18d4560e350e611d70294d447798475d4b73f1a87cf307ebb54a7d3513de3afd75294d45226bcc222ea52a28d4567004f1faa5431a8acd308ec25d4c252a49e3b0a7539d4a7d353cf23b0c70294d456798475c0a5351a48ef308eba94a8f35159e60fd753414a6a2b3d0dfaea52a60ac3c798475d4a54d99096f1d8a431d4a5471a9e611d7eba94a9b203cc23aea5d178ac427983f5dee0529a8acf308ebf54a873512de86fd703614a6a2b3cc1faa5431a8ac43798449d4e3509a8acf438ec25d4a135159e86fd75294d44f25bc75fcea73a94d4567
  | 6, 9 => 0x98429d4a53d1a8acf308eba974a530159c01308eb814a92353002611d75278d4566983f54a8a431a8ace008eb81b8a53511da871d823a94a9b1e3c76290c75294cc567a1c7616ea529a8acf308eba9848b2f159e3b14702953a6a2b3c7612ea73a94d44b798431d4e352a38d4f30893f54a8635159e60fd75200bc5627bcc23afd75350bc4278ec11d4a5351487cf307eb354a8435159e3aff75294d456293cc23b1470294d447798431d4a54c190acf308ec11d4af52a6de60e06c2953a6a2b3cf23afe75294d45678ec11d4e752a6cd4f308ec31d47632159e790c75294c85627bcc1faea3d1a8ac3e7983f5d4c23d178acf437eba94a7a35159c01307ea94d4561034c1faa54c218ac3c7
  | 6, 10 => 0x9e3f5d4a5469a8acf30863a9c6a533159e60fd529a8ac32183cf23b0975294d44b798475d4c0509a8acf1d7eba9cea53509de610a75308bc5627bd0e14ea529a8ac4f7984a1fcea529a8acf30853a94a7d3c9a9e611d751f8ec6a2b3c7618ea5299cac5278ebf5d4a54014878f307eb094a8635159e60fd75294d4572b3cc1faea351789e427983a9aaa53513c96f308eba94a672b12de611d703614a6a23bcc23aea5d295363c798475fac243978acf308eba9c0a5491a9e60fd52a18d4560e3c76290475295363c78ec5216ea529a8acf437eba9845e2b13de60fd75308fa792f3cc23ae0529a88e007a1c75d4ba35178acf3094431c0a535159e3b0375294d456293c7628fd75200bc567
  | 6, 11 => 0x8ec29d4a53e9a8a4f1d8a3a984ba2f159c01308eb80d4470e34c1faea611789e427a1bf5d4a53513c84f307eba94a6a13895e60fd70a95306a2b3c75faa535158a43279847574a5439a8acf307eba97ca54c159e3b1484ba94a92353802791d70294d447698411d4e352a6c78f3085ba9c6a535159e60ea612e8bc5627bd0dd4ba529a8ac4f7a1bf5d4a1351589ef438eba984ba2f159e60fd52a18ea6a2b3cc23afd7da70d45678ebf9d4a535158a4f307eba9c6802f159e3b14853a9845e2b3cc23aea5f294ce5678ebf5d4c23e978a4f307eb494a8635159c01308ea94d44706347624ea73a84d4567984be3ae0529a88ef438ec25d4a5491a9e611d702f94a6a2b3cc23b0a52a1cd4567
  | 6, 12 => 0x983a974a53513c84f308eb814a6a23831e611d70294d4470e3802612870294d447698425d4e352a48d4f308ebedc0a53511de611d7eba9005e223cc23b13752e8bc56798475faeb529a8acf30863a94a8d35159e60fd52a18d4560ebce1faea529f4d44f7983f54a86351585ef1d863a9cea5471a9e610a7538d845e2b3cf23b1275284d4567984a212ea529a896f308ebf58ec22f159e611d7fba94a9b353cf1faa543a10d45678ebf9d4a5351581cf308ebf54a8735109e60ea67295306a2b3cc1facc52a18d4567
  | 7, 0 => 0x4c23aea5d1a8ac1c7004c23afd752dc7c2f7004c23b0475295366a798475faa5439a8ac1f898475faea529a8ac19898475faea529a8ac4a898475faea401d8d456898475faea529a8ac3d8004c23aea529f4d40b7983f5d4a5351589e0f898475d4ba529a8ac348983f5d4a5351589e3989847618ea52990ac3e89847624ea4e9a8ac2f898475faea61178ac0f898475faea5fa94d4568983f5d4a5351585a24898415faea529a8ac4f8983f5d4a5351589e3b898475faea35178ac4289847618fd7529500568004c23b0a751a8ac1c79847624ea4e9a8ac4c8004c23b0a75294fa6a7004c1faea2b0bc5a1c7004c23aea529a8ac0a79847624fd75308bc56898475faf270294d45689847614ea529a8ac348983f5d4a54c1a8ac1d8983f5d4a54c1a8ac2f8004c23afd529a8ac327
  | 7, 1 => 0x4c1faa543a10d4567004c23afd75178ac0f798475faa5439a8c856898475d4ba529a8ac1c898475d4a5509a8c856898475d4a53f1a8ac3e89847612fd75308bc568004c23aea529a8ac04798475faea52a4cd4568983f5d4a54c1a8ac3c89847614ea61294d456898475d4ba529a8ac0f89847624ea5ba74d456898475faea61295245689847618ea52a84c8568983f5d4a5351589e42898445faea52a60d456800002611d70294d447698475faea529fcd4568983f5d4a53519cac4f898475faea61178ac428004c23afd75294e26a7983f5d4a5351589e158983f5d4a5351589e07898475faea68a94d456898475faea52a6cd406898431faea529a89e4b898475faea529b8d4568004c1faea52a34d4567004c23b0975294d44b798475faea5b9a87c0b898475fae0529a8ac2f8
  | 7, 2 => 0x983f5d4a5351589e4c89847612ea529a8bc47898475d4ba529a8ac42898475faea59294d456898475faea3b1a8ac0b89847618ea60294d456898475faea401a8bc568004c1faea52a60ac2f7004c23b0475294d434798475faea529a8ac218004c23afd75238d41c7004c23aea459a8ac1c798475d4a54e9a8ce5689847624fd75295363c8004c23b09752948e2f7004c23afd751d8ac2f7004c23afd751a8b8157004c1faea3513c681c7004c23b1275284d456798475faea6a308bc56898475faea56294d4568004c1faea52a60d43479847624ea4e9a8ac3c8004c23afd75294d427798475faea61284d4568004c23aea5b9a87c0b798411faea529a8ac4f8004c23afd75294e06a79847618fd75295363c8004c23afd750d05e1c798475faea54a94d4568004c23afd7526c781c7
  | 7, 3 => 0x9847608ea52a7cd4568004c23aea55a94d4347984761cfd751d8d4568004c23afd752dcd439798475fae0529a8c256898475faea61295363c8004c23aea350d0380b798475faea529b4d456898475faa543a08d45689847618ea52a6cc8568004c208ea529a8ac4f7983f5d4c235178ac4f898475faea57294d45689847618fd52a1cd4568004c23afd439a8ac1c79847608ea52a74d4568004c23b1275274ac2f798475faea52a6c781c898475fae052a70d4568983f5d4a5351589e248983f5d4b4529a8ac4f8004c23afd75308ac33798475faea5a1a8ac3e8004c23b0475294ac2f7983f5d4a54ea60d456898475faea61294c0568983f5d4a53513c7c3c8983f5d4a53e9a8bc4f8983f5d4a54c1a8bc568004c23b1275274d4347983f5d4a54c1a8ac0b8004c1faea2b13c5e1c7
  | 7, 4 => 0x9847600ea529a8c8568004c1fae06c294d4567004c1d46a2b13c380b798475d4ba529a8ac2f898475faea612dcbc56898475faea529a8ac138004c1faea529a89e4b7983f5d4a54c1a8ac3e8004c1d4a54c1a8ac0b798475faea612951c6a898475d4a535190ac4b898475d4c252a2cd456898475faea529a8ac408983f5d4a5401a8ac4f898475faea6a294d4428983f5d4a5491a8ac4f8004c23aea3b1a8ac0b798475fae0529a8bc568004c23b0c752951c6a79847618ea52990ac4b8983f5d4a5351589e06898475faea529a8ac498004c23aea2b0bc380b798475faea52a38d41c898475d4a5459a8ac1c8004c1faa54c218d456798475faea60a94d45689847624fd52a1cd456898475d4d45d294d456898475faea529a8ac4d8004c23afd70294ac2f7004c224ea4e9a8ac4f7
  | 7, 5 => 0x4c23afd75308bc34798475faea52a00ac3c898475faea5f2953656898475faea52a48ac3c8983f5d4a5351585a2889847612ea52a84d4568004c1faea529e8d45679847618ea52990ac348004c23afd35168ac1c7004c23b0c75294cc5679847608ea57a94d4568004c23aea529a8ac087004c23ae052a74d456798475d4ad55a94d456898475faea529a8ac3f8004c23ae0529a8ac0b7004c23aea52990ac0379847612fd75294d42489847614ea5ba94d456898475faea529a8ac35898449d4a54e9a8ac4f89847614ea529a8ac4a898475fac252a1cd4568983f5d4a53513c8e3c8004c23b0175294ac2a798475d4c25d1a8bc568004c1faea52a60ac3c798475faea529a8ac2989847608fd75295363c8984760aea529a8ac4789847608ea529a8ac3e898475faa5439a8ac1c8
  | 7, 6 => 0x4c1faea61178ac4f798475faea529e0d4568004c23b0a75294d434798475faea612e8bc56898475faea5b9a8c83e898475d4ba529a8ac3c898475faea611f4bc56898475d4a5459a8ac2f898475faea529a8ac0d898475faea529b0d4568004c1faea528d05e2d798475faea61178ac0b8983f5d4a54c1a8ac478004c23afd529a8ac1f7983a984ba529a8ac4f89844dfaea529a8ac4f89847624ea529a8ac4b898475faea5ba94d44289847618fd75294fa6a898475faea569a8bc5689847626fd75308bc568004c23b0475295363c7004c23b0b75294d4567004c23afd751f4d41c798429faea529a8ac4f8004c23b0c75190ac1c798475d4a53519cac47898475faea57a95366a898411d4a5351589e3c8004c23afd75200bc5679847614fd75308bc56898475d4ba5ba94d4568
  | 7, 7 => 0x98475faea5ba94d4248983f5d4c252978ac4f8004c23aea612e8bc56798475d4ba529a8bc568983f5d4a5351589e3a8004c23aea61178ac0b798475faea61294fa6a898475faea529a8ac2b89847618ea61294c8568004c23aea5d294ac2f7004c23b0975295246a798475faea5ba94d44c89847626ea5d294d4568004c214ea529a8ac4f7004c23b0a75308bc567004c23aea5d294d43479847618ea52990ac1c898405faea529a8ac4f89847614ea529f4d456898475faa5439a8ac2f8983f5d4a5351589e02898475fac761294d4568983f5d4a5351589e3389847624ea5f294d4568004c23aea4e9a8ac027004c23b0a75294ac2f798475faea53294d456898475faea53a94d456898475faea529a8ac3689847608ea529a8ac478983f5d4c2529a89e4289847624fd75294fa6a8
  | 7, 8 => 0x98475d4c25d294bc56898475faea52a6c780b898475faea529a8ac12898475faea54294d456898475faea5ba95006a89847612ea5f294d456898475facd52a1cd456898475faea52a6cd44b8983f5d4af529a8ac4f8984760afd752dcd43e8983f5d4a5351589e288983f5d4c0529a8ac4f898475faea579a8ac3e898475faea529c4d4568983f5d4a54c1a8c856898475faea529a8ac4889847624fd752dcd43e89847608ea529a8ac4b898475faea3b1a8c8568004c1faea529a8ac1d7004c1faea529a89e42798449d4a5351589e4789847602ea52a74d4568004c1d4a52b0bc5a0b798475faea61a94d456898475d4cf61294d45689847624ea4ea6cd4568004c23aff751a8ac1c7004c1d4ba529a8ac4f7004c23afd75295363a798475faea52a58d45689847618fd752dcd43e8
  | 7, 9 => 0x4c23b04751a8ac1c7004c23aea529a8ac057983f5d4a53e9e4d45e89847624ea4e9a8ac348004c23afd52a1cac2f7004c23aea3516cac1c798431d4a535190ac4f898431faea52a60d4568004c1faea4c1a8ac1c798475feea529a8ac15898475faea529a8ac1e898475faea529a8ac1a89847618fd751d8d4568004c23b09751a88e1c798475d4a5459a8bc56898475faea61178ac478004c23b00751a8ac18798475faea5aa94d456898475d4a54e9a8cc56898475faea612dcd43e8983f5d4a5351589e038004c23afd752951c2f798475faea529a8ac10898475faea529a8ac278004c23aea52a2cac2f7983f5d4a53d1a8bc568004c1faea5293c682f798475faea529c0d456898475feea529a8ac1c8983f5d4a5509a8ac4f898475faea52a75363c898475d4ba529a8ac3e8
  | 7, 10 => 0x9847612ea61294d447898475faea611d8d456898475faea5e294d456898475faea57a95363c8004c1d4a52b13c5e0b7983f5d4a54c1a8ac1c89847612ea529a88e1c8004c23afd701a8ac1c798429d4a535178ac4f89847618ea5ba94c8568983f5d4a5351585a2a8983f5d4a5351589e16898475faea6126cbc568004c1d4a53513c680b798475fcea529a8ac0f898475faea529a8ac418983f5d4aa529a8ac4f8983f5d4a54c228d456898475faea551a8ac3e898449faea52a60d456898475faa54ea1cd4568004c23aea528d05e0b79847624fd752952a6a898475faa5439a8bc568004c23aea52a6c780b79847614ea529a8ac47898475faa5439a8ac0b8983f5d4a5351589e09898475faa5439d0d4568983f5d46a2f1589e3e89847624fd751d8d4568004c23afd529a8ac0c7
  | 7, 11 => 0x9847614fd75294fa6a89847624ea4e9a8ce56898475faea52a6cd4158983f5d4a535158482389847604ea529a8c8568004c23b0c70294d4567004c23b0c75294c834798475d4ba52a6cd4568983f5d4a54c1d4d4568983f5d4be529a8ac4f898475fae0529a8ac0c898475fae0529a8ac1c898475d4a5401f8d4568983f5d4d252a60d45689847624ea61274d45689844a18ea529a8ac4f898475fafb70294d4568004c23b0375294d45679847608ea61294d4568004c23afd751a8ac17798401faea529a8ac4f8004c23aa5439a8ac0b79847614ea52a6cd456898475faea5b9a87c2f89847602ea529a8ac478983f5d4a5351589e4b8983f5d4c252a60d4568004c1faea58a94d456798475fcea61294d45689847608ea529a8ac1c898475faea529acd4568004c23aff75294d4567
  | 7, 12 => 0x9847612ea529a88e2f898475faea529a8ac11898475faea3b1a8ac2f89847618fd75308bc5689847608fd75295366a8004c23afe75294d4567004c23afd75308fa5e798475faea529a8ac378004c218ea52990ac4f798475faea529a8ac1789847620fd52a1cd456898475faea529f4d40b8983f5d4a5379a8ac4f898475faea61178ac348004c23afd751a8ac22798475faea61294ce568004c23afd75294fa2f79847624ea52a48d456898475faea52a6cd442898475fae061294d456898475faea5ba00d43e8004c23b0c75294ce56798475faea529a8ac2c80000260fd52a18d4566
  | 8, 0 => 0x98475faea612953a6a2b4cc23afd753094a6a2f15a6611d7eba984a5351581720098475faea529c8d4568004c1faea529a8ac4f0e44c23b0c7eba94a6a2b0fa6611d823f5d4a5351587920098475faea61294ac2f8004c23b0c75294d45605c002611d7eba8d4561f0722611d89bf5d4c2529a8ad200004c23aea35158380b798475faea529a8ac1c05c802611d7eba94a763515a0000098475fae0529a8ace0098475faea52a00d4568004c23afd75295246a2b4002611d7eba984a5350d2001308ebf5d4a52b0bc3900098475d4a535158680b8004c1faea529a8ac2f16c002611d7eba94a6a2b01a00130893f5d4a5351589f000004c23b1275274d4567004c23afd75294d4340e44c23b127eba94a6a2f15a6611d7eba94a6a2b0bc49200004c23b0475294d4567004c23afd75308d45e2b44c23afd753094a6a2b0f2401308ec49faea529585f00098475faea529585e2a8
  | 8, 1 => 0x4c23b09752953a6a2b4002611d7eba94a6a2b00a001308ebf5d4a535158671308ebf5d4a54e9a8ac2f9004c23b0975294d45605c4c23afd75294d4561782e401308ebf5d4a52b0bc49000004c23afd75308bc567004c23afd751a8ac470e44c23afd75295366a3215a401308ebf5d4a5350d05f00098475d4c25d294d4568004c23b137eba94a6a2b4002611d7eba94a9b350f2001308eba94a6a2b02c0f1308ebf5d4c2529a8ac3e9004c23aea61294d45605c002611d853f5d4a53515a001308ec11d4a535158791308ec31faea52a84d4569004c23b027eba94a6a2b4002611d75294d4560e02e001308ebf5d4a535180ad1308ec25faea529a8bc569004c23b097eba94a5617c4c23b057eba94a6a2b0fa401308ec49d4a54e9a8ad1308ec49faea529a8ac3e9004c23b1275294d45605c00260fd753094a6a2b13e2611d7eba96ea5351585f3308ebf5d4c25d294d4569
  | 8, 2 => 0x4c23afd751a8c8560e4002611d7eba94a6a2b0a2001308ebf5d4c0529a8ad00098475faea52958782f8004c23b007eba8d4560e44c23afd75294d4642b0d2401308ec49d4a5351588f00098475faea529a8cc568004c23afd75294ba5617c4c23afd752dd4a9d3515a401308ebf5d4a5350f0691308ec31faea529a8ac4b998475faea5ba94d45e2b4cc23b127eba94a9b3515a6611d7eba94a6a2b0f85f3308ebf5d4b7529a8ac0b9004c23aea529a8ac2f05c4c23afd753094a6a2b11e401308ebf5d4b7529585f000004c23aea5d294d4567004c23afd753094a5e2b4002611d7eba94a6a2b0ea2611d863f5d4a54d9a8ad20098475faea529c8d434898475faea529a8ac470e4802611d7eba9366a2b072001308ebf5d46a2b0702d00098475faea56a94d456800002611d853a94a6a2b380001307eba94a56178b5c01308ec05faea529a8ad000983f5d4a5351589e2f8
  | 8, 3 => 0x4c23b0c7eba8d4560e4002611d863a94a6a3215a001308ebf5d4a54e9585f1308ebf5d4a535190ac1c9004c23afd75294bc5617c00001308ebf5d4a5471a9c000098475d4a5459a8ace0098475faea529585e0b80000260fd75294d44f1a3cc23b0c7eba94a6a2b0d2401308ebf5d46a2b0d0391308ec29faea529a8bc569004c23afd752953a6a1a4002611d7eba8de6a2b072001308ebf5d4a5351786900098475faea529a8680b8004c23aea5ba94d45605c002611d7eba94a6a2b00e0000098475faea528d05ef308ebf5d4c252a6cd456900002611d7eba94a9b1e3cc23afd75295006a2b0fa401308ebf5d4a5509a8ad000983f5d4a5351589e3c8004c23aea529a8ac0b0344c23afd75294d456178a26611d7eba94a9b35158393308ebf5d4a54e9a8ac3c998475faea529a8ac3c05ccc23afd75294d4560e05a401308ec09faea529a86900098475faea57a94d4568
  | 8, 4 => 0x4c23afd75294d45625c002611d75294d45e2b02e2611d7eba94a6a2b0f8173308ebf5d4a54d9a8ac2f998475faea61294d4561a4cc23b0c7eba94a6a2b072401308ebf5d4a52b0f85f000004c23aea529585e0b798475faea57a94d4561e4cc23afd75294d4561a072401308ec29d4a535178ad00098475faea529a87c348004c23afd75294d4560b400001308eba94a6a1a02dc01308ebf5d4aa529a8ad00098475faea56a94d434800002611d7ea950e6a2b3802611d893f5d46a2b072001308ec05faea529585f000983f5d4a54e9a8ac4f8004c1faea529a8bc5627c00260fd75294d4562782e001308ebf5d4a535158131308ebf5d4c2529a8c8569004c23afd751a8bc561f44c23b127eba94a6a2b0d26611d7eba94a6a2b0f8793308ebf5d4a53e9a8bc569004c23aea529a8ac3c05c4c23afd75294d45e2b02e6611d7eba94a6a2b11c5f200004c1faea529589e2f7
  | 8, 5 => 0x9847618fd75294d45617ccc23afd753094a6a2b10a401308ebf5d46a2b0bc391308ebf5d4b7529a8c85699847612fd75294d4560e480260fd75294d4562791e2611d7eba94a6a2f1588f3308ebf5d4a535158682f900002611d7eba94a7d353802611d7eba94a56238be2611d7eba94a6a2b0702b200004c23b0c75294c8567004c23afd75294de6a2b4002611d7eba8d45c2b0722611d7eba984a5351583920098475faea529a88e348004c23aea529a8ac3e05c4c23afd753094a6a2b03e6611d893f5d4a53519cad2009847612fd751a8ac1c8004c23afd752f94a6a2b44c23b127eba984a53515a6611d7eba94a6a2b11c7920098475faea529585e288004c23b12863a94a6a2b4002611d7eba8d4560e0562611d893f5d4a535158392009847600fd75294d4568004c1faea529a8ac4f1f44c23b0c7eba984a53515a40000983a94a6a2b13c16e0098475faea611a8ac1c8
  | 8, 6 => 0x4c23afd751a8ac3c0e44c23b127eba96ea53515a401308ebf5d4a5351588500098475faea52990ac2f898475faea61294d45617c802611d7eba94a6a3395a001308eba94a6a2b02c1300098475faea529a8ac1589847618fd752dd4a6a2b4802611d7eba94a6a2b01e001308ebf5d4b7351583900098475faea529a8c834800002611d7eba96e6a1f3cc23afd75294d45617872401308ebf5d46a2b070311308ebf5d4a5351588e3e998475faea6a3094a6a2b4cc23afd752953a9b3515a6611d7eba94a9b35178ad3308ebf5d4a54d9a8ac0b9004c23afd75295365617c002611d7eba94a6a2b03e001308ebf5d4a535158731308ec49faea529a8ac2f998475faea529a8ac2f154802611d82bf5d4a53515a2611d84bf5d4c2529a8ad20098475faea55294ac2f8004c23afd75294d4561dc4c23b127eba94a6a2b132401308ec3212ea529a8ad00098475faea52a80d4568
  | 8, 7 => 0x4c23afd75294d456124002611d7eba968a53515a00000983f5d4a54c1a8acf308ec31faea529a8bc569004c23afd75274d4560e4002611d7eba8d45e2b0722611d7eba94a6a321587d20098475faea35158380b8004c23b127eba94a6a1a44c23afd75294d4561e072400009847612ea529a88ee00004c23afd751d8d4567004c23afd75294fa6a2f4002611d863f5d4a52b0be0000098475faea2b0bc38e0098475faea529a8ac4c898475faea52a74d4561a4cc23afd75294d45e2b0d26611d7eba984b7529a8ad3308ebf5d4a535158680b9004c23b0c7eba94a6a1a4002611d7eba94a561a0be0000098475faea350d038f308ebf5d4b7529a8ac1c9004c23afd752dd4a6a1f44c23b127eba94a6a2b0f26611d7eba94a6a2b070313308ec25faea529a8ac2f9004c23b047eba94a6a2b4002611d75295366a2b02e001307eba94a6a321589f1308ec31faea529a8ac3c9
  | 8, 8 => 0x130863f5d4a5351589f000004c1faea351589e1c7
  | 9, 0 => 0x98475faea529a8ac2f89847612fd75294d456898475faea61294d456898475faea529a8ac1c89847624fd75294d45689847618fd75294d4568004c23afd751a8ac1c798475faea529a8ac34898475faea529a8c856898475faea52a6cd456898475faea529a8ac47898475faea529a8ac3e8004c23aea529a8ac0b7004c1faea529a8ac4f798475faea52a74d456898475faea529a8bc56898475faea529a8ac0b8004c23afd75294ac2f7004c23afd75294d434798475faea529a8ac3c898475faea5ba94d4568
  | 10, 0 => 0x4c23afd75294d4567
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xe9fa3b5ab0b7dee883e7818d
  | 3, 0 => 0xba507c81b2ba227395647432915a75e48f532a1c7d3b2ee76a8b9018666330ef509dc22c428a0fc52fee7d4f1ef031e9123b78dd10f6dcdc
  | 4, 0 => 0xfffbde93fc07fb04ecdea4c4e91427ece33d4b12e0624cecdef00c7ddb84b911d488103eca5a6ac1c46fa1bcc02d16cabf59f35cbda5b1b5bc6115b4b86dcac3b5064209b047f8699d4f67519cbff862964cebfb956e5e799535d1d5933390f18d106c148ccfc1608b58506d8995f0fd7399f6f35ec11e355da46cff5cd0588f5b2966985a83cec9594a0f8b5317904d4bf1efda4a4e237048cb9e6242881bd13abd62f433ed2f972b61fabf2a8a340e28a567bf24ae46961ccd3dbe190d3f8e0996ba67050f31d903681eec034e136f01abcab8
  | 5, 0 => 0x369e7792367f257b35740c5433a64ffa33008c9132f24ca332839a4f31781c9d312a8a943116599b2fe244ad2fe112622fb622582c92d3122c6096472b68e2f42b13b27f2b13288e29b225b92761a280268b339c2593e1eb2534294b217b82f5209670f82094f0ac1f7019a51ea855751e7623771e34cf861de28a001ce9c1af1c7712691ba2502f19b13d6e1927f0b91900c9e0176cb7ba174476a01533ac3c12fda99d121667701014c8400e6b8a080e593c510d09a90f0cc2cb450c8d48080c1f9c390bebe7da0b5f2c920b0a621609b523990925b4aa084c2b8307f772f40537d29c050f61e204cad5aa0449ec3803e30af10276d95a0137310700d98e1a
  | 5, 1 => 0x7ab59b4579d851c279aa49097920c456718b3ccb70dec5c470d594a96ff1fd726ef5589a6dc143ac6cdbce096cc7fd3869c8907e698db3c068eb95426897988a65c407b4645deac96305aef75fe6d2ca5f08bc585df023025d9f3a7a5c730e275bc51de55b2a79af586bde7257b095495727b380566b335a53e9474250e3b45c5001b9cf4fdc490d4fc484924f65e5714dba7e5b4d21250e4c6f54a34c4ea9bd4bf8875e4b9e40b94b530b664a5204b24a09a4c248f9d367464ec8c74619b0fd4593934f457a7909448e4bcb429c35c64284cbe742283fe34107197b40f1b9493f7666ef3e8e066b3d805920387f48bd38695b4d378bdcc63756ec2c36b07560
  | 5, 2 => 0xce0ce8dbcb54e839cb03553ec9d8d370c9889407c8fcb6f1c78e4d1ac6f8d145c60d38adc4b5ccb0c447f3d1c373df61c342ac4dc1dd7d16c06dc851c05405c6c0398487bf7d4c95beb5cb71bdde04c0b86891e3b6262896b5cb80b2b57a45e7b5315aaab225c6d8b12cb1e0b0b587eeb09cff0bb076cb81b034cf85afdeeb16acf2c130ac04dd56a48a5225a1d035a0a190a436a089c9e0a06dba7ea01dc73c9f8670b49b087bb999f29962994840b6958ae26a94fb737b9421aa8a930707e2917861bc911402de908c1e0590123a238e66cdfa8c22ae748a6afddf89d5b89f881cb07187067e1185948d1084a301cd839323628270a3ed7ebb0d8e7e7c177e
  | 5, 3 => 0xffbc7c15fd915a9cfd67fe90fd2c121dfc68e360fb8195a0fb02e53af965984bf95da17ff7e20fe0f696007ff56be8bcf5626db2f5218d92f51515bcf4f0b4f4f4ac38fbf3aa7fb1f326870ff1276fc3f0d9c402f057b866f04a4e8eecf45145ecb0df3fec63d2dbebff3303eb6c433eea1795a7e93301ede7fb263ae745b20fe691ad23e0b2f4a9dff2ed85de963501de673accddca129fddb9dd0bdd210589dbf8047fdb7af008db78c62bdb5407d0d6368f59d2fb6e32d23a5729d1ea1cf5d0e2de72ce90a98fce67d7ac
  | 6, 0 => 0x2a6b14e42a19909528f83f1428811eac27ce3d8b276e61a526eebf3026a5bb4b2426191d23b1e1da21c8015020d1246e205558042042bf7a1ed4826c1e92126c1e352cc11bdbbb5d1b0d9afb1a7a2e201a54bd5e1a313ee01a2658ce193636b31902ac9818fe9a7c186a2d5017f6ad5817db599f179488ad17182f26163304e015eae28315199a6d13c8f70f135249c81326997912fa7e09129ef6fa11e8d9ea100c07a00e862cc20e78fc040dc3dd9d0d2ae6370d06b94a0c90177b0be4b0f40ab8a0320a93fbf50921038a082e06a0063e9716058b20ac053c037b0509303f042b72890411a7ab0410545d0381a0c80334d255030c5ef70092c615001780e4
  | 6, 1 => 0x45540675454b62cc44aacfbc444fe34a429fe0c041f0f1be416bcbd241523552415190ee4145bde4410b937340203e92400711674003e9133ee2b9e63e83f2423e6f8a413e5dd2c93e364bd83e0b008e3de7e5c53d837ebc3d6bb7f23d60bdd53d48ad4d3d45c7473afddb983ac84c2d3a6a71c33a2dc92b3867b93237c394e537baa4813732bfa8361c60fa3605a7bc359f3a0535655ee735286b263507f3403503e46334b03ccc3496c7fb344104cf342aa18633d30d4d3389fa7b33203a9f3280250931d4333331c98ad3313888f3307c5a42304d4f402fdc617b2f16d45e2e3b05fe2db8d9372d79101f2d6ddd7f2c7d8ce62c77766d2c34741e2b7858fc
  | 6, 2 => 0x6a024b3069e5146f698d403d69715e4168fabb85687bdc8f686788cf6808c8ee67273dd2666e132c65afbd2a64054c0b63a03cfd6320f1a461ecdcb661c4ed896188b52c5ecbc3ca5e2feaa45dd43e5c5da3b51d5cf85e665beb1aae5ac092f85abaa70b59b95a2059349015588423eb5874be1f5866feb8583fd5c85824549657b3d08c574e51c15744377156db92e956672f5f55eab3ee54d63a4d545bf0bb5420f4875415e4b853e01f1753ae3217539a2804519108d25045ef154ff427054eb735214e9127334e3283c74c61601c4b8ef2234b3e478d4b3abdd44aac27244a9aa1794a9922c34a4fdafe49e10e94491bc6104833bbd9463c303c45d66bbe
  | 6, 3 => 0x9c725e7e9c3fcd959b4b69a89a15f41798e37b0f98a05e4e9878c629981ba36f981a83e197a437e2965c29ea962641b29618555d9596a529952e9f1394300694940b4c629393f51493930ba09332838d920e56d59206c16b916ba412907fc9a890242f078dda8b1387bbda7b872f89dd85fb74ef85be159d84ed92588470b442814cf3358144dd717f68a5fb7ed891767e0e1b5f7de07b007cd662b17cb52f687ba526317ab194d17a70712c7994e3337985377978a083c7784a226477df43b2758d850e73bd502c736536fe7291ccc17228ca8770afa880700e81636f69c6196f3846056ec1a9096da8f16e6c71de1a6c7118026bdb596e6bcbdeb56a4de9f9
  | 6, 4 => 0xc283d34cbea87c7fbdf52730bdec9cd9bdaf8074bd65b841bd0a34b0bce8001bbce4c3eebc1e5e92bbe2b897bb9fe414bb38ac00bb17e974bb16e0c0baf76e57bad21517ba677b21b9db3835b9d938b3b9a44b40b92e605eb8d510ebb765617bb7295390b6320a09b5bf4b31b5b52458b53869fdb51c147eb42f7a2bb3fdc779b3b04ab2b35743a8b29c0e30b205ce35b196c6acb14935d1b12f59b7af8d46c8aeff8942ac88b9d9ac0491d0aafb79b2aaeb72e3aa90c15ea98b36e4a7ddd2aaa6fd6d26a65150d4a575f414a47a42f5a2db24dea267955aa1f3e2b1a10717c7a0c2cc74a0abe02aa079e1379f86b85a9e8f2c439e3305759db822059d73e283
  | 6, 5 => 0xe7c148e8e7466a3ee716bd7de65e9234e6423cb5e36c0dc3e2ee9803e2eb225be26dd8a6e236e805e11cfd4ae0d2d6a9e0273d41e001cc7fdf967000df7a1a81ddbb3cd6dcfa7853dceba268dc224a8fdba9f487db97f1a4db16fe79da7eddb6da75df99da357835d930abb8d8e21d22d73997b4d6d10b5fd6646ffdd63e6ce1d62d3c32d5b916c1d59e4209d591630cd53c540ed468e4f6d367043bd34aaebcd317f223d27bca88d19d9e37d03cd36fcf2674c1cf21cc79cef0778dce1d2a0bcdf5be93cd354b03cb6e78a0ca2811f4c8f30392c8e70fd0c84a96efc756269bc730b5d9c5ff456dc5306139c4f479fdc4b9102ac3906352c323a45cc2c6dafe
  | 6, 6 => 0xffd96748fe98e539fe31fab5fc856751f9ee13f0f91856bdf7fcacc1f68fc25af652e8a3f60c8714f5fccd4bf5c0a212f590f536f58b9cdff3e8151ff2d39c1af143f3b4ecc3c202ecaff37be9f34529e9445207e935fadae91a5df2e8d7fdef
  | 7, 0 => 0x2e101a972de9fe032d6737792d1d0d1e2b0e492d2a600a3229306c522815015727e74cc827d0acca27c4d6e3277e573f2714baa926c225bd2633b312258761602533f69724efac1723d93b70234866332307bf3221fa1ee321cb3b3c1f1a479b1f0148f01e77fc541c33f5bf1b722ad31a4a11a019ae387a19634af116c0df891601cfe61547f0f51537a7f61506159014ff114d12fd313812e846a9123b3b991140f4c4108324591007aea90fc941d00ef476040e1bd4710e03822b0df008fc0de032930dd44cc40b0574dd0ac657090a9a1d4d09d264210835339407998b4a071de44c06eee07a066f8a8f044b332503d842e4039c3b350330632002c364bd
  | 7, 1 => 0x4e41bcd54e2b813d4dccae254d4b17094d0d74164c28b95f4bdfe6ef4bc78a2c4ac48e834981c6814958d8e94955af42490ba9af475281cd467c0d4f465321604643b872455183d5447d16a244797c2d4420581a42390775421d704740ebbff840bfa88940a923ea4077aa904045a0e1401f92f33ff940e03f73a11d3db72de63d8197a23cc1bad43c8294463c06989b3c015fe63bdfdae03bd152e83b5847213aa148663a3163f339fe8d3739a7684f39079e3a381ed65a37fa6f0237e605ea378cbba2376cb65436f07188362ff38e35a47e73350dcf8f32bc1e1b3277395c323564fd32283a813093e9592f301c752f0cbb1b2eff9d632e8533da2e36469d
  | 7, 2 => 0x72c602c072c58df87214634671d1982470e9eb5f70cc9083709a62546eeb66f16e4e78116e1a5c066e0a03796d2730ba6d1514826c495c036c4356656bc90d16698cf8b468657e67672ce5d866eb7acd65cc0e9b64e6a230646e801163fb0c0c614a4f2c6050e2285ff890cb5fd523fc5fc392f65f34f3355e712e4e5d974a875c0494c25bf82f0d5a9777725a636b6559e17c895966aff059366fdb58ddb577583890ad57f0fff957b6c7f95799db1156cf85cc56925d3f5672ead6559e676b54c64f7653b00f5c5399f14552dc31de52992d47525ae1b7522a5e815119ca6f50c2a58750acece950872fcb50649d0c4faac8a24fa3ab074ee8c38a4eb0d163
  | 7, 3 => 0x99168e9e9898d07b9878c62997529b3896e8ed4b95f0c3de95c99e7a950b814e92d7faf0928b4f66924f5935921eaa13920b3ed98ec8fc928c495a648c40d7d48c00c5668ba6b0fc8b60621f8adda8ce88731ee8883f3e818830865b87fdc03f871719b7865be3a185f0ceb6844adebe836aaf1681f48fca81da0eb381bfbb75817d93438041b8bc80116c0f7fb3d6997fa99b9f7f03b50f7e14f8d07e0903ce7dda26a77dc6406f7d5cec3a7d2bd44e7c6116f37b8112ca7b11ec7f7b100bf37ab42d8c7a2473d178ada03678a2755d789069c578888286786311c477d72bb876040d0274e5882e74a90ca4748d2f0e7481cf7873f936e973846ad4735c519d
  | 7, 4 => 0xc4624078c4395fc9c40a3648c3c017b5c3058ccfc2fda822c1b43c9ebfa53c1fbecec7a1be9f2a39bd4d309dbcf1e001bc32fae8bb70ef82baf833a1ba194a24b92610a7b78edef5b70ce46fb6b0e437b6ab936ab6880cb7b6556e73b63e1031b630e7cfb4123f0cb3f635d4b2f6f34ab2f5c935b054c7e4b0272785b010bdbcaf940361aedb2019aca54734abf20523ab2f6fb0aabea202aa315f39a8dc15bda8ae6001a78c2139a78334f9a73b0f43a6ab782ea5c0f5b8a5b9f1cba5a3e883a2a70132a258ea28a247b094a1f7969da1c08a8ba16d7d05a165e903a087ad58a02cfc659fa6ef089e5677459bda8bfd9af868579aefa0599a84535f9994e5f3
  | 7, 5 => 0xeed49bbaedfc0225edaa0a49ed72b936ec748963ebfaa818eb24901cea9e0e39ea8b1052ea46d963e9e16bc6e97a8142e7dcdc9be7d4e61fe7acabb4e4b1a231e460dd4ae2fbe6bee254b33ae1ee4aaae14b1379dfe5d65bde6ea274dd200cf4dd07576ddcfd46b0dcc13a63dbc10d50db9bbb11db7d7db0db1338a5d9b37a97d9636244d94ef92cd8c429ccd7de099ed720f6f2d5ea04d9d28c2cbad25f440ad240d94ad24009e5d21ab676d14f491ed1233925d0d67f60cf25cfa8cdd549cdcc71f6d2cb4eee5eca6f0effc8b7575ec86cee37c869666fc80238f7c7ccd8a1c7a00fa9c764b373c720e6cbc6ae746ec5c1b846c5722a56c5451627c4793245
  | 7, 6 => 0xffd28b01ffc6ad6dffbe21e9fd5d6f50fc72b866fb8236e9fa4e21fbfa2b28f3f9dc209ff90987e2f886cc74f87c0534f715ba8ef68cd995f5b58256f46c2485f460ab38f3554e47f166306df051b6ccf04a31b4f01515d1efbb9e1def084851
  | 8, 0 => 0x416f4687415575114112dc84406280f640233f1b3f16798a3c0c633c3a5fe96c37a253e135976d0c34b0a7fc33f442a833f2621c33e75136338d783632116527316c405d2ee6632b2d6425a12c34a3f12a9d5e432a950ad32867bbc1280a41612342f58f22eca2291eae64c41e0782221d625d581cf90fc21bcc21c51b2f531819f35839195342a318a750cd17004fd61621da3814f566e3149f3611148bf6d114504219141ef265140be6441379cd9b11d01b431050b23c103832a40f74b3680e80bd940e417f3f0db4c1470d7fac5e0cceeee50b7b837008ef2cbd0793278c076a49b505495f9e03e47f3b023b2f120238056b01045c7a008213cc0046e71f
  | 8, 1 => 0x7ae6790d7a9692c7788a64f778166bf177ea4f6177d77bd1778056e9773e5d8b7545a4ee74ec57d07415e352725e3fe3723fed65721f221d719fd7cf70f3e5f970d44f526f8de9936cd88bfd6c9eb5a46c0f35376baab2a469371e0d68088229670c5de266ee380765c7801a6502caa063b6c3346373ede5630377976190b62a60fb2eb960658b22601d656c5f9b69385c547b085b010d7c5a4fd32e5a30029159ffe03c595b672e5950f1a658dd22bd58bb51985894d29f58808de4580f5fc257db691a5594c6a353f405c653dabe80517b26a44fcb43744f82b7604f66692a4ebd91194eac42e24c58b0ad4c45d5dd47ab52bb44f6d2e6448907254368387f
  | 8, 2 => 0xbf48148cbe833bb1be71a00ebe55b070bdd4b347bc98ec52b8f31f33b8777ed1b5b01a52b42bd361b3efe003b2be76c8aff810b7afaa3173af1db489ade15bcfad88bb71a97efeaaa83a5d7fa6b9760fa3292f8ca1eb070ea0a4390a9f161c089d93f85a9cd4a2cb9b13d1849a2d69a299158ad698d8ebcf9870660c9802775195df9cd994ca98ed94c3cbe1930dde61920856149201b64590a871e590034d1b8cb9acb98b31208a8b232f738a5dfa538a319f4789b8d58985544cfb84abef318454fbe983f8944c8339980b80f77de8805768527fab767c7f90ca977eeda17b7e54807f7dfe730f7d20d78e7ceecddf7c7bb2c47c05a95d7c03ef607b901c80
  | 8, 3 => 0xfd5bd256fd02ae43fca7b63bfc37445ffc00e577fb60cfe1fb0a1c8ffab4de0bfa379c3afa2d26f0f949de1cf9357504f927f70af76ff88df699840ff663edcbf606c43af566aea4f55cf908f4babccef12580fbf09f62d2f04f0c7dee85c37eedb29d47ecfa7975ec53250eeb1b118ee9763f82e8160beee5f1c72ae3e85e36e311e9b8e1531603de69b789dd84ae39dc6412d0dc2abc5cdb21a509daad9165d840fac4d7fc9dc4d76a8646d73a36a7d697600fd58cdd46d537e7d6d1b141b7d1ab700dd09d23cacffd0e34cf511c5ecb35c262c9657a82c8ab97f9c85a2fcbc81f031ec6b6a2edc4abe8d1c404dde1c3e7cb06c2738eeec054da1dbfa8576f
  | 8, 4 => 0xffdd117eff069d00
  | 9, 0 => 0xfc4a8ea8e49264a9d5db65ebcf043061c1d182e6b8bf67a7b7e8f329b1eed1ec9ed41d538c85317c757b427b51f7e0ff5152bc353cdf8b9a39d9d4113939be7b388dcca5347272a92e27fb1720ead852154374e0
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xfc68e360c52280247e9009dc3d90e90e0f6d9dd009d7f9710449ec38
  | 5, 0 => 0xe3e83fffdbd5b259daeabf82d6c20d94cfddc69dce755ca5cdf4a886cb36f9dec36a3eeebdf52730b0c85fb2b0c46609af9096b2af32baddaef680e0aa19336f9fcab2549b031048974990f595ed037890d43df58d9c578d8958f24882cd56927ea6778077de554c762b9d2b761f77a1711de25f6baee9876b0ee48868f3c41d65559bc55e76a6ad5e6380385b90fdf65b3d31725868c6dd55aa04d04ebb9e074985da7b48b7e8283bdc8030361c5cd03331a3592f1a4d262b96be58275c9c3d263ec5de24efac1722857b4a21e143312188cce21cdae8231b713bab197aaaa5122c9ec5105f3dbe0f3ccb770b647c9109afeb5d074dfe4506fb590c00bf019b
  | 5, 1 => 0xfe80af0afbc452c1fad57195fa46b92ef29044aaf1e9a77def9272c5ef084851eb446520
  | 6, 0 => 0x15c567e915b9eaca154bee761547b4cd1537a7f6132e3c7412d0be6a128d91f9128c0dee11e880ba10de0e6710c9b04c103832a410024edd100246f90fdcb01f0fb3f3310f7d1bd70f1100560e89db6e0e37d8350c6e82f20b0d1e8b0ab3b1ed0a0cf49609ce3e5909b9d541097321c10963c0ab092b108d08c1dac6087fccb50856c51108518c5907df87220793278c07718ca00759a1e20755def2071b9cac06fd0f69066a95f706382e6305dadba8059bdb060591190e054228aa04707746044fe02704484ff303d955ab0395b4300384cec5032da9dd023b2f120231415401ea3c6501a7c3ca0115538800d9414900d696bc003308d6002fb294002f3b76
  | 6, 1 => 0x317b613e315fb3f6312105af30d4aa8730baa82c30ba267730889ae32ee55e042ed88f012e840d252e35dee22e2e31bd2dcd277e2db4e4a32cefc2ce2c9a30cd2c3078972b360e6c2b2fac7f2ae675ec2aa1a6b82a58e37b2a2c55102a17a3aa2a0436d529d68cf829ad80a4298ca33c29809687297284242910a9952880d1072822048a277d98e827668588273b4c9926f87d7d255ccd1524e3e48a23c7cf4a23b42c992372a620236f3edd236587192305187722184eee220443632171a35320f8827e20bc92e11fdaf3731fbc45531f985cb41f472c6d1e8ae1521e2977b61dcc20dc1d71627e1a8e323a19ae387a18ab3b37181ae1a6181787c91672eec3
  | 6, 2 => 0x4c3792f34c1b3d744bb8c0e94b1ee5fc4a7bdef94958d8e948f12db0480a744e47ab52bb474516e746d936bb45f10b1e45ac4378459fc45d445372144452cf2a4443347843b23625431041ab4307cc8c42f119c742b5e9574286b39541e8862d419cd99e416f7f5d415d6d4640531edb404f825640204e693ff974f43ed7a2293e6bc9bc3e2180d93dae87e83cea13f13c1fecab3c0450143bf730a23bc9dfaf3b8d0d193ae21d393a5fe96c3a0a5ae239eeb92c39a21441395e2d793918aeba376e8f7836f07188364ab5c535dd6fc535c185f93551299b351aba2334463c563424895b33e76f7833c957b9331851ef32abbd7a32a836643277395c3215f6ac
  | 6, 3 => 0x69306be068b8c4de689ba0926811acca67467d4265d293c165053ef664f2cf966477792d645f1ebd644762bf63bfbf1a6244b3036221a39c61d6d26261a550e16140db3e60cbe2516083ad766012cd3d5e3017ae5d0f88b35d083f605c5b0bf15c5551cd5c122ee35bfda2a15bd83e675b02a2655aa893285a5a4dd15a28e75059c1d754599a24e659366fdb59246d7d58fd33d258e8caba58cf79b2588acf62584ad18a580e0be557eab8f057840d795756218056bd3659551332cf54c50164541d8d6b53dabe8050c21ff2505460774ff8ccfe4ff721a54f9d768c4e4219a44e01d7934df990ba4da2f5504d93f2f34d3cd2204ccd9c694cb44d4e4c8466e6
  | 6, 4 => 0x893c9bc3892ad4ee88c5dd418855092f8804b72686eaa77086621cca85cb980a8593e89b853c384d84fc2e8684f7311084e2c7f8845ee49d8454fbe98358bde982dddbb481e8482980c47e2f803efa0a80118d667f5128c67ebd50497e1b78947db2b8ea7d47d9d27cc0e8497bfc15c77bf1baad7b4b0f127b2025f579a5e302786311c477de9de477d77bd1778056e97726f37e76f8eb867486511b73f936e9738c18a672f509af72acaf5772748c7d71a8e27571200a1c7116096070dd139d70becb4d707334d27028dba16feb885a6f2235636ef4a7f16ef0ba306ee984856ec3e4b76e510f616e1c56186e106ead6dc6e8ab6cec14d26c0f35376b2a348d
  | 6, 5 => 0xa4a9b847a3f6967ba3cac21ca3c64d90a2d68857a2c209b1a28e8bc4a279e958a1de2f83a1c08a8ba10db367a0ff07c5a0af8fbfa0a675cca0645e619f94200e9efc9ef59eedd4a19edf11509ea33d299dbb5a719d9d5dde9d7e8fdd9d283ead9cdf25129c5fabae9c45412c9be585989bcdcc399b3bc5779af868579ab79b1c9aab04e29a9ab2659a98df539a842a9d9a61ffbc99e97e5d995a5bca98cbfdda9844c55c96cbccd996953350960bb53394f0314c94d95c269470e81c9452f342937b2ec5935a852d93407a80924f593590fd3e538f0d16378ec8fc928e6d70528de882068dde5c618c9c92158c495a648b5f8aa88afd46bc8a4b704f896ad107
  | 6, 6 => 0xbf8d6ae0bf80bb9bbf62d40bbea68f4fbe9e00c0bdf8a62fbd79c1e0bcd119e3bcc6f6d9bc95eecabc75837abc40e66cbc3bbd3abbe8caeeba91a1f8ba6981c9ba2c75a5ba0f6a85b9c24c8bb9b76950b9b05e39b9334845b7cbbc13b6e16509b6cbfb36b6763d0eb6257fc9b5e32490b5d86022b5b01a52b53805ddb50bb34cb432be59b38e1436b3645371b3204b00b2c861e8b2be76c8b28ff95cb1cdacc5af7b8d8aad6a203ead5c26cfad1f824eacc5aa16ac912a38ac62abebac2766abab9c8c53ab820b14ab7b936fab35387aaa0917aba9d2b529a9b9b72ca904d3cca8b1afc0a6b6b62aa639eea3a5df0a12a5c9fbe0a5b9a906a5545f76a4c17e52
  | 6, 7 => 0xdd7d3487dcf75041dc2a9482db92d51bdb739ad6db23fdd2da591ff7da03de3dd9e8f72dd9b37a97d9aaf254d9aabd8cd96d030cd911b28fd8b9540dd8b3edf8d897eadcd7ac3d46d747b990d746a6a5d733ac9fd697600fd6687711d6080b5fd5f0588ed5a34a37d4b45dafd358a5afd3323e64d11ad288d10ab987d0266b33cfabe6f2cfa054ddcf807b6dcf3005efce2a0af6ce0d363bcd68aa13cd55f1a4cc2265b6ca064463c94f74dbc9244a6dc91add4ac7faef08c7e30a52c781601bc702d29fc6b4c49dc5e2a7e1c577e7e1c44de86dc3cf3176c3abc85cc37cb5dcc370e918c329b4e2c14ec3cfc0637425c058e98ac02e1608bfbf04a6bfa62c5d
  | 6, 8 => 0xf5a033c5f59a9424f54b495ff518d134f4d196aaf47ece6ef4767f55f46e3b37f44f9076f44e18e3f340ffe4f325c768f32592a0f2fedb13f2900b35f26c3366f23cbc05f235c772f1075b6af0ddb18ef0a27cfdf02ff614f01515d1efdd316cef5c2f4def3ce9d4ef1e1f4bee5a63eeeda1f59ded925319ed37ad7decfcb3e9eccd6330ec8243c0ec66e431ec35a2ebeb6376f2eb4a8483eaa8b62ae926bc06e896eaffe873c908e855014ae71bc04ce6e93d8fe5d8c8a3e4603176e445e884e4090c8ee408519fe3587f8ee310ad5ee2fbe6bee2eeb386e21f2ad3e1ee34aadfec442edfa21c21df2f4684dec4a6cede4cf52ede114c87ddd8cb37ddc933c9
  | 6, 9 => 0xffb7d63ffef720fcfed38e5efe905f57fd52ea15fccbcb2cfca7b63bfc922595fc0c125cfbf297d4fb8236e9fb281b75fa71cf3efa4e21fbfa3399cff9edb4d4f9ec6481f98050eaf9671942f949de1cf9357504f7d97e11f7bc882bf7afb622f71c13a3f671c787f645cbe2f5e6417ff5e2fee7f5c1e1c3
  | 7, 0 => 0x5b5e262059437fd057e4243057c939805366d130532b3150519c08604f9e0db04d68c4704d0e40204a62012047dbe67047202e804628468046213a9043a422b042a0999041f36e7041bfdb9040e5ca103cdb3bd038e7d4d038261c4032af73b02d15a9002b4293c0293f7130293e55602883e7f027516820272cf9a0258310b0257f657025736bc023b2f120233197d02248983021df19a020f110601d50ac201cc245d01c0569e01a8f358018c1add015f4c730154ba2a0142a01c01420c4901361c540128956f011b2e9a011a9e7c01179dfa010db1e50101151300ffc1b100f8c1d300e948ea00d9fd7800c4bf4d008aaa9c006c31b70044e0cd001a5174
  | 7, 1 => 0xb7b83700b5cd2f80b3855170b28c9a70b1e17670af097a40ad48c120ad3b6fc0ac7ea470ac51be10aa8d89f0a9eeb910a84f76d0a71b9000a320d520a31937f0a08dd960a057bbf09fa2dc309f96c0a09e789c009e502f209bf90ec09b1f09d09ab27d409a1db5209a0486d09923aa5098c9b0c093d3a0d0910556d08ebeb6908c3dbf708c2c11108bb5e7e08b40010088f795f0885d2af0881a754087fccb508697d300843f17f0829006f079ca36f077283f4076e0d5307698e92074b5d1107486867070f36df06ebc43106c6014606c2c24006b96ee006a5a764069dfb940682591c067c1e650662bcf806541da206464200061acd0f05f4f6bf05d16000
  | 7, 2 => 0x10bea346106b9ded1057f90c1050b23c104452cf0fdf60620fc190ed0fbde9120fb7e3760f98ffb10f74b3680f71eef60f5dc6490f5d74390f5a63000f5011c70f227e320f0e20c90f0bf1a00ef2969a0eecb85a0ecffef90eca37970ea8c7150e9acb8a0e80bd940e75fb840e43a6a20e3652c90e2df5790e00e0d10de72cac0de116c00dd10ae20db54d5d0d9b85550d8be33f0d85dfb30d5e51360d5744290d2d4a230d2ae08d0d1b31660d0ee44e0ce3a1940cd0bf8e0cceeee50ccc914b0cc1086d0ca75c270c9088400c69e3850c433e1a0c2abc870c2924e70c1e1e630c17d9380c14031d0c1139b30c082de30bae6e060b89fde20b881d560b7d0c70
  | 7, 3 => 0x183284701808da5c18027f5117e87e4417dc49b7179c48df1796cb72178524cf17793c0e175095c1174ea8bb1737508817004fd616d8446416b38e8c1643fc681638495b1632fdc01621da381616300a16132d2315d13bfe15c567e915c280ac158447021568c524154374e01534abcd152170c714fc798b14f4850c14bbaaaf14b4c6a8141c0046141a1fba13f56fbb13e964e313cbdd4713c49a7213c02efd13baf3de13a2380a1372cc3f131eb4631316c4181310d67012eabd0012b56f1b12b0e1e212b0177b1276dc4b126851ed123adca1123745bd1208b9ed11f5b44011f5a4a611cefd1a11aa797a11a227a2117f952d116ac54211695f331109018d
  | 7, 4 => 0x1d7c1e091d73e0bc1d4ed50d1d29b8e81d19fa711d1900ae1cfc844b1cc26c1c1c9f5db51c883e611c7e4fee1c6e34571c5313d81c48b5b41c3ffaae1c2949581c1ec25f1c0ecc271c008ffe1bcb1e011bb8f74e1ba28b671b866e6e1b8030d91b4f4f561b1912391b184ba21afa74f51ae4227a1ad149021acca5451aaf525d1a99b3b01a8dbaae1a87a70a1a5d31831a5454481a4a58311a43d8481a30f85f1a0f3cc719e312b119c9276b19b9ac9d1997a34d197a020c19720283195cd0e0193e88851920441d190501c118f1983d18eb304b18c24ac518b7082118a897be189b623518984482187acf661872bd5d18729bef184e3ab71842b57a18331e97
  | 7, 5 => 0x21a2dbd221a11ebf219d2216219704252184d89c21827631217ed196217d32af2165b7142149abef214878cf214037e3213df3fd213a9a2221168d9e20eda15920ead85220e9b76120e7c09220e49d4220c7d82a20c055a720bb85a520ade57420ac6e8620a3efff209292792053c5d1204b7c9920462c19202ba8742018d0a81fea5fa31fe01a781fd8ff9e1fcf702f1fafd28b1f899b8d1f86c7e41f791b291f6f56521f410df51f2f438f1f2e66891f04d30f1ef36e101ec984b91ec8f0451eb4e75d1eb298461eb2179d1ea79a7d1e8f61481e7787911e4e94591e380f421e2b9d371e2b81f81df2f9b81dd634a01db509e61daa23771da88fbb1d81c81a
  | 7, 6 => 0x27a2986327928d5d278ed9b7277c3a412760feae2747122a2745f895271c9825271ad9002700b4c726fa33b226ca41d9264d9ef0263175e025eb9a4f25c7d51d25b89ca625a3f9fb258d00d9257206d925650424255afdcf25481d4c2536382b251e9084251a489f2511f6d224d6b7ba24b0c4c3249ea49f2498ec7b248959892472d4ab245e6b932459c9cf2436a224242af49b23f7ca1123ef806b23ebacbb23db911723b8a04d239384cb238ff61d238ab04e2334ab882323137a232127f622f7f93322eb69b322eb5c6022e9298222a9816f22a3bbcf229a8b4222760acb226d7d8d225d6d842253401022522214224913ec21e3414b21bcc22f21ae08b7
  | 7, 7 => 0x2d6550922d6425a12d5bb33d2d5aa1e22d375b9e2d14db0d2c9a07cd2c8a7e982c859eb52c79cfd82c6d937b2c50f7382c2992f32c234ae12bd3af932baa81232b9e69762b8dea7b2b8a005e2b87f1a32b87033b2b8685c12b7114252b7079ba2b4dd6642b1a89b62af860712acbbe702a9d5e432a8170472a7379542a6fe1172a6469432a4b6d182a06c5c129ff635929f9378229e9720629e4b49c29dde4ea29d43af4299fe568297b357a297358d4294b29b9294aee912937d70b29226b2b291b364b2910e1de28e0dbc828bbb68f287ed537287ea463287605fa2867bbc1280cbb7e27f394d827f25fc927d9411427d923fd27d3105927d0e13027ccac14
  | 7, 8 => 0x32d43486329723353291bf373269cf1032344f713232d0b931f4f8b531ea0dee31e58e6831d4871731c5bdcb31a2e442319b8e58319540ff3180e3403180aa8e31613ce931583b0a3128cf803127fb6c3104353d30e88a6930abc5703080456e3055364d304a52b430351bf830125e0230056fd62ff7b87a2ff301122fe194b72fb9c5c12fb8e6dc2fa94cc12f3534182f2416f22f0dbb5d2ee6632b2ed099662ed020992ec4ac752eb786172eb535be2ea80e0c2e92d4392e8fe5892e6cc0122e5a388b2e555da82e4bc83a2e27fb172e142d542e0f762f2df7f1ac2df336692df18bbf2def82fb2dea47f82de02b022dd8b74f2dd6cdb12d8519242d742d40
  | 7, 9 => 0x3816e78b38013c4b37fb465c37d1487337bddb6137b97ecf37b320a637734712375ae4773740730d372e9e203700cf7336f3b5e336ed612f36ddb69236813e75367f938a367bd8c9367bd5a13679bd5936199d8535fd5d1135f2780535ebe1d335d2698335b1d474358ebba1358b58c335697b0a35688f283564fadc350c99a434d410d634d0bea734d0471e34cc37d734a0c9e4349b5b08348fba6c3484fe043479248b347272a9345ab6b3344342de34201ad934046bfa34027c1e33f442a833f2621c33dafdaf33baa66333ae898633ad471233847d603363817b335fc523335720513352c755335176c4332f4e76332c539b32fffb6932ef2c1432ee0245
  | 7, 10 => 0x3d3e7ae03d144a673cf5d2973cea84683cdf8b9a3cdaa87a3cad51bc3cacf2c93c80415c3c5efc853c4f9fde3c4a06d03c40272c3c3a92e43c1f153c3c0670113be852a13bde60a43bdd90943b8ea10e3b79540f3b73f5293b6434a53b6129333b1b36393b15cef03b0736703af1186f3ae59ff53ae3513d3ae14be13ade25233ad501b53aca9e523abe24203aa231613a9ab39b3a9466083a93ad013a7ddccd3a7790cc3a6211a63a57c02f3a37ab113a351e7a3a3506ac3a177e1e39e7b2e639dde1c439d9d411399557dd3976f1273939be7b39267164392150333914cc8738d26c8a38af95bc38a753a0388dcca5388abe59387d5445384d475f3843e397
  | 7, 11 => 0x41c86f8641b873c841af1de74184f2454184606d415ad3ad41557511413bce024137778d41296865412902ca4120360c411585494112dc8440ec2fa640e8965140ccd947409e30a4409c622a409798c3408d48c04081ec12406c83d7406787f340609e85405b30f240531edb404db5034045230a4038267b400b89783fd328313fb464903fae72df3f9b587f3f85a3f43f7b96ec3f39b6de3f352b7e3f1cb0923ec7cbd73eac5b543e96e5213e7d958a3e42b90e3e3caa643e3940c33e361aca3e1979b33dfe63583df565d73defe9833dd43aa23dcb90463db7272e3da9a9343da14df23d9c24e03d9719433d7fa32f3d79b2953d5c11793d5885c43d4d6752
  | 7, 12 => 0x465c3e074656b5424614c9d9461415374608724445e5097645d70f9f45cbcc4c45c3a7e545bb241c45b30bca459c001b459b9c31458a3b9d45672f9445672824453191e045310aec451adb26450719f44501d84f44e2ab73448907254486c548446e4737446cba9b44607815445ec3a84445ba5f4435e4d1442f2d3f44158df943e71cf443c9771743c6b85443c42a2743be691143b050ca43a4f0714396461d438ff80c43885c5543884f2a437c67684368387f42e325d342d2dce442cea90842bbfc7d42af236b42ab416642939bb44291307a428cbdfe4283300542641b90424c4c20424790db422a361942277da042060b3c41dd848041d70fd741cbe2ff
  | 7, 13 => 0x4d00499b4caf83244c8304bd4c736a0b4c598a0c4c45d5dd4c29766b4c14d9b64c0f58644bf967764be677ad4be24e704bd052584b1168024b0f775a4b0b04444b09985b4afd72184aecb7414ad59c3c4ac9c6be4aa64d304a99a6ee4a89e42f4a6e048d4a5e344e4a591ae44a48dd994a459a1e4a37f1dc4a19660649ef59d849cb09b749aa65d44965ea20495edbab491de5eb49122ce248fd859148c74cea48bd04fe489e4bf8486f84c2486e3407486947de483b485248303fc7481782314803dde24803191947ffeab547f59b1f47f2a15e47ab52bb47a80364478772324736470a4734e4c84723a4cd47065a0546d19d8746bf85b846bce13c46b9b795
  | 7, 14 => 0x53a96e5f539fb70c538a4210537b357c537591185332c37b532c53f45326bada531e5a6353041d86530297df53026fbe52e1ffe252c344ae52ac70c7529562f8528320b6527900f9522c4e01521bf6f4520b636c51f7e0ff51f26f2f51ece33051e9bc5151dbb1db51c2c76b51aa14cb51a3bda151a0fc485152bc355150a10f511b1a4e5114fa3d5108d3275105a9805082696e503c8d6b4ffd359a4fcb43744fb5a7314f759f684f6d370b4f5fcdb84f5c6f504f1612234f13db7d4ea7f8da4ea1777b4e97d02b4e8955164e5bb0454e5293eb4e33ffa04e2fa15f4e145f7e4e0baec04e0b652d4ddfc3894d98e0874d7ed5da4d70dee74d41e1464d34f0af
  | 7, 15 => 0x58d5b13c58a5211e58a21563585ae0a95853a89a58375ac25821058b57fb7fc557edc73857b8698357a8148757a1c5ec5798e286576e5c135755dc7b572685d1571d806c571c230656fecba256b94ff456909b9a56653935566429665660cba15650c0c7564cd9c55610943455ea3bb955e2f94d55d9d19955d34aa255b4e83855a97065557fdd58556b744055556c7655515802553faee45532e5cf552fd42c552797555512cd76550d676254f8b56854d2646654b9e4ce54b0226254ac2bc2549b98b8549af0bf54876a9a546bbf6b5465838f5462412a545c20f55453909e545024f254217663541cc9585402c87254014b6b53f6659253dabe8053ae526f
  | 7, 16 => 0x5ec255e25ebb67595eb2743b5e9bff2f5e8a97ec5e7c3e1d5e6133595e4bc2695e42577d5e383eca5e358e3a5e1df9ad5e02a8865db7feea5d8c0e705d754deb5d5972e25d4e61a95d301c7e5d14e3b15d0f280c5cfefadd5cedb5ce5ceadeec5cea08355cd7c2225cbe27385caea0f85c4d3a2d5c4490c35c2414715c1b7e4a5beab7235be7b2ba5be597685be5380a5bda49ce5bb7da1e5ba815635ba50b2d5b9ed5895b8202005b66fd815b106d935aff2b105aee7ec95acb8e025abe50655ab183555aa38c625a4fd32e5a4927855a3002915a2e80475a2df81559ee1aa059b137c5599b18e35991e5e8598eb427597722ec594eb5f8592c1d5f58ef825f
  | 7, 17 => 0x64502de7644d32dc6414bb5563c926c8636deb84636d4a066345a16f633016ee632239b463001c7c62e8c7d862b8eaad62b50b52627c413c626d2d61626cf92d624771b0624685b76237933c621702b061d71c7261c75d4c61c75a8161c700d661bf121c61a9c79c61a2c38c619a03096190b62a617c0ceb617ac1ec616d99dc61611ebe6153c994614e90c3613982bf6134fac0611f3b8660e898d760d9bcc760d42fbf60c6b1c560a473b360a38f91609c40ea607f25f06068ee2e60658b2260253735601d656c600815a05fe50ff25fd3341a5fb888355fb623be5f9e22345f9c5ee75f941f8d5f8deb0a5f82aaba5f2845e75f1e56515f0c5a1e5f05d6b9
  | 7, 18 => 0x6b13e66e6ab65bef6ab5627e6aa1f2d76a9d43936a595ce56a47912c6a2118036a170a7d69e0932769d9e9cd69d6c02669c08372698f0750697308a86948634e69371e0d6926a0a468d3444d68ad254768a84e8768a770b8688b67e1687a5d57685b9dd46858917e68487f986807613867e0104067df3f5967bf741367a3e8d967990855675ddda86724af5766a94fe066a7feb7668dcc14665eed9066009b5065f997b665d976a065d6ab2a65d0427765cdf3eb6588dffb657c0a99656bcbf6656b10026551d3e46525ff03651bb9e965005aac64fa8d1164d9fbad64c5929564a168fe648a4c6e647e610c647cb9876469f7f464619bf4645f188d64507150
  | 7, 19 => 0x711ec6b670fc661870e7a6f77084f169705cf8a2703fb79d702b0ab9701e9c726fc3bb326fae515f6fa68c616f8de9936f8565986f82c8786f76404c6f5981c16f5099bd6f31e2476f1f106d6efde6bd6eedc6ab6ea1a15a6e90a3d06e904fff6e6ea3746e6e20646e6db4416e439b286e3e1b486e0e48506deef8e06ddb3d356dcb4ca36dc1aa0c6db0131d6d827dc56d7c08d96d7558136d6fb2026d62b2fa6d52ecea6d2c7b756ceeeb8d6ce96deb6cb474c66c882f616c82449b6c6e31e06c5c1e9c6c5107676c3291cc6c18682d6c03ff156bf0de4a6be60f586bdb3b496bcc73d46bb5284f6b8f52a56b80ecab6b57261c6b4aed116b49ae7b6b276371
  | 7, 20 => 0x785f4fbd78102505780da52d7806fd2277ef6cf777e6c66a77d77bd177ae2058778056e977475e6877355fd677136e2376c80472769c2df576648e657652ddef7650281a76386188761f784f76075a7775f3d12475de5ed475c5b7e3757c15b8757b427b7578844e7552424e753d9d237529b39475266ed375263a0b751c01a37509b92374f6ca96749cbb5a749c603674908b2373a7ace5738c18a673811ae5737894247368155573257ecf7323451d731a3e2b72fd6f2e72d4494a72cbac7672c7aa7c72bc4a0972aae5647297e21c728e0b7a725ddb5771ed38b371eca52d71e5d7cb71dd0a7b71c324dc71bb081a719344e4718c7896712fbed2712b256c
  | 7, 21 => 0x7c8fb23c7c8bee4e7c87d8097c84e8077c3804af7c31c9b67c23bad17c0c0b0b7bee520a7bc850357ba20e8c7b93ac0c7b8b82017b7d03097b6cb5947b67c0ad7b579f2b7b577d377b4336137b18e0577b1888567b04fb0d7afb7c6c7af2846f7ad7076c7ac1bb6f7abeeac67ab60d457aa039ff7a961fa07a8fc3f67a7d6efa7a6bd4a37a6763a37a61b19d7a5ee85d7a5527407a340f4e7a1e64a579ffde1579f1512579ee495e79da257c79d68eea79b24ba5798a69a5797f6a02796eafdc796b02587963f71a7963b203794a463b793d487478ffa55f78f5cbd378eed5bc78e0dac078d89090789823aa78890ba9787c16e47875f4d27874144678690360
  | 7, 22 => 0x82fe0bfa82c1e6bd82c0063182b4f54b82aa8fdd8299cd7f826247e08243a85e823378c781ee2c7a81cc2a8581a5574081a4b077815f482e814195f280e686d980c5607b80949afe80925990805b63238045059c800283407fd09ba97fcaf5987fb96ea97fab767c7fa033db7f9e533e7f998c157f90ca977f8bcac37f5391807f4aa3967f3d38ba7f01fa557efc88f07ee19b967ecb136b7eb5774a7e9f0a917e91b32b7e77dbba7e7017727e682b717e6028b67e49e99f7e2afdd57e1c67f67e15b55b7de427f97dc8341d7dbbb5f87db4c0717db407407d9d87477d7f0bff7d69b1297d5cc7cc7d4e3ecd7d3f3ed97d38eadc7cbec3257cb1879f7c9f3cff
  | 7, 23 => 0x892fc555892d8d81890ab94f890875eb88e0429088d6109988ceeab7889184d1888cf05e888709bf884d2ea1882fe4d787f7e19c87f609b987eaf21387e9eaa987e372c487e09e0787d3db4a87c3573f87b5429a878dcbf1878129aa87641fc0874550ec87338d5d872ae83187212a6e86ede72a86ba192b869e05b08693f035868594ac867b5adb86540f02864d1f7f862f49da85ffa2b885f0f8b185e46d0f85d8e69b85d7273b85d0845285b0e42d859b0a0385965b9b85948eae8587d9e08586ec2f85780f65856caf4f85544cfb8548a51484aeea27848ec28b84634f1d8448f02184160d5c83f1de8983e778cd83d6039583d30fb58350ed2a83400c4c
  | 7, 24 => 0x90231926901fce559006767c8ff8c4bd8ff1935c8fe080998fa448e18f768e7b8f752bf88f74b1fb8f3d8ca28f0203a28ef268f08edf9b238ecb14188e99cdcf8e92525d8e6718248e336ab88e1f01a08e0a903e8e028cb38ded55aa8de97d4b8de5585f8ddb50cd8dda25f98d738df78d50cd4f8d45d58c8d1a1a828cf798978cd8c9c38cc22aa28ca663368c9a3c978c85317c8c7a04ec8c2d04e58c200d098c1f48968bd99b108bc345098bb19d438b67eb1c8b2ea6cb8b232f738b1474218ab489f48a773d9d8a5432028a319f478a042a4089ed0fb089d100fc89d0627889bed6c789a0e89b8987a09589788510896f1d83895da1b2894af228893ddc55
  | 7, 25 => 0x9695e8a896936ab59691be4b9690bbf796851de69678f6d0965a48949643fb8f9625db1595fcd8ce95df9cd995ddeb9495d9392c95d8ad3895cf5db795276360950ceaab95061a77950489d79502e05c94f0314c94d015d394cc92f994caaeb994b610c194b3b8b294542814944d5a59944cf59e9448cecb943d6c4293dfc85693bd061093782940936b05f493637fb49356ab3a933ef80992fc4d7c92e634669284336c927a8aa192660d1992519f679245f3b39240b817923c18fe9230c23d922a4c8b921a91339217048f921003c591b15cd891968c2e917100a5912b4be890c7880790bbd74590b632b3904c612e9040c77e903f32ba903cea9c90339a7e
  | 7, 26 => 0x9cc332399cc0a9f09cac84219c92e1509c7cb4289c7b2b319c593d589c3c9f569c0e42949bbe73419ba9840a9b92fd639b911cd79b860bf19b7d86409b50f2079b437fdc9b3b89b69b27209e9b19a2a49b1379f29b11eefb9ad5db599ad5cd559acc0ae99ab0b0bc9a7e976f9a78d5209a6d42ff9a4ce21b9a2e88599a2d69a29997dc6a99971e03998d29c7996b8830994eac02993a42ea98fe7ecb98fde86998fd343798f4eaea98c226b6988b2fa9985cd32a985c70aa98559965984fa7e19841225b98274bf3980e57b6980de6ee97fbfdf497f2b0ce97ea955797b750f8978def7397590eee973e12a99724bbae9701ea0696cc1c6b96a6a962969d92ff
  | 7, 27 => 0xa36c5929a364979ca3292f8ca31b8e35a2e5d6d2a2d57237a2d2c116a2a96024a2a94d78a2a86295a2a0229fa2791861a23ffcf8a1fea427a1d6e96aa1d4f1bca1cebd18a1c2dc18a194381aa17be0bba1561f31a15515cda14dac68a0fb35bca0fb284ea0f8489aa0f0c7d4a0ba0d73a08c63d1a07c97bba078ffeba06070bda0494e39a048cab9a04153339fd0150d9fadce6f9f774fc09f5f5ee89f5cacfb9f4d7df09f2269149ef459dd9ef23c439eea33e79edfb8459ed58c039ed5739f9ed41d539ed185589ecb6db69eb1b4bb9e9961d59e98e7899e63c0919e4c5e279de1c3029dc3fd0e9dbdae739d83c81e9d750f4f9d283ead9d0991b99cfd31fb
  | 7, 28 => 0xa90e0142a8fda6a6a8f42fcca8e2ecbaa8d35597a8d0f3d9a8b682eca8b1973fa8ae3ecea8a662b6a88b78d3a84a72cca83e24b2a80a1254a7da7e2ea7d0f710a797f572a7610cbca6fb825da6f45582a6de608ba6c281f5a6ba08bea66ae6eca669bbdba6359b34a6126854a5f71d18a5f006fda5df0a12a5c0afa3a5946c5ca582555ca577a744a56402faa561f1dca5596a14a5545f76a521bf40a516824aa4e73d4ca4d83195a4bdf210a4bd4952a4aa289ca49f1796a49420eca4809d38a445cd1ba42cdaaca429b105a41e651ca417a909a413377da40f88a4a40d109ba3ed6193a3e59097a3e151f7a3d68f06a3bc4b50a3a7f6f7a3a5b1e3a377b9c1
  | 7, 29 => 0xaed6d24daec09a7faea2f83bae737f24ae60db45ae5f7f97ae556299ae51e011ae31a012ae2d9f88ae2d1b49ae1cfc77adedab5aadddeba3add0c521adc3a3dfadb8d037ad6d2f0aad31e69fad2e737dacce668fac982b46ac8d7fadac8a3453ac7e8256ac69b26eac67ebf0ac598ae6ac42d2c5ac3e15b9ac3c2466ac32370fac27c1e0ac15803dac0b6e84abcdda4aabcc673fabb03100ab9acc9fab8f26b8ab747039ab729a65ab4d6aa2ab37a270ab27a582ab08ebc2aae93be8aae1afd5aae0d857aad0809aaa98a20eaa50993eaa2c072baa1a357ba9d4e243a9bd5656a995c7d9a98d3820a984d326a9811645a96fa183a968413fa923826ba91d7743
  | 7, 30 => 0xb4899cc8b487cae2b47782d5b4536302b44d8447b40f9bbdb3fbf2cdb3f53ffbb3e49098b3c9f28db3c07796b37372f9b33b704cb335e41db32cdf0eb32537e8b31cb9ccb2dfd5abb2dedc73b2d3dd7cb2c31093b285a68fb27caea1b27a1f8ab272918bb247185db2434c9fb2425dd6b214ac9bb1f61a6fb1f2fb1bb1eed1ecb1b24590b1ab36b5b1665f02b15a3e27b14ac45cb121d001b11dafd4b10867edb10611ebb1007491b0faa720b0dbd112b090e761b072692eb05e5a3fb05578a7b03d008ab0380906b02df9aeaff810b7afe6703dafd9aeadafc6274daface793af9258feaf8711efaf7df278af4a0d76af37b5bbaf332f37af046afbaeeb0981
  | 7, 31 => 0xb919e15fb917d08eb8f1fb70b8f17ed8b8e5d8d5b8d4a664b8bf67a7b8b571b5b8a560e0b8a1e20bb89ae7abb8913e5fb88fd54fb88eabc6b88ae0cdb8831a24b87e425eb85048b3b841facab8275abbb8245b62b81385d2b804c222b7edbd88b7ed31d0b7e8f329b7e54c89b7c92192b7bdcafdb7af2d6bb7a5259ab77051efb769fe2fb757b192b72795a0b6b6ff2db6b2824bb6a98743b6a59122b6511daab6135168b5ffdb4eb5ff72c3b5b01a52b5a5c65cb59f6a6eb59d083cb56b7935b5651b66b562652db5468b57b5424c8eb52d08aeb51c605fb5189f96b50b219cb508f8ebb4ff54d8b4fa7555b4d39458b4c9829cb4c15fcbb4bd89e1b4b51984
  | 7, 32 => 0xbd4469d2bcfa474abcbb153dbcaf334fbc8076ecbc6daa7bbc592dfbbc5279fabc45a1b8bc38c737bc2e391dbc268b97bc24b6f4bc020913bbf4be6cbbef6e1fbbe49681bbdaef35bbd95101bbc03c10bbaef544bba768f7bba63012bb984937bb92ffdfbb79793bbb610a53bb4f5889bb208f05bb14b5f3bae9c792badcd94cbad54f03bac4a592bac460cfbaa366b3ba88c375ba79dcccba76c2d0ba5b83ddba4c41cbba269edbba16d276ba01140ab9f6140ab9ef58b8b9ed2f65b9eaaab4b9e71607b9d54e0bb9c75718b997f0fdb9772ba6b9709f9db94a6e34b94723adb93efce8b936bd55b933d3ddb93153f5b9307575b92b8342b92736f6b923ad93
  | 7, 33 => 0xc2733229c23fa358c23e4c57c227f392c2263dfac204c978c1ee8de9c1d35e3ac1d182e6c1cebd4cc1965639c19443b8c180da29c17debc3c16982abc12647a8c10bfabcc0ee8b07c0ed949bc0e8554bc0d84994c0b63f2bc0b20827c0a0105ec039d04ac038351bc02e61c6c01fc59dc018e0d8c013fa16c011ceaabff96350bfe261d4bfdd54f0bfc33d6abfaeaed7bfa8576fbfa1959cbf9fb510bf6adc11bf1a848cbf1844f1bf0f4170bef525a8bef27c58beeabb5cbecd91b6bebba075bea4f430be9e00c0be9a395dbe917527be8296b9be681f3bbe5b8da8be364229be1e59a4be1b2ffdbe135a23be12a902bddb71dabdbad392bd9d7de1bd5e3df5
  | 7, 34 => 0xc6e14902c6c321e4c6c1715cc6b6a2edc6b29aeac6aa06a8c6a94891c6a51fe6c678d958c65fa840c64dfafec62e748cc625cd22c61fa833c61984c8c61896e8c60d3c60c5fbf0b1c5f81a96c5bb8095c5a131b2c59322f3c587f044c5872705c5793012c573872cc5485881c5473c53c538b4f6c51c52f1c4fe6a90c4fd841dc4f8bc0fc4e997e3c4e7116fc4dbc3e2c4d91a7cc4d2574fc4adb45ec498b9edc45f699fc4552a46c43b1f99c42e5ec8c42d28a6c415aaf8c4127cc1c3e7cb06c39d8109c3960816c3885ea8c37d658ac376521ec373f89dc36e04b6c35c4d30c3342998c33053c8c314c0d5c312cc0cc2d097eac2cd7026c2821e41c27a6b5c
  | 7, 35 => 0xcdd9ca2bcda57f1dcd9e00d8cd7b1a29cd74a52ecd4f1fd7cd222494cd1b9846cd185292cd060448ccf6ddbdcc8f09ddcc8be1b3cc748c2dcc6fd463cc6522cdcc5b6b4bcc33dccecc26dc14cc1b5d36cbb31493cb98cd0ccb72a5c0cb57ddfacb4b44d2cb2739d9cb10e7f7cadaa0a6ca88cfa9ca6f3cb9ca63e826ca59675bca36f72ec9f0b267c9e19a13c9d5ff25c9be702fc9b913cac99dfd20c96b5be2c9657a82c96436dcc943c7e4c92f70e5c92bc8afc8e5c863c8d6ae13c8b87687c8b21977c8ab97f9c88cde8ec86d5366c8453473c83978e0c80ead54c809945fc80445ddc7e4c7b7c7d6890cc7bc2027c75eae02c74813aec73aaaa7c72d905c
  | 7, 36 => 0xd3941f38d3685643d35e29d3d3515301d335b888d3229ffed2f78d71d2e37a68d2c8b3a3d279f976d277c3a2d267bc40d2676a31d255e323d248ed6cd226baa8d20504cad20382d2d1c06130d1763c27d1693c48d125fd31d1251838d0df9956d0d80ec5d0d5d8c8d0cbceb1d0cb303ed0bdb244d0aa3c19d076ca1bd0611855d057e8b4d0414ddfd03eeacbd03df177d02f3625d008f837cfcdac82cfc73533cfbcb103cfb5d374cfa4e19dcf5cf82dcf587df3cf55d13bcf497608cf2e8a4dcf25d197cf16dbc4cf043061cef3967bcece43d4ceb35171ce85bc01ce79413ace5e6eacce4ad035ce411fdace3a87b3ce2f3f49ce2a0af6ce01a87acdf9a905
  | 7, 37 => 0xd8dc3a54d8d75822d8af80f0d8a8a0b3d8967328d886799ed871323ad85e8ec0d80fc68ad7fc9dc4d7f75df7d7e886ccd7b3785ad7a026acd79f52c8d760c81ad752b38ed7502641d743b827d73ba557d72ca44ed726f30fd6c141add68bab69d64f8305d601f5cfd600965fd5e87f8fd5e5ee42d5e40db6d5db65ebd5d8fcd0d5d05dd2d5cfc34ad5c79e67d57901dfd5612559d5414821d53e0a71d53dd31cd533734ed531ad6fd52e9831d51d34dcd508bacdd4f18d90d4dae212d4c8cc0fd4c0f966d4b45dafd4b02145d498697dd484ff45d47d1f46d47746b8d421f110d40d7b0dd3e049e2d3d1daf9d3d139b4d3d12d70d3b65625d3adeff2d39faae0
  | 7, 38 => 0xdeaf1bccdea158dbde785931de69b789de534906de49910ede3de148de21ec16de1a2767ddf66cc5ddea9e3edde76d57dde2f0c7ddbf3ea0dda533f3dd973d00dd854292dd838ff4dd7bb30add2a6be1dd287998dd1a19d6dd000f29dcf21836dccf73d9dcb97b86dcabbe5edc94df57dc8c8c36dc563aeddc519506dc47d3c7dc459c9fdc3c6363dc2abc5cdbaddb42db828de6db5129b0db437236db28d332dafaa517dacb2afedab91dd3daad9165da918f56da64b752da614f03da31143fda2b003bd9fecd6bd9f0d388d9eb06c0d9d8c495d9d0ea4cd9cdc0a5d9923129d981be57d975f183d95d32a2d959898fd94fb4a8d9021cedd8ff435cd8dcb922
  | 7, 39 => 0xe3c8cc15e3c55cade3abe3a5e3a1bae8e383fce1e37cfa93e3743037e37224fce3679962e360f221e35dbccbe35922e4e34720abe3113eaae310747ae30bfec1e304881ee2ef39a9e2ef1cbce2bd4759e2b4d9d9e2aec9d7e29814c1e262ecb0e25fc309e25b726de2354d82e215aa84e205f83ae203f820e1f38530e18f7b46e157723de1430925e11ec074e117310fe0de4b2be0d5762ae0d10167e08afb25e030bf19e0252178e006b017e004cf1cdfcb211bdfbf505ddf88909edf881174df83d4d1df76368cdf6f46a1df662ed3df608cb9df421012df2e5a9edf28e2c6df1f11a4def346c5deeda936deddbf48ded0f130dec81e43dec6193ddeb16d23
  | 7, 40 => 0xe916ea5be9004403e8feffc1e8fb0db7e8ecd4bce8c44b1ce8c15cd3e8a61708e8805c06e8698157e855f450e848c255e8470bc5e805f7eae804a5ace7f8a7d2e7e66d76e7d4cb94e7cdeddee7bae52ae7b020a1e7aae1b6e7978be7e77207b8e7653356e75ccf32e7477251e746edfde73a5ec4e72f8552e70d12dfe70a6ea2e6e87e80e6e6716ee69eb9bbe680c9e6e68088d5e67ab2bfe6641754e66165ece65fc628e62b225ae61678cee60ea079e602a5fde5f33b3ae5eb8390e5d8c8a3e594b457e57dfb2ce559e419e535ef37e5130222e4ffbc24e4ff6cd9e4b54a5ce4ad40eee49264a9e48419c9e45de0e6e44ae653e42d6859e3f974bde3d81501
  | 7, 41 => 0xefa0bbadef9c7106ef897ed9ef8429c6ef281c1feed34be4eed0b7eeeeca2755eea87b32eea0a1f4ee960b10ee378177ee29f0eaee25ce58ee1cf646edcdaa5dedb91fe0ed8e5ed8ed83200ded644c55ed5813cbed3b41caecf84eb2ecf6ac83ecf307b6eccad0e1ecb02e4eec9a814aec961d00ec92da4aec79ea45ec619c6fec617588ec56170aec4fcfcbec388732ec300be1ec04f6efec00b598ebf33416ebc895efeba3410eeb783921eb559068eb0f88d5eb0ebcaaeac98dbdeaa605e2ea8a0300ea5c8ed3ea4ee0faea48c333ea1adf1cea11b4fce9ec327ae9c5e798e99cfe55e99b6a4ce987ccb2e9771bd0e9763f82e9475033e943f9a4e931e6d7
  | 7, 42 => 0xf6441ffef64313fef63b8d95f6365380f5e1f387f5df8decf5cc6a1af5c1e1c3f5c179bcf5b73877f5b6cca0f598b56cf5517bc6f516c4e6f50cc7bcf4ef4994f4bee0c2f49d24d2f492d11cf479c2e1f47045eaf449880ff4412351f40950dbf3df8c66f3cb98b0f3a18b39f36cd23ef366067af36248e1f34e0f4cf34dcf26f2c1ea2ef2ae52d9f2859af5f2658af6f2594b6bf21ad4f3f2143535f1f6d3a1f1e553c4f1d1e2bff1d05a02f1bcef0ef198a6b0f191ebe5f1579044f1237e50f10bb1f8f0eef721f0c1ff70f0bd8e4bf0786fdaf065cf0df06555eef05ff042f023c18ff009e937efe5197aefd76d3aefd58caeefca7bc8efbadd25efb6a2d1
  | 7, 43 => 0xfbea22b5fbaf6f80fb9e52a6fb83ccc1fb81e55cfb6909befb5ecf10fb56270efb4a053dfb48f135fb34881dfb2ae354faf35239facae7cafacadc56faa24f5dfa43b801fa31cc7cfa0dcea7fa00c6cdf9fa30f1f9edf76cf9e53ce0f9c80ca0f9b10c63f9afb849f995f0f7f9945c23f98e17f8f96331a9f9357504f927f70af90de721f90c7bc3f8dbcb1df8ba415bf89bb5b4f85a25f9f7fc5207f7f98a9ff7ee5fd0f7d692d8f7a207d6f78e2c79f78c69eaf768fd4df766486bf752ef7bf7405eb0f74028f2f739b7a1f7280d74f72385faf71c5d18f6ec90b8f6df16f7f6cb9ebcf6ba54ecf6accfe8f6910a42f663edcbf658d84bf649b3bbf64997d6
  | 7, 44 => 0xfffd76fbffea9ed2ff7d7b11ff4b6311ff08b58afed62262fec5b4ccfea6c954fe620a05fe57af89fe4d87ecfe2dd190fe17943afdd6aca8fdb0a701fd7e5794fd5bd256fd527119fd389fa3fd20cd60fd046c4dfd02ae43fd007859fcf60716fcecfa10fcda3283fccdc429fcbd7447fcac2cd5fc9b8a4bfc8b42a2fc7f5aabfc76d98afc4f595bfc4a8ea8fc417ec8fc286f90fc21ae2bfc140678fbf297d4
  | 8, 0 => 0xa643ae40a3be3dd0a08a04309fa9e2a09ebdb2b092fa0fc092b8f9c091d9dc208f86c73087a92bd0872c606084ac7d9082ff145079868f0078d0bbc07710613075fa7be06b6973e068f62ed0672d80e066a8eaf06533510064642000617e63905e9753405e0a7e505bdf18305bdb6510577d0a3053e39f605139941050a336704cbdecd04bf360b049d6dc804904645043f37c40414db550413f7c603fcdae903eb217b033be0eb032b33c202f66af402883e7f02545a12020de1b801b0605f01a337ca0189e042016dcc220158bbbb014df15e011295f000ebb82900c1da4c00bc760100b084d1004058890037ac000018dd2c00173af1001054b40002033f
  | 8, 1 => 0x16358f38158359ff15801061154661ab14b9c6cf149a304714556bda1420dcfa13e3525113b047101386f6e31385e28b131c22af1310d67013104e3e12db873b12a84d06127c0d19125bef451211f22111d1d88811b5f32611a2a764116f8f4b11448ad511137f0210cf79b5109f26fb1088a754107e852410409b26102387df100581e10fee6a6f0fbb5b380ef2c3240e92f28b0e73140f0e4fb8b50e43a6a20e24d1280de931140ddb0b910d77857f0d6516340d5cb0470d35e6c70d2c34290cffca580cfa1c960ce3a1940cd260b50cc041780c5fb4c20c5049be0c3e92340c082de30bd7b74b0bb3c2ec0ba1486e0b2993850afc23a40ad60ace0a64cf17
  | 8, 2 => 0x2147529c213df3fd211dff0c20e9b76120e1de6220b115b5209b60c6208ecb16205e2262203da2e6201dca421f87ade41f4f14e61eb12ddc1e9935611e8d7e0b1e35f3271e342a0d1e32c8bd1e083b981dfe10121dd1d4761dcbe20e1d90ce5d1d7eef7d1d2354dc1d0dc18d1d0749381d068fc41cf87dfd1cd92ebb1c8006ca1c25709f1bc10fb61bbb5a841bba68451b4f4f561b3864871b2a1b441b184ba21adf64641ac888a61a68275a1a5d18151a2beea61a0191af198d8ca71986c9dc19678fbd19617c1918d5444418b58a431884d9661866b64a1822065417e28e5a1792595d176cee151757bc72174287f917419b011722cc2d16e6f00316631043
  | 8, 3 => 0x2afe8f892af6f96c2ab77d3a2a60d84a2a2be57a29d4001429b4e67429a4c269299086d8298d9c392971b80429703da1295570fc291416d328ed15c028e8776f28b524ff28aa56f7284791a4283fedc42813a7c127c86ce027928d5d27738537275e4f8b27500a6a271e46cd2625bb48260a344226090c9525f302ce25b927b025998c78252a7312251dd74624ed1fbb24e1973524bd5bfd24a90a002478b27c2471a8ce244f85382440c928242c3cd824188f4423f3ea9723d7257f23c969c6237910ba237879ae235b4fbf231d76192300b10122fca62922e9eb6b22cc87d8228e34cd2209d19c21e7683221d7fc3b21cbe98421c9c502216ebe182163d27c
  | 8, 4 => 0x39f6b4383976f1273960505638e726bc38e097ae388dcca53878c85f384527ab3827ee0d37d8cd5637b3d72f37526d9b3751041d372c3fc836a2eb1c367185c235f247c43504ed1c34d0a83334a00cf733fc92fb33fa85f133bda9ef336008be335fc523333e00b932f9421c32e1bc85328b6f77322c9c64321f9e9d31e092cf31d5c51331b3a4e731a832a4319a6640317a79d331695f9d31608b22315e6d0d314651d031068c8b30fae6fb30270e302fc44b4a2f9ab8592f24a9ea2e9f1a022e76dd162e61ab732d7eb65f2d61a0772d0605d62cfe8baa2ce940be2ce5cc8a2c91b97a2c89ff622c6534b12bb00e802b8df1b82b4031802b3a2f9d2b00ede0
  | 8, 5 => 0x4279d60441d2ba7241b954a341a420be41934a81418ae39e416b837c410fe8db410dc2ff41040b2840f323c340cc40d240c863e540c5c8ed40b0974a408cc3d14070ae34406c6b6f405819523fc26b603f1d96c23f15bd663ede9eb33ed8eb393ed789053eb2da7b3e9dade73e7b4a083e3f71853e3f48e83e3944cd3daf50223d7a20a63d70ba303d5885c43d1b38973cb865853cab3b713c8c6c9d3c7b23013c3cbf563c369c323c2676863c184fef3c1289173be6f4f23bd8e72a3bcf312b3b9177683b8ce6063b871b053b7d958c3b6c5e193b38d1943b15cef03acd28b63ab3211d3a944df23a8cdfbe3a50f01e3a38b3513a2fa8e23a1bee393a057520
  | 8, 6 => 0x51f39fd2519ed554516c82995111f170502359955022823a4fc6e7994faa22814f82f0914ee2bc574e476e524da98e344da8f4434d8f19884d5761904d10fdb54cd27fc54c8dec6b4c6f1d974c58ec8d4c311f644b9c8d104b1832bd4b11b40a4a8961ff4a76d9e44a4f86e149e94c6949af714b496bcee6493d5a9349037f754900857748bed9b248b221a548a9effc48a138c248939e9148685c0e4827d8a54804d5fc47e94ede4798003a4747e3be473acf72472e7e7746d85e8846332378462e98eb4613e4c745f771e2452200974510a4ff44e8257944a9d8474493f36c43df43f54396e01d437bd12c435d0258431eface42e6806942a55cae42868dda
  | 8, 7 => 0x5fb9fdae5fab27c35fa4d81e5f941f8d5f7d64a05edbf8195ed1f0945ed172ca5ebb67595eb2743b5d918e7d5d88d69c5c611eb75c31bbaa5bfde45e5bcd77f65b9baf7d5aff28a95ab747e55ab618ce5ab113415aa291025a9be19e5a5e36e45a583a115a53c1d35a376bf659da9ec359c56d2059c5270a59c22dac59c099e659a1cb12591d08e258c4358d58c343a4587d84c25844edd057edc10f57e926fa5760eeba5704611556bb0f8256661e475633740755fee27c55a3001955753779555a86205539458554d6727354d0b2f854b93f23549420bb546ba13c543b020354314da953f6f41853e07d8653cb4be35351cf4e533f63ac528dd2c452335a2e
  | 8, 8 => 0x6bddf6566b98395b6b8e49d56b67fcb86b57cced6b122f7b6ae8ba686ae3be766ae257ff6ac4f2876a8dd1136a8d91556a81586f69edbb7d6941c9a767daac3967c29c5a678dbf05677f119867624c8067082afa66c6fe0366a25c4a66a025b86669df0d656c8a7c6560d87f65266fab652528ee64b99d7b648737326462b50a646224386454f08e644bc561641aecb66419f899641118f56410b2bd6409dedf63edbcfd63e9496363c32e8063adfcdd638bafba6332ef67632331bf630997f962a76eed626d93cf6264b51e624a976862024a2361d650cc61d1a33761c86f056188b8df617824c86131a82e610512206097cf70607c86716079009c601d7a36
  | 8, 9 => 0x7a467e047a22df9379c4b23d797bf14578f424d378dbb97978bca7017859d3ef784884eb783b872477cd118577b7dfe27796625a777c8f86777a55947777b77177623a5776c3ecaf7669d88d75e033d1751961a774a292397492c59d7469e82c744c5cc7743f0c2773dc2e1473cc1dbb73789424736fb840736897a972b0652f72a9ad4172903af67268cf1671fa139a71925a98718778207179741c715c1a07713dd40870f5dbfb70e0aa586fb87c676f4ece2e6f2fff5a6f2c5a3f6f1918b96f08fe476e0f76f86e0c18906dd1fc7e6db70c7b6d93889c6d743f776d6e766c6d6bf2f16d29fdc26d257f696cfcf5106cacef1a6c89e82c6c2e5f6b6c078e11
  | 8, 10 => 0x86aff2b386841043866edea0865afeb9862ad06985f0f54b85b5c98c85af0ce385480ab08514c83384fd79cf84cf08ca84a2e5e68497328f848ab93c844c6c59842f0dc18427055183a7478f834016be82abde0182a0e4678206b93781a8ce8d819c95a78193b2e781893f64817e227c816f34b781613dc480f3754e80d3927180cf09a48077f7d0805b32b880494b6a801d00d07efbdaf17e5b863b7e584fb77e2ce4147dbb70a57db4ad787dac4b4b7d51b0c97d5127667d458f287d10b4f17d0f7ecf7cf59f2c7ce5377a7ce22f9b7ccece6f7cbc0efb7ca5bef37b8c35067b8a58867b7aea557b55b4627b493b557b1cf2827af43a037ad3bdb17aa6ecf2
  | 8, 11 => 0x9309a8f89276b2049274875292575625923cdc0f92168f8a91be907d9161bb3c915b0a6b91341b449105428e90a9c777906cd1d1905522e19035213a903509b78ffb37228ff8c4bd8fc696028f84cd5a8f7eae638f63c2f08f46e4898e8444958e5b58088e3a1e4c8e0f950e8da4a0398da34f8f8c91e9898c7af5e38c1f5b428c02962a8be55dee8bdcf9e08b0ee9708b0ddf498ae75af38aafdb068a83d4e18a225a3f8a05908d89848d26893a5f558912d88688e3b4d688ad97d088abe5ba88a77826889f072c8889930d888972e98873cb3188553b9e8811fef18810e0768807629087c8487287669892875b70ba8706f82d86fb144f86e8295986e1b174
  | 8, 12 => 0x9f9478ea9f8a30819f3a0d589f19213d9eff3b5c9e8430329e73fc739e3c3a429e3bcc189e27089f9e0f73929d666ff29d5b89a39d43c23b9d40370f9d34bf6a9cfae44c9c8e39ce9c76cc119c4f5c8e9c2d8d1f9c112d649bbee8a09b99ca9f9b9120009b4e3c859b42428999fc660d99f9873899c0a15499b818a899673e20995c7e07993fb8ef990ccead98e7254598d9eac29838f0c69810b0c797fa38e19793c34c975135ef97383e08972ac9ef97188d8f96e546a696c870f996a5c51296799329960fd34d95d46e5f95d4333995c6b5d2956fbdb7956aae8395341da394fcd59894f7792d94882bcd944f7e299425c85f93c2b97093b962639322a3da
  | 8, 13 => 0xa9100cf8a9015c32a8ec3f60a8cb6c2ca8667fefa7f74972a7ed4b39a7cfcdd5a7a4a166a78fea8da7412e11a740fcbaa720db70a71401f5a6efef84a6aacc1fa69e6a00a699eb9ba69993e6a670b501a62f3f7da5def07ca57cd773a569f1a2a55cca38a50e5701a4f191e9a4c9dc0ca4b08e36a46e416ba4517c53a41dea36a3c24f95a3a58a7da36c5929a315ebbba2fe22daa2f89961a2a63d0ca22a26a8a227ae5ca219cce5a2197813a21581d9a1f99f92a1f94084a1b2aec7a1788ecca0f68528a0d87936a0d3306ca0ccfbc8a0c58514a0bf54d2a0758f3ba02c8760a020604aa0120929a002903a9fffde659ff6874a9fe10f919fb5a3069fa6f599
  | 8, 14 => 0xb8f176f0b8e4649cb8c595c8b8472d5db82db93ab7ca3328b7b85af0b7ae280bb735207ab71feed7b711c482b68033b8b6032389b5f3f617b5d464eeb5bfb504b54842c6b5303672b4cd6360b47e50d6b476c6dbb4412539b3ede505b2f89cb5b2f024d0b2c8d7a1b1eed1ecb183e53fb0dea830b0d076d1b0a205ccb079e8efb06ec013b035bc26afae15abaf83ab41af74ec45af49d023af2bedffaee2f3eeae9922c9ae78da55adf24027ad7f7afbad712125ad4d1b5dacc67250acb235f3aca85e22ac103e19ac08488cac06c499abe0c65eaba741d7ab887303ab5c56b6ab4651e4ab3ba194aab81ef7aaa63c4eaa2d017ca9fa4a78a9e68176a9df1707
  | 8, 15 => 0xc3645ed2c34a362ac335e159c32b6756c31187b3c2dc83ecc2c75249c2bf3a08c2bcb9dbc29e5fdac29c82b9c26484bcc25cb579c1965639c149ce2ac12647a8c0efa638c0e63171c089b454c03029d0c02b4a30c02a8012c01a211ebfe5cb00bfd55b2dbfb33fd6bf90143abf2edc2ebf100d5abeed4ca9bee42264bed9bcd6bed74ce8bea81983be0d633fbde8fa0cbd87fe90bd4469d2bd392e7ebd2c63efbd0f9ed7bce2d9c6bc873f25bc6a7a0dbc281fe3bc00cc2dbbe79520bb9df91bbb477f8abb354a2ebb2a57afbacfcfa2bac8c868bac7849dbabe7ac0ba9b8db4b9fcf4a5b9e80642b9b91e99b9969bbab99334c9b990c0b4b942eb94b92736f6
  | 8, 16 => 0xd128a8add1269f72d10c1cedd106e3a6d103437ad0de2fded0c31960d07e75c4d019a6b1d004750ecf881a55cf7084efcf6427dacf3ad4e5cf043061ceecdc4fced11fdccec360adce2cc8fdce234b17cd9e00d8cd775941cc9ff8cacc9ae539cc8d94e3cc464840cc4006becb926da4caa1a423c9fd13e2c99bcf93c96ef595c95bff45c9351a77c8988117c888a0d0c85ea5f9c7dbda26c7cc73b7c7b25522c79bf51fc78b1d3ec77d264bc74d3fa8c7104ba2c7027fbac6c56eabc6800fbec517c378c512e76cc4f802ddc4eb4ad0c4c66b10c4ba2247c4b0145ac4963d96c47e9c4fc4776ec2c448e690c4214646c3f62800c3d7592cc3d095ffc373f89d
  | 8, 17 => 0xdc957bb0dc724c46dc6a7cd2dc480f84dc0f25badbf056e6dbd8b98fdbcb7fabdbb64e08dbaddc7bdb52d591db34783ddb2b6a15db163872da943fc1da905ee0da7f783fda6a469cda41b0e6d9dea1f7d9cab7a8d9a671bad93e8c61d91cca71d8f342b7d8b9f75fd8929a8bd84e36bed8327811d7da7904d7a911f4d7a0ffbbd752b38ed6ce7d0ed68c79a0d6641e43d6622fb0d65cc860d64eeca0d61f7effd5fb56d7d5efb305d5b97e78d53dd31cd511b8b5d477408fd44210b9d405a20ed3e049e2d3a2db53d3833d98d3607d44d32d3fffd28110d4d279f976d2781cf6d24735b6d24594e7d2244704d1e2c1d5d17670d6d175a1a3d1706509d154f218
  | 8, 18 => 0xe79cd046e7978be7e7752a62e770f61de74121dae70ad7efe6e7c04ee6e16d9be6ca4e6ce6be2f5ae69177c2e68af3d9e68949dbe66e16dbe65118bbe63c48d1e5ccaf69e57c90a2e53efb9de4de89a6e4dc7b0ce4bda4a7e46a47cce45de0e6e45822c9e4435d46e4308936e4302c8de355cf7de348632de3016284e2ec0fa1e2d24b33e2b1ea10e2a2ceeee24bfa0be1bce15be1adf2dee1a00835e1818708e17e6240e16a250ce10b600ce0c0605de0bec56ce0afc56be0a62c1ce0930053e084ee8ce0152f3adfdc89dbdfb3be4fdf79e331df030dccded13734de545d02de2c994edda5b298dd778287dd19fd36dd17c87bdce45980dcce02e4dcb44a84
  | 8, 19 => 0xf470f737f4260e40f423ec37f410ce99f40d7125f40563c6f3e98c99f3e69ccbf3d45af6f39b6382f3833b80f34467cff32f362cf2e325eaf2857fe8f269c5e7f2373414f1fcaee5f191ebe5f1578a1bf08585f2f0559d3beff21729efd60c0cef10c195eece37fceeb4bfacee1bda18edfdd747eda1c168ed83200ded71a877ed28ea7aecdd5995ecd9301aec723957ec5cb156ec0f9158ebf55d91ebd223c1eb391cdaeb2631ebeb13f301ea88a74fea6ea30aea43cb30ea3d7e83ea3a9133ea0b25a9e9e891b9e9a79f97e97364a9e91ee5f9e8f4b42be8bb30b8e89cf02be882482be87f90a4e8696b27e849cc8ce815290be7d3c92fe7d16286e7b2ef8f
  | 8, 20 => 0xff10122aff08b58afec75f9ffe6c91c6fe49a1c1fdf1af4ffda2f005fd9a9d90fd510901fd4119d1fcf578c6fcd759f5fca68050fc6aa553fc4a8ea8fc375eecfc1f0c10fbd1983afbb4247afbb0ff31fb9e52a6fb974956fb8b5289fb7386a3fb3d9e85faeb5780face7c7bfa660d3ffa64f7c5f9f8dd78f97eb853f976364bf90c7bc3f8c2b62cf8bd02b2f880938cf85f301af8154f0df7cf02a4f7b9b46cf79cef54f78edd8df789038af6efe800f6cffd84f688f309f6708416f65c08bef6434438f63adbedf5f6a090f5c1e1c3f5bcfea3f57eb712f56b327ef5597891f547d686f541f297f521ac97f51ce90df5081779f4bf6639f4b962fbf49da91f
  | 8, 21 => 0xffb82d63ff8bf32eff823013ff53bb8dff29201c
  | 9, 0 => 0xfd8c2e70f9034649f8a07337f7c0f4dcf5c1e1c3e6e8fb92e0009cf6ddcf75e4d5e99f61cd579cfdc8e7d80ac1fff3ebbdf5ef6ab81f6c9eb1a50c55b1418643af6b4932a85a4709a1649e5497b38d5d979e5bba95c6afa98aab6e5f807e4b48805f7c747c18378277cfa2d268906bd4672e5f966151ff5460f664b360d99f9b5d609c7e51bc40eb4faac722448f85d842e322013a4393ed29120b7428166d1d2675dec51c0587e806716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1905148132060102800c4106a219240c00310418006208362101204
  | 5, 0 => 0x18820c00420418006208341504206c420240800300414004208362101204c610a40400304412982090364085203a498040b90104803108090252105206c6082402003044110a42101d40c02050018820d8c1048040000000800c4106a010a40d502148180000002d2105206c420240951210818006008290440203c4202409813108110a42103000c41060021020f9110080c0060082800c4106c2a004014c414818006208350105206c80824039021480a1284103000c4106a888040c000000131080902000c0105c09884080042041c0062083000c4106a010a40d881048040084083d4085206c2a00400003104190240101e2101204
  | 5, 1 => 0xc41060018820c003004170262102621012044290840d8c404804006208353101206
  | 6, 0 => 0xa000000080062083001001050000000e000000080000003544842060010820d0942080d0a4210300000009000000098c10480e9820903000c4106000000100000001c0000004e2101204002102099401880c0000004001401030000000f0140081a9020903000000050000000d8c40480c8220100000000050000001200000024000000180000005000000040031041800a0081800c1104c2a804060000001000a00818000000500182200000000050a42103631012030000000f91100804000000163085200c0a084079010480c0000003800c41040008020c003004171a20100000c41040000000800000018008088260085202
  | 6, 1 => 0x42908405854008028042903000c4106a890840c003044130242100800c110484a1040d0541081b0aa010180000007c6082402003044100000001000000020018020a000000180000003800000060000000d502148180000001000000070000000b8c40480800000010000000200182208000000240000003000000084290840400000020002008363041200001002028521081b0aa0101e310120100000010000000090a4210364440203c608240600400414000000162041203c80824034c4048180000004000c41060021020905410808000000154484206c620240400000020006208300000009001822080031041a128410300104106
  | 6, 2 => 0xe0000002000000008000000800200202003044100062083415042010000000e0000002000000038000000384a10403402148180080082e304120100000009402148180000002001401030000001000304410008008280000004c810a4040000000f0242101800000040018820c0040441000800805408520682a08406000000080060082d4085206002102080000001c0000004000000010000000c0000000c000000380000008a608240c0000001a80829035010520600000008000000210240101415042010000000e0030441000000018000000700000012000000232220101800c110400000013512108180000003c1504203
  | 6, 3 => 0xc0000001000600828000000384a1040501400808000000353101206000000135021481800000030000000740900406000000240062083214842060008220000304410000000200000009c810a4060000001400000038000000600182208000000180000004800c4106c8880402003004140000004000c1104001822080000001300829008008410680a00405881048080062082000c110482a084040000000f2060102e3041203001822090541080c0000004e210120400000008000000140042083000841060000000e0000001c0080082800c110482a0840c00304410000000300000006001882099021480c000000442508202
  | 6, 4 => 0x82a0840d9110080c002088061540203a808240d0942080f1820900e30412010018020a0000001c0000003c0500203c4082406000000200000002425082060000000f402148190a421030010010500188208852108080080882000000040021020d8c10480f1880901000c11040020020a00000012a042903000c41060000000e000000100000002000000040020020a000000221284101800000080000000800404410000000380000008000000074c104818006208363101203000000039010480c0020880631012020018020a00420412a24210300000007c8880404003004148220100800000060000000600000020000000241504203
  | 6, 5 => 0xc0000002000608820000000784a1040d014008071820900a14842010018020b802148050240101e30412010000000d8550080c0000003e0085202000822018d1008000000003800c010582a0840c4110080ea2201030000000584a104020040041400000036310120382a0840c001044040080082800c11040018820c0000001800a008180000007000000108521081b0a80100640852020000001200000025024010080000004000000094c1048180000002000c01050000000509420806128410180000005001822080031041b224210080000003c88804074041481b2242101000000070000000e004144180000004800c1104
  | 6, 6 => 0x800304410006008280000007000000080000001c0060882000c0105c8908404004044100000003d31012060020820c00420418000000380000005a010a40c000000200000004a1484203c62024038810480400000040010010500200200003104190a42103630412036298840000000010006088200000007001882099021480aa042903000000020020020a000000140000003800000074290840400104406808290342508202001822098c10480f0a8010000000004c62024038c40480c0084082621012040000000e0050040c0000003b04c02000018820c0000001b2220101800000050000000600400414000000200000005
  | 6, 7 => 0x2022099121080400a0081d310120600000002000000140000003c150420600000008000000250a42101a1484202001822080000001ea220103000c11042088040400304412988090300100105c8082404000000128042903530412060000000a852108180000002e4484203c810a4060000001c00000030000000442908403502148180000004800c41060000000b8550080c0000004800000040018220800000004000000280000003001822080030041400a008180000008c8908406000000040000004000000040000000a0050040f102090180000007a890840c0050040c0000001e4085202c88804020000001c0000000800c1104
  | 6, 8 => 0x1822098550080c00a0081800000040018020a0000001000840825310120600280206003044100000003e4085203c810a4044110080e12841030000000180a004078c10480800620836304120284a1040c0000001c0000003800c4106000000100000000aa0429030000000700000002004004172242101001001050000000e000000200000002615402030020020b51100818006088264085201a020a40c000000180060082a04802060021020c0000001b028210100100105c80824058c1048080000002000c11040000000f512108180000001214842034290840590214804000000380000008c60824050942081b108090262105203
  | 6, 9 => 0x62083000c1104409004060000001f2042900800c01050000000c0031041800608800000000400000013404148180082083000000070018820d80214808000000480000007c810a4040000001000000026408520320880407054108080000004800000070000000f4021481b026210200000000
  | 7, 0 => 0x2000000100000001e344020000000006c931480000000038000000782a0240600000010000108360484201c2a00400000000140080082e44402020000001000000010004208300000004000000019121080f122010000000008c09084020000001d0a421000000000500000009814108080003081e348420042100401880188031a2010064402201030044039010480b126210000040106c6814400000000100000004c15042010000000991210808008008080000005000000100040040c000000050100203000000020003840000000038000000420880402000000272803101828022010000000a0000001c008008280000000
  | 7, 1 => 0xa0041040b2240101e20c52004290840200018419926410000000006c2990400000000100000004e00c52000000000309420804000000180000006c69084018d1008000020083405002024090040200000022028010080000003c40824020000001c0000002c25082020000000e000000102401101a04802010000000e0004840c000000080100105000000080000001c000000200000005000000100040041712011018000000700182208000000140042881a04802020000000e0a01880712201000000000400212204000000240000002214842000000000f912108071820901000000030000000c00000010000000200000007
  | 7, 2 => 0x20020c00000010008408300000004000000118d2108000000001640852030010820d8121080b0a401000000000900000010c932080318429000000000982a0240391210808000908363041202c6814401003148000c011000014010300000008000000171080900800000040010220600400414822010006885203208804000000000c344210000000008c8880404852108010a421018000000600000011900188000000004c25082010000000800000020000000380000001c0a084030541080b2220101e404120100000004003004150a421010000000000000006411008080000002000061010000000f90214807224290080000007
  | 7, 3 => 0x8220709420804000000200000005c0a084040002840b0a05100640412020d100402002044040005081000021060000000800000014000000280000006c610a4010940080c0005080800c11040000000e0000001c000000280000008c8900402000284180000002000000090000000ec93208000000001001001050001420d9021480b22429010000a102c6908400000000100000003800000040000001200000020000000000000002c620240200000017222010162040201c888040200400400004208300000005000000058c404808000000280080101429084020000000b0242100000021020d18a40000028418000000463085200
  | 7, 4 => 0xd8910080f0242100000000020000000b0020080000000030000000500000002c5310803080910180080103000000098801880c0042883001011040000000f8c2148031282101800000060001420400000014000308300000006000000088120080c000000200000005c010a4058d2108000042881000000080020820c0000001d0a42101314c4200000000080000002400000038688520000000011803148030262100000000040020020a0040040f182090000000004c6082402000000021080900e00852000d212402000000180000002000000070000000f054108040000000001051028001c40000018408000000406885201
  | 7, 5 => 0x100000001c0009083000c4104002122058803880000000010690920200014205900188080000000604842010000000a1a2108080000002800000080000000800000017188090160484201c0908400000000100000002e3101201c2212406000000000000002800000010000000e842008031a03100630852000000000a000000100080082800000010000000e0000001c0000001000000040000c20d912108070005101800000070900440200400404000000200000008000000120000000c0000002104402010d1004000000840a0a821008000000800208206000000260a82100b14c42000000000800400414000000400006106
  | 7, 6 => 0x8000000108220100000000030000000f88304803120310000000008000042078c21480000a0081e10122010000000c00000010000000100081106208804059021480800000038010010540900402000000200082881000c01000000c20d8841480c000308300108106c880c40485210803204290080006106000000080000001318209010008410682a08402000000102405100d0040203c4804402812008040000004000061060002420c00000010000000200000007000802038021480c000000300108106000000138901880000000020000000442908400000000140000004001001000010820c81200804006088240084200
  | 7, 7 => 0xc2060000001c000000300000001c010a4038d210802028010080000009c40824020000001c000000221484200c01924018402880000000038380220080a004020001840b10209008014010342908403881008003482901e40852018010840000000013088490080000004000000080041040e808210180000005000000040000840c000000400000005c890840388104808000000100000009000000080000000b0005100e150820300000008842008000020880000000070000000885210804000000281802203c88804040000001c0040083000000040010a20cc53048008220101e44842030000000f91210808000908300000008
  | 7, 8 => 0x142040000001d02401006048420300000010000000101c031006348420084a00402000000000000003a1484202000000080000000c00000028001210300000002004004168001101800000040d10a4000000001c000000320480202001082041a2008000001080c008420084a10404000000103420101304c0200000000098d2108031a40100000000060000000a00000010000000480100100000000000042440c0005081001001050000000d000188010a4210010440200002122058d2008000000002000000040000000e00000023222010180000002c4a08406000000040000002000000080000c20709420808000000200000007
  | 7, 9 => 0x20a2060000000f1003100e00c52000000000e0000001f1282100d0006203000000080002840c000000400000008000000098c1048072220101000000040000c202000000100000004800000070000000e00104404000000380100105002802060000001800428816444020100000008000000100042883018022000000000a0a00880c000000200000007000000080000001f2220100801051060000000a000184000000002104402000020820200000013204290163085200000000120000000702821018000a106000000080000000f202090180000004c09884008521080c0000001800000050000000f8c104800000000480000004
  | 7, 10 => 0xf4020080c000000280000004000000034042080c0000004000000034090040285210808000908300000004000822014021080f1a0510060484200c610a400004144040000000d0012203c68804018804880c0000002000000040500c40600000014004008300000005c0212407094208050a42100800000070000000b802148080000000800000080000c2060000001400800828000000584a00404000484180000002210802030000000f81310800008208342508201c6082400000000140000003000000040000000f891008040000002b14c4200c890840200000010002088000000005001882080000840c822010064440201
  | 7, 11 => 0x1189100809024010000000005c4a004060000001c0000004800061020000000f8550080c008488180000006000000020000001c000000480000007c420a4039121080e006010000000006c400c404000000130242100000000040000000e00000024000000260484202c4a084058c10480f026210000000005c6082400000000130807100324c52000000000e0000001c8220100028022010000c206000084190a42100e000a202000000100000001c0000004a0480200c610a4018c1048080042880800000050000000f0140080f102090180000008429084000000840c0084883000811038000440105410808000000300000008
  | 7, 12 => 0x988104804000000380000002c010a400004004000000002e308520000000012000000200000003848022030000001200000018000000302806201c0212402000000170a6410000000009c810a40200000010000000380105101030044020041440c008208150105203002022040000001c0084081e04c42000000000b843248000000002c0006200c60824000002840482201008000a1030000000b8c4048068005101800000050000c2020004840c00820818010010500000008000184180000002800000040000000d8c404804000000300085102c0014400000000090a4210020480201000000078001880c0000003a0480201
  | 7, 13 => 0x300440400000010002088080000004c2a10402000000130003100c250820300000004004004182403101e4484201c4a004020000001c00000040000000800000009813108031a42100214842010001420d8c10480302421008000000700000010004204180000004c00c9200000242060a00880800000038000a10600000001912108090240100621052020000000e000484180000004800000070000000a00000010342010000012102c4804406000000180000002405002010000001188104804000000360484201c68804018d2108020a8210080000002c00144040050040c34829008000000700102206000000072220101a1484203
  | 7, 14 => 0xc2990400000000080000003800000030000001101400808000508300000009c408240400000024000000261500203000000070541080b222010110440201000000120010040c000000380000000c408240600000010000000203802200c28144018930080300829018000000300000004002144180000002e5006203002022058d1008032220100a14842010500c404000000170009101800000070d20a4058d210803028210080000007c888040390104804000000000000008000042000000000c00000008000a1030000000e0000001c0000001800000070000001000414404000000100109101002122074042480c00000018000a101
  | 7, 15 => 0x28120080b0a8010000000008000000080e01880322421008480a20305004400000000200000002604842000000000a00000010000000262012201002122038c2148000000002e40852010000000c000000140001081c2508201000000080a01880b2205101a10802010000000f902148080000002e0484202000000060000001000000020000000940900400000000000042881e2041200000000041a21480c0000003d0080203000000118c40480d8a621000000000400014201054108040000000800c41040000000a000000272042900d00122030018020a0000001c822010000105106000000098520080c000000280006106
  | 7, 16 => 0xe000000100000002000000050020020c8420080a0a8210100105102c29004020a0188031a2010000000004c01924000000001000000010000a1020018020b85400804000000000109106c000c404000000050240100000000090000000e0a008808008288180006103001002060000001f222010100000009c60824020002840c0062082000000040000c204000184180009081e3085200c2a004018500880c0001080800000020000000f850288000005080c1504202000142074002880c0000002e00122010000000800400414000000300000005000000118841480c00000010000000484a0a4060000001000000000000a106
  | 7, 17 => 0x142038810480000030810000000800000002000000140000001000000080500c4040000001c000000300000007000000060020041b00429000000000409014402c53048000082880800000060002420c0000001000000038000000300000008000084000042880e20c1200c48804010942080a80429018000000900014202812008002401100800000094090040400420419826010000108106c4082401812108020007100214842020000000c002104180000004800000080000000a000000159264100604c42000002420d880488080001081800000090000000c00000013182090000000003c0908403881048070a84101e3101201
  | 7, 18 => 0x42908405014008072240101800000080d10040184028808000508363101202c010a4061200880b1a201002148420000188208000000140000002000000080000001000000020000308100000005c6900400000000100000000800c51000020020a0000000f02421008010010500000000000000130a801000000a1000900c4020042440800000028000000700000008000000200000003800061030000000d88100800000000480109103c28044020000001f120310100105106c09084000000001b0003101001401030000000b800188020280100e2041201c49804019021480a028010080000004c4082402c13008000000002e4085201
  | 7, 19 => 0x10a20c00000010000000200000004c09084000040440c2403101000000080000000a0000000014011018000000900000008000000130a801006048420220880400c93208032201101800000070000000f0541080c0000000e44402010000000a0040040c00a0081e0484202629884004110080b224210100000009c8880402000000250a421008000000484a104038041480722201008480a202c688040000000010000000461081203429084020000001c0000003800000040000000a000000200060880304c0200c40824000000001f1220101e140a2030000000e000000040005083204802010d10a40191210808008488080085101
  | 7, 20 => 0x120001841b0242100320c1200c40824000002840400000020000000900000008000000230840900e1480200000000128120080882201018000000600000010000000170a60100601052020000000e00000020000000300000004000000080000002000820836444020184a0a4020021440c0042881314c42000000000e002044080000004c00c52000001420591100804000000200000006000000099121080c000000242508201c001c4000000001400000038000000784a10402000000159264100000000070010a2014010080c000508080002101c888040600000013220510080000004c090840600324400000000400105103
  | 7, 21 => 0x100000001c00030831044020182a0240791100804000000200000003002802078c404804000308180000004c42024060000001f18809008008510280a004040000001f1020901604c420007014400000000132242100b14c42000000c20d8c1048030a8410080000007000000008120080c0000002800000040000000780324801926410064041201c88144040020040f2042901644842010000000d840388000042881e05042020008020200000017202090121484202c88044038900880000030815008420300000008000000200003083000000040000000200000010000908320480200a02004079021480f224290190440203
  | 7, 22 => 0xc2a00401902148072242900904402010001420d9120080c0000003800000000020020b81210800004088100000006c6202403800188000005081e008520200000006000000100000002600852000000000a120288080080081800000070000000800048405826010000084106c80144040000001710209000008510100000008000000140000004314c4200429084060042040800000036140220000000008000000200080082800000040000000e004004000042081610c920000000011812108000000003c2505202c010a407912108040084083000121020010a206000000100c01100e2441203c4082400411008080000001e000a200
  | 7, 23 => 0x409004028521080722031018000a10100000011812108031820900e3440200001882098141080b0282100e40412020000c207901048040000002d00062030020820c000000040062082000000090000000d850288050a42100e15002000000000d8c104807204290080000007000000019121080800000026310120200000009854008031820901324c8200c810a4020040041a1080901b14c42000000000c1a42480c00000030000000705004402002144000000004000000070000000e0010440c0000003000000070d10a406c53108003440101800000050000000e0000001f1020900405002020000000f8810480b0a8410100000005
  | 7, 24 => 0xd2124038502880b084090000000004000000081a2108050240100000000050000000a0000001400828830000a1010000001000000014000000480000001000822020002841a0280100e204120100202203911008040000003b24c820042908406000084080005081000401020028020781210804000000280000009c88804040000001c000000300000006000000080000001f224210180000001000000080000001c000000400000006c68804000020041800000038000000880014400000000260a8210080000007800804000000000800820830000000200000013094208080000002e50062030000000a0000001c000000000000004
  | 7, 25 => 0x100000002000000026000a203c6908401912108050a42100000121020000000a000000230062900000000070010a2020000001c000000380000005000000060000000718209016344020000000008000000032242100e3041201000000080000000f1020900000c11000d080406852108080000002000000070000000b85200800002088080000004c880c402000000100000003c1504202c29804008120080c000000400000008c62024040a0088031a011004250820200000000000000240000004634842000000001000018404000000280000005c48044060000001c00000028000000940900404000000161080900e3041202
  | 7, 26 => 0x208804040000001000000030000000684a1040200400418000000200006102c810a40200000025926010063085200c690a4004110080000000038000000500000004c1300803102090060484200c4804402000000100000003631012026298840000008408000000380000001000000098021480c240110080000008c29004000000000c0084081600c520080a00405881048080060882000000030000c20081200800000000302806200000142079021480f006490000109106000242058810480800000020000000700000006000000160a80900800121060000c20c000000131080900e444020100000008000000240000002e2105203
  | 7, 27 => 0x8000000200000002800061060001420c812008000000002800000020000000990214804000000380000009c8880404852108000003081501042030020a20c0000002722421010000000400000004000000180000002068852010000c2040002841800408818000000400000002003044102403100800000040000c2068521080434401008000000400000004000000048220100e3402200c000c4000000001f1260100000000010000000a000184180000000a14842020000000b0940080d0240100611012030000000c1a1008048220100e44802010000000c0000001302421000014010300182208000000140020883314c4200
  | 7, 28 => 0x64182401844048043464900000000070d1004040000000c000000206884200c62024054021480c000000280000006000000080000001000200818000000784a1040400000014000000200000004c89004040050040c000000300000005c68144000000001712201018000000142908402000000140000004214842010001420c85210800000000200000004c88804060000001318809008001210200000010000000100000003800000080000c20d8941080c0000002800000040000000b8d1008010a4210000000007c8880403893108031020101634402000000000d054108040000004000000040020a20c0000000b1a4210000000002
  | 7, 29 => 0x100001841b0242101800000080000000c00000014004208100000008000000040000000d0240100800000010000000a0030441000000026408520200000011800388000000001800000070021220c0010040c0000002d0040203002002000000000d0240100000851060020020a00000008000000482802203c680c40000000018000000262041201000000100000001c000000380000005000000120050040c000000380140103c0a084020000001c0000003800021030021220d90104804000000200000006c0a084020000000b2020900a0480200409004061a21480992641000000000884a10402000000180000000c2500201
  | 7, 30 => 0x28020600000010000000280012106000000081a41480c0001080e0105201c48044000001840c0000003e1480203c8908403094208080000002001401030000001191210807102090100000005c6908400004004141403101800000050000000b8042480f0005100e204120000000008002044000000003800000040020a2060020040b0a4010001802203000000060000001c000308300000000000242040000001000000020000a10320880407853008031220100e14c0200c62024040001841800208808000000800000008000000200000000800000040000000e0000001c0000002634842000000000b88018804000508162504201
  | 7, 31 => 0x42908400000000230a0110060484200c4a00406004044100000002800000090000000e00018418000000280084103000242020000001f0aa010182802200c6082405902148080000002e1500200c20244040002841b1082900800000090000000e00028400000908180000005000000038121080b1820900800000090d08040000000020344290163101201000000118c10480400000040000000600000008c5310803004290080000004000000080042041800000038380a2000000000a0000001000000030000000080a004060000001f102090180000007c608240400210418000000280000009609804000010440e0a8210100000008
  | 7, 32 => 0xa00000014000000200000005208804040000001f0282101e11092020000000a0000001c002008300104106000000139010480c000000280000005c88804040000001000628805010520300000000c13008000c0110080000005c40824018c214800000000280000007000000100000001e800510190440201c001440400000010008488180000005629884000000001c0000003800000010000000a0000001c00000028000a1060001420200008404000000180000000c09084020000840e800110180000004c29804000000001c006008280000007c000c40600000014000000380108103208804020000001c000000280000004
  | 7, 33 => 0x420c000000100005081800000030000000e000000019260100000000020000000b8430480000000028000000400000004c1300803102090000000005c8880402000000240000002800000070010a20c852108010240101324c82000000c2020000000c000108080006103c400c405850088068003101c00802000000000e00000018000000480000007000000099021480f2242901e4085201000000070541080f204290080000004c610a4000021441814031000008110140900400000000100000003600852020000001000304410348290080000005c88804060000001c002088180006106000242058d100800002008062041200
  | 7, 34 => 0x79021480c0c01101000000090000000b8d0088031842900605042010000c20c00000023202090080000007c090840200028408008208300000007429084060000000c8220101000000010021020200000011826010000108103a0210407881048010240100e408520100000012852108000040880214842020000000a0010040c0042081e1500200a01084074042480f0a01100634402000000000a00048404000908180000004a0024406000000180000004000000070010a2040000000c00000040000000384a10406000000120a821010010010582a0840200000010008288180000008000000120000000f188090080000004
  | 7, 35 => 0x242038d2148000000002800000050000000c000000090840100800000010002420c000000080042881634022000300440481200801826010000000004c40824018810480c0084881e310120300000004000000140000002614802030000000000000010000000380002100000000018d1008030a80101e108120000000012c93208000060082e24062030000c2020000001f2220101000021060d10a401054108040082883624402000000000a0000001b1820901800000070000000e0000002000a00818000a1060000000800000020000000210440200c400c4000a0088040084883624c4200c00244060000001e00051006000a200
  | 7, 36 => 0xa000000140000003800c1104000000138c1048040000002e14022030000c20c00000014000000400000009000000080042441b224210100002103a001440600000007028210163041201c808240400000014000308040500201c6908401883148031220100620412010000000e0004840c1401101000000070000000a00000020000000200000008000000100000000b0a80100324c8200002002000001841800000040480a203c49884018d1008010a421008000210600210202000000200000004600062000010a2078402880c0042080e3440200c4024402000000240000004848022030500c402000000171a4210060109201
  | 7, 37 => 0xa010a4060000002400000020000000540900404120088040003081e44842010000000c00000014000000380085101c6082402000084048220100800c11040000000c000000248220100800021010d18a40041100800140310160109202c608240400000014000000064085202c610a4018d214800004288010440200000000000000001c000000100006106c6880400002044040000003800000040000000a0000001000800810010810600000009800188040000002000000000000000c000000140000003625002010900c406002104180c0110062406201000000080000001c0000002b24c82000002420c00000010822010000000001
  | 7, 38 => 0x118d2108032042901600852006498040000000007182090100000005000242058831480000030808000000700004200002004040040081d008020300202207800188088220100e250020242908406000484040009081d00122030000000d884148080000004e4484201000242060004840d0a4210000000009000000088521080400000038380a200c810a406000000100003083000000030000000a0000002592641006000a20084a104068521080b0082901e3085200000042060001840b2242100e14802034090040191100804000000380100100400804048120080400000020000a103c09084050541080b080510080000007
  | 7, 39 => 0x400410408008008284802202000000040000840c000000200000007c0a08402c83048000000002000121060d192401800488072020900e05042010d10840181310803024210080000009c80824020000001b182090064440202429084040000001d8a62100425052030002420200400408000000300000002609804018810480000000008010010500280206000000200000002000000040010a2060002840c0003081001051060000000e0041441800050836408520300000005813108000000002801081020000000000000020000508342508201c60824000000001d9262900000000070900c40200000018004208100100100
  | 7, 40 => 0x21220d812108040000004e440a201c808240390214807222010080000009c48804060000001000000020000e10000000004000000130242100e140a200c4082402000000131880900c2508202c89084058542080c0000002800000020000000c00000014000308300000008c2804407880388010240100e14802010000c20c00404410000908080000006c88044078d0188030242101000000060010a20c000000130a80100c15042014290840484200800000000200000006000000080000002400030830000000482a0840200000000000000300000006c020a402000000100080080000000060000000e000184031a4210021484201
  | 7, 41 => 0x649904018520080b1820900800000060000001200000014000000063101202c2a00404000000070a01100e240220000000012000084040000003800000040000000800400414000000200000000c4880402002004190a4210080006106c480c4000000000c0000002801001000002420c000000040060882425052010000c20c0000002000000008004110203004406000000200000000800000040000000980048808008088200006101090144020000001f22421018000000700000008000000131820900634402004290840000000010240310100000004c69084000000000f22421008000a103000000120000001f0282100e0484200
  | 7, 42 => 0x84a104028521080c0000004800000070000001200000023184290000000000c60824039021480400800828000000700024206004044190a4210000000006c0908404000000132242101000000080000c2020000000c0000003a1484202c810a4059110080c2405101214842000000c20400304413224210100000003c6908400000000100000001904402000002420c0000001f1020900e150820100000006c932080308051000684020000000002000000101c01100644842010000001200000024000000000000007000000080000000400000020000000400000010004004031820900e4085203c890a4060000001c000000284806202
  | 7, 43 => 0x7054108080000002630412000000000a00000014008008000000000000000130140080b1020901000000070000001000048404000000200000004000000138121080e004290000000006c2a00400000000240000003800000080000000200000014000000200000001c80824040000002000000020000000700082204000000100000000425082010000000a0000001c00a0081e400620000000010411008041c0310021484200002002000010041b1a4210000000004000142070541080c00000020000000400082200000000118a60900000121022088040184028808822010100000003c01924000000001000000030000a106
  | 7, 44 => 0xe00424407204290150006203000000090942080b0a051008000000600004206000184040005083604c42000010a2078c1048000082881600c5200c000c4010840480c3484901800851060000000c000000140000002800000070000000a000284080000002214842000000000a00000021826010060085201c4082400003044100000003b24c020080a0040384304803102090080000004
  | 8, 0 => 0x20820200000010008208080000004001882000000001400428808000000600080200000000180000002000000040010a202000184000082880800401010000000e000284040042881000c4100000000080042440c0000003000c81000000000a00000014000508000002101001082000000001400800800000a1010001c2000000000c000000280080101000000080001840000000020000000600024202000000240064880000000050000000a000284040064080001051020000000a0000002000420800000a101000042000010040800000020000e1000000420200018400000000200000005002002040000000c000000280000009
  | 8, 1 => 0x4200000000000080081000000090000000a00018408004008000000005000142000003840000000020000a10300000010000000140000001000411000020a204000000200000003000000040001420400000014000000380108101000000020000001000420808010910100082200000000040082080800121010020020000000014000000200000005000822040000001400010810000000400000008000084000040081800000080000001200000014000908180000005001902000001840800000020000e1000000c202002104000000002000000040000c202000084080007080000801020000000800000014000000200100101
  | 8, 2 => 0x108200000000140000002000000050000000e000000100007080000000050018a2000000001000000040000a10000000008000184000082880800000050010020000000008000108080000007000000060002840400000028000e10000004202000084040000002000000060000420000000010000508000006100000142020000001000090808010910200000008000000100060880000000040000000800000014000000280085103001002000042040800010800000e1000000000e00210408000000280012102001022000000001000408808010110100000008003004000080080800811020008220000104408008088080000004
  | 8, 3 => 0x14200000000100005080000841010020a202000000200009080800000060000000a002004040082081000c9100000142020040440c00050810001210100080200000000140000000800000040000000a002004000000002000000070000000a0000000c00000020000610000000008000000040040881000811010000c20200310400004008000000006000000100000840000428808000e10000014204004144040000002000401000019020000414404006288000000007000142020021040000010808000a101000142000021440400200810000e1000000c204000000100064080000000070001420400000010002088080000007
  | 8, 4 => 0x14204000000100007080000000080000000a0000001400000028000210000000008003004000003080000000050000c2020000000000050800000610200004200000000100000001800c910000004204000000140082080801011010000000800424404000000100000006000000120021040c0040081000000010010a20000000014000000200040102000242040000840000200808010010300000008000084040060080000021020010a204000184040000002800061010008220000000010006288000109101002122020001840800648800000e1000000000e001044080000002000000040018a2000010040c000000400108101
  | 8, 5 => 0x24202000284000060080000c81000000000a00000014004288080085101000000020021040000428800000610300000008003104000082080800000050000001000000010000708000000007000822020031440000000030010410200004204000000080001080801011020000000a000284000000003800c01000010a200002104040000003000c810000210202000084000001081000841000000c20000000010000000300000007001002040000001400840810000e1000001c20000028408000000200000006000242020021040800000028010510200000004000284040009081000851020001420200000010000508000080100
  | 8, 6 => 0x42040010040800000028000a10200000000004044040080880800c11000000000a001044000000002800000040020a202000000180000002801001010001420200000024008488100000009001822000000002400030808000000700000010004104080084080800000080010820200018404000908100012101000000080000001000000020008510000180200002044040020881800c910000082200000000100040880800851010000000800100408000108080000003000822040000001800408810000610200000008000184040080080000000020021220400028400000000480105102000000080010040000050800000a102
  | 8, 7 => 0x80010440000000018000000400108204000084080000002800121020000000a000000100000002000c010000000008002144000003081000000040000000c000000100082081800061020018a200000000200082880800000040000000a0031040000000010000a100000142020020440c00400800000a10000014204000384000082881000411000000000a0001840000050810008510200182200000484080084880800000030000c204004044040080081000000020001420000200400004008080000004000822000003840000010810004010100024202002004080001080000000040002420400100404000000080000005
  | 8, 8 => 0x24202000084080042080800000050000001200310400006088000000005000242020021440400000028000a10200014202002104080000002800061010000c202000184040003080800061000018820000018404000000200101102000000120010040c0000000000061020000000a000184040001080800000070020a2040000000c000000200041101000000060020440400000020000000500014202000184000064880001091010001420400000008000000300000004000000100020040400408808000000200024204004244080000002800121010010a206000084040062080000000060010a20000008404004288100108102
  | 8, 9 => 0x14200000084000000002001011010000c20600200400006008000100101001082040020040800428800008510100024204000000080080081000000050000000800000010008208080085102000000060041440c002088000000009000042000031440000000048000a1030000000800000020000508000000001000042060000001c0000002800c4100000142040000001800000020004010200102200000284000005080800401010000001200404408004088100000007000142040000001c0020080800021030000c2020000001800848810000210000000006004204040000002000000030000000800210404008408080000003
  | 8, 10 => 0x102202003044000000002000841010020020400400404000000200000005001002020000840000628800000000900024202004044080000003800801010019220000028400000908080006101001002040001840000090810000a1020001420200018404000000080085102000000060050040c00628800008110100000004002044040040880000000010001420000410408008408180000007000042000021040c008488180000004000000100032440000600800000000400024206000084040020080000811000000000a000000140000002800000050000000a000000140000002000021010018a2000000001c00200810000a102
  | 8, 11 => 0x10a20000048408000000000040101000000080000001000428818000a1000010a200000184040000003000000050000c20000414404000000200000005002082020000001000208800008510200014202001044040020880000411020000c204000000140064880000000050000000400000010002008080040101000802000031440000000038000a100000000020002840c0062880000000080000420000324400000108080000008001882000000000800050810000000500210202000000000020080000021000010a2020000001000408800000210200108202000000180000002800121010000c200000000140003081000c4100
  | 8, 12 => 0x42020001840000000008008010100000008000000180000002800061000000000a0001840400428800000000000014200002004040000003000411020008220200000014000000200006102000000080001840000800810008110000000004000000080005080000021000000000a0000000c00010808010910100004202000084000000000801051020020020000214400000508100000004000000000020440800050800000000900000008000000180000003000000050010020600000020000908180000005000042000000002000000028008410000000008003244000000002800000040000c20400420408000000380084102
  | 8, 13 => 0x142020021440000000000010010100000004004004000003081001001010010a204000000240020080000061000000000a0000001000608800000000700188200000284040042880800000050000000a000184040000000001081010000000e004204040064080000841010000000a0021040400420800001210100024202000384000000002000000040018a2000000001c00000028000a10000014200000184080042880000c410000000008004244080000003800c810000004200002104000082081000c5100001002020000001000808818000e10000024202003044000003080800811000001420000204408000308080006101
  | 8, 14 => 0x1c200000084000001081000000050000c2060001840000608800000000400102200000000100005080000061020010a20400018408002008080000001001022040000840000010808000210000000010000000000001081001091010010a20000000010000000200000005000000060030440000000048000000900000000000084080080080001041020000000e004104040005081000061010000000a000000100040080000021030010a202000000140060880000401010019020000324400000000380000004001002040010040000200810000e100000000100004840800030810000000800102202000484040082880800c9100
  | 8, 15 => 0x1000000014008008000012102000042020010040000200808001210100080200000084080000002800021010000000a0000001400000020000000500080204000000100062880000c8100000142020000001800428800000000500082202000284000042080000061000000c2040000001800070800004110100000008000184000000000800851000010020200000014002088100080101001002000004840400090808000e10000202202003144000084081001051010000000e0000000c0005080000000040000c2000002840400828810001210200200206000284080000002000801000000000a00000014000508000000005
  | 8, 16 => 0x2082020020440c00000028004110300014204000000180040880000000040000420000008404000000280006100002002040032440000050800008110200000008004204040001081000841010000000a000484040060880000000060000000800000018000000300000000000142020000001c0064880001051020000c2020041440400050810000610000014202002044040042880000c5100002002000000000c0000003001091010000000a00214404000000400000001002082040032440000000020000000400100200000000100084880800000050000c2000042040800800808000e1000010820000210408008488100002101
  | 8, 17 => 0x100204000184080020080000000010001c200000484080000002800c8100002102020000001000208808000000000108200002104040020081000841000001c200000484040003081001081020000000800104404004208100085100000000120021440400090810008010000000008002144080007080000811000000000c000284000000002800061000000000000214404000308080000005001002000000001800000020000000400000010000184080000004800801020000c202000000100020080800121020000000800424408000000280000005002122020002840000820808000a101000000080000001400000020000e100
  | 8, 18 => 0xc200000000140003080001011010000000a0001840400800808008010100000008000000140080881000851020000c20000104408004288080012101000000020042040800010808000000500108204000000040000001800000060000c200000084040009081000841000020820600100400000000180000005000000080021040400010810000000700014202000000000000002800811000000000a000000080080080800021010000000c004004040000002800c01000000000a00018408000000180000008000142020041440800000030000000500014204002144000040880000c01000000000800000018002008180080100
  | 8, 19 => 0x24206004244040020880000401000001c20000204400004008000084100001002020000840800000028000e10000024202002104080000004800000050000000a00200408000000200012102000042000001840c0003080000000040000000e000000140000001800061020000c200004104040000002000061010008020000000008004088080000005000000080041440400000028008410100014202000000140082880800000050001420200424408000508080000005000042060000001c000108000000009000802000021040000000020000a10200000008001044000040880000c01000021220400304400000108100000000
  | 8, 20 => 0x4202000000100000000000000020000c20400104404000000380000004001022000041440c0009081000000050000c2000002840c0003080000c81000010a2040030040000000020000000500000008002104000000002800000020000000c000384000000002800021000000000a00000004006008000000008000000080050040c008208100040101002002000010440400000008004110100082200000000100080081000000090000c200000000180001081800021000000000c00000018004008180000000002102060000001000000020000000800014204004044080084880800841030020220200000010000000400000005
  | 8, 21 => 0xa1020000c20000000010002088000000007
  | 9, 0 => 0x8000000200000000000000040000000000000000000000400000004000000000000000000000000000000000000018000000000000004000000040000001000000000000000200000008000000080000000000000040000000000000010000000000000002000000040000000800000000000000000000000000000100000001000000020000000c0000000800000010000000400000008000000100000001
  | _, _ => 0
def widthAt : Nat → Nat
  | 2 => 31
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def NN : Nat → Nat
  | 2 => 3
  | 3 => 14
  | 4 => 53
  | 5 => 243
  | 6 => 408
  | 7 => 408
  | 8 => 258
  | 9 => 21
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 7
  | 5 => 73
  | 6 => 606
  | 7 => 2856
  | 8 => 1349
  | 9 => 44
  | _ => 0
def facts : List SliceFact := [(Restriction15.dom, Restriction15.roots, Restriction15.goal, 9), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 9), (Restriction22.dom, Restriction22.roots, Restriction22.goal, 9), (Restriction32.dom, Restriction32.roots, Restriction32.goal, 9), (Restriction33.dom, Restriction33.roots, Restriction33.goal, 7), (Restriction34.dom, Restriction34.roots, Restriction34.goal, 7), (Restriction35.dom, Restriction35.roots, Restriction35.goal, 7), (Restriction36.dom, Restriction36.roots, Restriction36.goal, 6), (Restriction37.dom, Restriction37.roots, Restriction37.goal, 6), (Restriction38.dom, Restriction38.roots, Restriction38.goal, 6)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 329, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction22.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction32.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction33.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction34.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction35.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction36.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction37.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction38.lower⟩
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
private theorem tagChecked_324 : ∀ i, 324 ≤ i → i < 329 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 5 324 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 329 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split (range_split tagChecked_36 tagChecked_48) (range_split tagChecked_60 tagChecked_72))) (range_split (range_split tagChecked_84 (range_split tagChecked_96 tagChecked_108)) (range_split (range_split tagChecked_120 tagChecked_132) (range_split tagChecked_144 tagChecked_156)))) (range_split (range_split (range_split tagChecked_168 (range_split tagChecked_180 tagChecked_192)) (range_split (range_split tagChecked_204 tagChecked_216) (range_split tagChecked_228 tagChecked_240))) (range_split (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276)) (range_split (range_split tagChecked_288 tagChecked_300) (range_split tagChecked_312 tagChecked_324)))))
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
private theorem z3_12 : ∀ i, 12 ≤ i → i < 14 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 2 12 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → dat.check 3 i = true := (range_split z3_0 z3_12)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 53 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 5 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 53 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 (range_split z4_36 z4_48)))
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 243 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 3 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 243 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 z5_72) (range_split z5_84 (range_split z5_96 z5_108)))) (range_split (range_split (range_split z5_120 z5_132) (range_split z5_144 (range_split z5_156 z5_168))) (range_split (range_split z5_180 (range_split z5_192 z5_204)) (range_split z5_216 (range_split z5_228 z5_240)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 408 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_12) (range_split z6_24 z6_36)) (range_split (range_split z6_48 z6_60) (range_split z6_72 z6_84))) (range_split (range_split (range_split z6_96 z6_108) (range_split z6_120 z6_132)) (range_split (range_split z6_144 z6_156) (range_split z6_168 (range_split z6_180 z6_192))))) (range_split (range_split (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240)) (range_split (range_split z6_252 z6_264) (range_split z6_276 z6_288))) (range_split (range_split (range_split z6_300 z6_312) (range_split z6_324 z6_336)) (range_split (range_split z6_348 z6_360) (range_split z6_372 (range_split z6_384 z6_396))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 408 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 z7_36)) (range_split (range_split z7_48 z7_60) (range_split z7_72 z7_84))) (range_split (range_split (range_split z7_96 z7_108) (range_split z7_120 z7_132)) (range_split (range_split z7_144 z7_156) (range_split z7_168 (range_split z7_180 z7_192))))) (range_split (range_split (range_split (range_split z7_204 z7_216) (range_split z7_228 z7_240)) (range_split (range_split z7_252 z7_264) (range_split z7_276 z7_288))) (range_split (range_split (range_split z7_300 z7_312) (range_split z7_324 z7_336)) (range_split (range_split z7_348 z7_360) (range_split z7_372 (range_split z7_384 z7_396))))))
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
private theorem z8_24 : ∀ i, 24 ≤ i → i < 36 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 24 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_36 : ∀ i, 36 ≤ i → i < 48 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 36 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 60 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_60 : ∀ i, 60 ≤ i → i < 72 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 60 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_72 : ∀ i, 72 ≤ i → i < 84 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 72 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_84 : ∀ i, 84 ≤ i → i < 96 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 84 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 108 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_108 : ∀ i, 108 ≤ i → i < 120 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 108 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_120 : ∀ i, 120 ≤ i → i < 132 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_132 : ∀ i, 132 ≤ i → i < 144 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 132 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 156 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_156 : ∀ i, 156 ≤ i → i < 168 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 156 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_168 : ∀ i, 168 ≤ i → i < 180 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_180 : ∀ i, 180 ≤ i → i < 192 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 180 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 204 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_204 : ∀ i, 204 ≤ i → i < 216 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 204 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_216 : ∀ i, 216 ≤ i → i < 228 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_228 : ∀ i, 228 ≤ i → i < 240 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 228 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 252 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 12 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_252 : ∀ i, 252 ≤ i → i < 258 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 6 252 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 258 → dat.check 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_12) (range_split z8_24 (range_split z8_36 z8_48))) (range_split (range_split z8_60 (range_split z8_72 z8_84)) (range_split z8_96 (range_split z8_108 z8_120)))) (range_split (range_split (range_split z8_132 z8_144) (range_split z8_156 (range_split z8_168 z8_180))) (range_split (range_split z8_192 (range_split z8_204 z8_216)) (range_split z8_228 (range_split z8_240 z8_252)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_12 : ∀ i, 12 ≤ i → i < 21 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 9 12 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → dat.check 9 i = true := (range_split z9_0 z9_12)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem rootChecked_6 : ∀ i, 6 ≤ i → i < 11 → dat.root i = true :=
  span_ok (by decide +kernel : span (dat.root) 5 6 = true)
private theorem rootChecked : ∀ i, 6 ≤ i → i < 11 → dat.root i = true := rootChecked_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lower : Lower dom roots goal 11 :=
  dat.lower 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) factsSound
    (fun i hi => tagChecked i (Nat.zero_le i) hi) checked rootChecked
end Top
def target (x : Fin 7 → Bool) : Bool := (317524098862086446103100380880205564096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_115169

theorem PEqualNP.Outside.L_meta_115169 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 317524098862086446103100380880205564096 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 317524098862086446103100380880205564096 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 317524098862086446103100380880205564096 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (317524098862086446103100380880205564096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_115169.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [15, 16]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
