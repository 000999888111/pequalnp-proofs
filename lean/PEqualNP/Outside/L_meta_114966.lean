import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114966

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
end Restriction0
namespace Restriction1
def dom : Nat := 0xff000000ff00
def goal : Nat := 0xe8000000a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(280375465082880, 14, 46)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction1
namespace Restriction2
def dom : Nat := 0xff00000000000000ff0000000000
def goal : Nat := 0xea00000000000000e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958106549077934080, 41, 105)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction0.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff000000ff000000
def goal : Nat := 0xea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffff0000ffff0000, 48), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction3
namespace Restriction4
def dom : Nat := 0xff00ff00
def goal : Nat := 0xe800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction1.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00ff0000000000
def goal : Nat := 0xea00e80000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xffff0000ffff0000, 48)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction5
namespace Restriction6
def dom : Nat := 0xff00ff00ff00ff00
def goal : Nat := 0xea00e800e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (9, 11), (9, 13), (10, 11), (12, 13), (14, 15), (14, 30), (14, 46), (25, 27), (25, 29), (25, 57), (26, 27), (26, 30),
  (28, 29), (28, 30), (41, 43), (41, 45), (41, 57), (42, 43), (42, 46), (44, 45), (44, 46), (56, 57), (58, 59), (58, 62),
  (60, 61), (60, 62), (8, 11), (8, 13), (8, 15), (8, 27), (8, 29), (8, 30), (8, 43), (8, 45), (8, 46), (8, 57),
  (8, 59), (8, 61), (8, 62), (9, 63), (10, 63), (12, 63), (14, 63), (25, 63), (26, 63), (28, 63), (41, 63), (42, 63),
  (44, 63), (56, 63), (58, 63), (60, 63), (8, 63)]
def dictW : Nat → Nat
  | 0 => 0x3300330033003300300030003000300022002200220022000f000f000f000f00050005000500050003000300030003000000ff000000ff0000000000ff00ff00
  | 1 => 0xa000a000a000a0008800880088008800800080008000800077007700770077007000700070007000550055005500550044004400440044003f003f003f003f00
  | 2 => 0xdd00dd00dd00dd00cf00cf00cf00cf00cc00cc00cc00cc00c800c800c800c800c000c000c000c000af00af00af00af00aa00aa00aa00aa00a800a800a800a800
  | 3 => 0xf000f000f000f000ee00ee00ee00ee00ee00ee0000000000ee000000ee000000ec00ec00ec00ec00ea00ea00ea00ea00e800e800e800e800e000e000e000e000
  | 4 => 0xff000000ff000000fe00fe00fe00fe00fc00fc00fc00fc00fa00fa00fa00fa00fa00fa0000000000fa000000fa000000f800f800f800f800f100f100f100f100
  | 5 => 0xff00ff00a000a000ff00ff0088008800ff00ff0000000000ff00a000ff00a000ff008800ff008800
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xb48bffe7306024923fff0870e0e38ffff83f80ff03ffffc003fff
  | 1 => 0xdb57fff9cf9c5a488000c60c02009100000387076d9fffce7cf87
  | 2 => 0x49300018c183c7eddfffff8f1f092a00018c18e9ffbffffffff8f
  | 3 => 0x1fffffffffffff
  | 4 => 0x200000000385b67fff39f3e1c09100000387060000000000000
  | 5 => 0xfdbbfffff1e3e5b77fff39f3fdc92a00018c18e80040000000070
  | 6 => 0x24a800063063a01320000070fcc00800000000e00040000000070
  | 7 => 0x49300018c183c137600031f3fdc98000018f80004180000c00f80
  | 8 => 0x4a000018ce00020a0000c00ce0124c00063060f1b267fff383078
  | 9 => 0x71c0001f01fc037fe000f7ffffdb6e0007bc78f896e800319f3fb
  | 10 => 0x7e00001ffe0003f00000fff0001c700007c07f00e380003e03f80
  | 11 => 0xfc00003ffc000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x20008408000000e383d80be00000fc003dbf
  | 1 => 0x152494c9850000892422442800054925326140001924634685
  | 2 => 0x3365ce5cb50001120a50a18000089052850c00003b6d6bd78f
  | 3 => 0xfffd12c84488d7ffe44d1091257fff00200000200006ecbbdbb6a
  | 4 => 0xfffe2494a14387ffeedf5af5e7ffff76fad7af3ffffb37d4ad59f
  | 5 => 0xfffeadb6b367affff76dbddbbd7fffab6dacd9ebfffd5b6d66cf5
  | 6 => 0xffffbffef7efffffffffffffffffffefffbdfbfffffe6db9cb97a
  | 7 => 0xffff36dce5cbd7fffffffffffffffffe07ff8481ffff8e3e13fa0
  | 8 => 0xfffff81ffe1207fffe38f84fe83fffefffbdfbfffffe6db9cb97a
  | 9 => 0xffffc71f09fd07ffffffffffffffffefffbdfbfffffffffffffff
  | 10 => 0xfffff9bffe36afffffc0fff0903ffff5f7d37f75ffff9f7e37fb5
  | 11 => 0x1fffff5bffd35a
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0xaa76904b2791b49dd60e4aa76514aa250f4aa885e4
  | 4, 0 => 0x2a9e54d15aa76d3456a9d34505aa77d4456a9d444f5aa7915416c9df6d15aa48953d6a9e17915aa795a456aa6454f5aa79143d677de74e5aa79153d6b9df78e59e37d4456a7185515aa8855455f75c5515aa76953d6a9d544b5aa7815456ca5f5515aa7954456a9e15115aa7855456a9e46cf5
  | 5, 0 => 0x2a5511015aa77d54476aa79554d16aa77d544e6aa77d54426aa77d5511602a9e454f502a9d52845aa79645516aa77d6551601f5510405aa77db44f6aa77d54d16aa489f5516aa755344f602a9df54a5aa77d544660277d5280502a9d11c45aa791f5116aa77d75516aa77d54436aa77d54916aa791f5516aa77d544c6aa77de54e6aa795f5516aa791544f6aa785f551602a9e15515aa77d54496b277d544f6
  | 5, 1 => 0xaa77d5450602a9e54d1502a9d5444502a7d528150275511005aa77d544a6aa799f5516aa77da5516aa77d54456aa77d5448602a9df5115aa87d544e6aa77d544d69e48df5516
  | 6, 0 => 0x2a9d54445aa77d544a602a9df55150277d54405aa77d54476aa77d544e602a7d54415aa77d54d1602a9df54a5aa791f5516aa795f5516
  | 7, 0 => 0x2a9df5515
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xc1664f4b54732b885253e692451525f33a93ce2c0de4a079
  | 4, 0 => 0xf19d59aad9f34c24d87d973bc43cb3abb68d2505addf7fa89f25bc7d907a57bf827b4ffc7bfcf30c762fef9971b34f8d6ddd3ce56afccd46554bad414f819900335ee4812ffc2c6028d242aa254a8b4e1cc47161182e735a149e3913128f99d609d27cd8031bfa9100b77303
  | 5, 0 => 0xf892109df19d59aaef9d3fa7e4fb9107e46ae078d91e95f4d54a6bd3d470fb46c57a8813c550da72c43cb3abbcc4aef5a7e848aea56822939cf11c0c9bb71ad09864480f8fe47d2679632db86b03a2106afccd4669bec2e56876236963a663145fa7ae9a4b6a03f84a1161e43fa0c7b73c61d33e37a7b4a235e847da2c75557327073aae20d9bf851f02b5a11b0e15801ab7506d1a233d3e19e2971e1493dfa411b1d30c0c73ae9808f4b60e031bfa910269233d01944397
  | 6, 0 => 0xef9d3fa7d91e95f4bd863164b253d2359bb71ad08fe47d266ada0dc94a1161e437a7b4a21a233d3e11b1d30c
  | 7, 0 => 0xbd863164
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0xdb38ff21c8b953b7c89f9418bd863164b0dea4c788a1add272078b7b58a91cc756f893255646223b5503694348cb16b947ad6deb28c1f7041c1f23a019a05fe91844019a1519ae520e52f5f3096b16c002508ab8
  | 5, 0 => 0xf80612c7f355e228f054430fc8b953b7bd863164bb991e9cb7072625b253d235a2968c2aa1f687b69d55722d9947a4068bf8bf376b7f903c6ada0dc96953f3055f745f545135281648cb16b9416c159e3f3696433708b71936b5e361344a36093150b81f2fbee88a2fbb9926293b0ad728c1f704263be06a252f5a19222b479d20104bf71d078eea1a50533c13a6857f12ff09ea0df16c140b269b23096b16c006838cbd01d66a9f003aa911
  | 6, 0 => 0xf80612c7f355e228b70726259947a4063f36964336b5e3612fbb9926293b0ad7263be06a12ff09ea0df16c140b269b23
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x3521fa9380d
  | 5, 0 => 0x2140b8b0e6e0d88105a0ee
  | 6, 0 => 0x868335
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 28
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def NN : Nat → Nat
  | 3 => 6
  | 4 => 27
  | 5 => 46
  | 6 => 11
  | 7 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 21
  | 5 => 43
  | 6 => 12
  | _ => 0
def facts : List SliceFact := [(Restriction1.dom, Restriction1.roots, Restriction1.goal, 5), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 5), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 5), (Restriction5.dom, Restriction5.roots, Restriction5.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 45, 6, 64, widthAt, 2, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction1.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction5.lower⟩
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
private theorem tagChecked_36 : ∀ i, 36 ≤ i → i < 45 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 9 36 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 45 → dat.tagsOK i = true := (range_split (range_split tagChecked_0 tagChecked_12) (range_split tagChecked_24 tagChecked_36))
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
private theorem z4_24 : ∀ i, 24 ≤ i → i < 27 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 3 24 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 27 → dat.check 4 i = true := (range_split z4_0 (range_split z4_12 z4_24))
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
private theorem z5_36 : ∀ i, 36 ≤ i → i < 46 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 10 36 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 46 → dat.check 5 i = true := (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 11 0 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → dat.check 6 i = true := z6_0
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
end Restriction6
namespace Restriction7
def dom : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00
def goal : Nat := 0xea00ea00ea00aa00ea00e800e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338958311018522360474325031204914462720, 9, 73)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction7
namespace Restriction8
def dom : Nat := 0xffffffff00000000
def goal : Nat := 0xeae8e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def moves : List (Nat × Nat) := [(0xff00ff0000000000ff00ff00, 24), (0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 8 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction6.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xffffffff00000000ffffffff00000000
def goal : Nat := 0xeae8eaa800000000eae8e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366841710300949110269838224261120, 41, 105)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xffffffffffffffff
def goal : Nat := 0xeae8e8a8e8e8a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(18374966859414961920, 38, 46)]
theorem lower : Lower dom roots goal 9 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction6.lower)
end Restriction10
namespace Restriction11
def dom : Nat := 0xffff000000000000000000000000
def goal : Nat := 0xeaa8000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640]
def pairs : List (Nat × Nat) := [
  (97, 99), (97, 101), (97, 105), (98, 99), (100, 101), (102, 103), (102, 110), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110),
  (96, 99), (96, 101), (96, 103), (96, 105), (96, 107), (96, 109), (96, 110), (97, 111), (98, 111), (100, 111), (102, 111), (104, 111),
  (106, 111), (108, 111), (96, 111)]
def dictW : Nat → Nat
  | 0 => 0xaaaa000000000000000000000000aa00000000000000000000000000a0a00000000000000000000000008888000000000000000000000000555500000000000000000000000033330000000000000000000000000f0f00000000000000000000000000ff000000000000000000000000
  | 1 => 0xee00000000000000000000000000ecec000000000000000000000000e0e0000000000000000000000000cccc000000000000000000000000cc88000000000000000000000000cc00000000000000000000000000c8c8000000000000000000000000c0c0000000000000000000000000
  | 2 => 0xfaf0000000000000000000000000fa00000000000000000000000000f8f8000000000000000000000000f0f0000000000000000000000000f0a0000000000000000000000000f000000000000000000000000000eeee000000000000000000000000eecc000000000000000000000000
  | 3 => 0xfff0000000000000000000000000ffcc000000000000000000000000ffaa000000000000000000000000ffa0000000000000000000000000ff88000000000000000000000000ff00000000000000000000000000fcfc000000000000000000000000fafa000000000000000000000000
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
  | 3, 0 => 0xd52074e51874d4d874d51674f51474d65074ed1864d35874d51274b51874dd1874d51c74d52244d55874fc9874d51874d5d874d61854a3d874
  | 4, 0 => 0xd50e24d518712834c385354628ea0d51834d518702ea8c38575461c6bed51875d51872aeb3461d7faa30ebac518750518702775461d754930ebaa4587506a8c3a6a8c391754620ebaa30e65
  | 5, 0 => 0xd51874
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xfbf7e8d2f6b36b68d6f83ca5cd3337fdc80b5792ba9c79d7b3ba84cdaf04bcc8984c60ab762190e372276972644bbe5d6398808b59a9ee645012e91a3f7e256e11f3160c0d728911009ba2f2
  | 4, 0 => 0xeefb2e1ceabe6051e7ff0fa7d0cb992cceaa5551cd5f40bac4f0dddabf6fb868a884d7f8a7c12422a32987418fab096572e6bba7575b7ecb5605db4352db954552d57e073f7e256e3cc9bd3e2fa6186c03fbf3fe
  | 5, 0 => 0x3f7e256e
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
end Restriction11
namespace Restriction12
def dom : Nat := 0xffff000000000000ffff00000000
def goal : Nat := 0xeaa8000000000000e8a800000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 41, 105)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xffff0000ffff0000ffff0000ffff
def goal : Nat := 0xeaa80000aaa80000e8a80000a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364474373467013120, 14, 46)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction12.lower)
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xeaa80000aaa80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(5192217630372313364192902785269760, 78, 110)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction11.lower)
end Restriction14
namespace Restriction15
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeae8eaa8eae8aaa80000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(340277174703306882224190799899808235520, 70, 86)]
theorem lower : Lower dom roots goal 8 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction14.lower)
end Restriction15
namespace Restriction16
def dom : Nat := 0xff00000000000000ff000000
def goal : Nat := 0xea00000000000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction2.lower
end Restriction16
namespace Restriction17
def dom : Nat := 0xff000000ff000000ff000000ff000000
def goal : Nat := 0xea000000ea000000ea000000e8000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953138925153547608845486851159490560, 25, 57)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction16.lower)
end Restriction17
namespace Restriction18
def dom : Nat := 0xffff0000ffff0000ffff0000ffff0000
def goal : Nat := 0xeae80000eae80000eae80000e8e80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(338953139004072225113288479380256849920, 49, 57)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Restriction18
namespace Restriction19
def dom : Nat := 0xff000000ff000000ff000000ff00
def goal : Nat := 0xea000000aa000000e8000000a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(5172014448931175958386924543016960, 14, 46)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction19
namespace Restriction20
def dom : Nat := 0xff00ff0000000000ff00ff00
def goal : Nat := 0xea00aa0000000000e800a800
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0xffff000000000000ffff0000, 16)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction19.lower
end Restriction20
namespace Restriction21
def dom : Nat := 0xffffffff00000000ffffffff
def goal : Nat := 0xeae8aaa800000000e8e8a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(78919881707896124288626917120, 65, 73)]
theorem lower : Lower dom roots goal 7 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction20.lower)
end Restriction21
namespace Restriction22
def dom : Nat := 0xff0000
def goal : Nat := 0xe80000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22), (16, 19), (16, 21), (16, 22), (17, 23), (18, 23), (20, 23),
  (16, 23)]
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
end Restriction22
namespace Restriction23
def dom : Nat := 0xff00ff
def goal : Nat := 0xe800a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(16711680, 6, 22)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction22.lower)
end Restriction23
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeae8eaa8eae8aaa8eae8e8a8e8e8a8a8
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def pairs : List (Nat × Nat) := [
  (1, 3), (1, 5), (2, 3), (4, 5), (6, 7), (6, 22), (9, 11), (9, 13), (9, 73), (10, 11), (12, 13), (14, 15),
  (14, 30), (14, 46), (17, 19), (17, 21), (18, 19), (18, 22), (20, 21), (20, 22), (25, 27), (25, 29), (25, 57), (25, 89),
  (26, 27), (26, 30), (28, 29), (28, 30), (33, 35), (33, 37), (34, 35), (36, 37), (38, 39), (38, 46), (38, 54), (41, 43),
  (41, 45), (41, 57), (41, 105), (42, 43), (42, 46), (44, 45), (44, 46), (49, 51), (49, 53), (49, 57), (50, 51), (50, 54),
  (52, 53), (52, 54), (56, 57), (58, 59), (58, 62), (60, 61), (60, 62), (65, 67), (65, 69), (65, 73), (66, 67), (68, 69),
  (70, 71), (70, 86), (72, 73), (74, 75), (76, 77), (78, 79), (78, 94), (78, 110), (81, 83), (81, 85), (81, 89), (82, 83),
  (82, 86), (84, 85), (84, 86), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94), (97, 99), (97, 101), (97, 105), (98, 99),
  (100, 101), (102, 103), (102, 110), (102, 118), (104, 105), (106, 107), (106, 110), (108, 109), (108, 110), (113, 115), (113, 117), (113, 121),
  (114, 115), (114, 118), (116, 117), (116, 118), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126), (0, 3), (0, 5), (0, 7),
  (0, 11), (0, 13), (0, 15), (0, 19), (0, 21), (0, 22), (0, 27), (0, 29), (0, 30), (0, 35), (0, 37), (0, 39),
  (0, 43), (0, 45), (0, 46), (0, 51), (0, 53), (0, 54), (0, 57), (0, 59), (0, 61), (0, 62), (0, 67), (0, 69),
  (0, 71), (0, 73), (0, 75), (0, 77), (0, 79), (0, 83), (0, 85), (0, 86), (0, 89), (0, 91), (0, 93), (0, 94),
  (0, 99), (0, 101), (0, 103), (0, 105), (0, 107), (0, 109), (0, 110), (0, 115), (0, 117), (0, 118), (0, 121), (0, 123),
  (0, 125), (0, 126), (1, 127), (2, 127), (4, 127), (6, 127), (9, 127), (10, 127), (12, 127), (14, 127), (17, 127), (18, 127),
  (20, 127), (25, 127), (26, 127), (28, 127), (33, 127), (34, 127), (36, 127), (38, 127), (41, 127), (42, 127), (44, 127), (49, 127),
  (50, 127), (52, 127), (56, 127), (58, 127), (60, 127), (65, 127), (66, 127), (68, 127), (70, 127), (72, 127), (74, 127), (76, 127),
  (78, 127), (81, 127), (82, 127), (84, 127), (88, 127), (90, 127), (92, 127), (97, 127), (98, 127), (100, 127), (102, 127), (104, 127),
  (106, 127), (108, 127), (113, 127), (114, 127), (116, 127), (120, 127), (122, 127), (124, 127), (0, 127)]
def dictW : Nat → Nat
  | 0 => 0xa0a0a0a0a0a0a0a08080808080808080808080808080808080808080808080807070707070707070707070707070707050505050505050505050505050505050303030303030303030303030303030302020202020202020202020202020202010101010101010101010101010101010000ffff0000ffff0000ffff0000ffff
  | 1 => 0x101010101010101010101010101010100f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 2 => 0x32323232323232323232323232323232303030303030303030303030303030302a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a222222222222222222222222222222221f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f151515151515151515151515151515151313131313131313131313131313131311111111111111111111111111111111
  | 3 => 0x404040404040404040404040404040403f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3737373737373737373737373737373733337777333377773333777733337777333333333333333333333333333333333333333333333333303030303030303033333333333333330000000000000000
  | 4 => 0x55555555555555555f5f5f5f5f5f5f5f5555555555555555555555555555555555555555000000005f5f5f5f000000005555505055555050555550505555505054545454545454545454545454545454505050505050505050505050505050504c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c44444444444444444444444444444444
  | 5 => 0x666666666666666666666666666666665f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f000000005f5f5f5f000000005f5f00005f5f00005f5f00005f5f00005f005f005f005f005f005f005f005f005757575757575757575757575757575755555f5f55555f5f55555f5f55555f5f55555555555555557777777777777777
  | 6 => 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f77777777777777777777777777777777777777777777777770707070707070707777777777777777000000000000000077777777000000007777777700000000777700007777000077770000777700007700770077007700770077007700770070707070707070707070707070707070
  | 7 => 0xa0a0a0a0a0a0a0a08080808080808080999999999999999999999999999999998f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a88888888888888888888888888888888888888888888888880808080808080808888808088888080888880808888808080808080808080808080808080808080
  | 8 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa88aa888888888888888888aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00a000a000a000a000aa00aa00aa00aa008800880088008800a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 9 => 0xaaaaaaaaaaaaaaaa8888888888888888aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaa0000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa8888aaaa8888aaaa8888aaaa8888aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8a8a8a8a8a8a8a8a8aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 10 => 0xb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0afafafafafafafafafafafafafafafafafafafafafafafaf8c8c8c8c8c8c8c8cababababababababababababababababaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 11 => 0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08080c0c08080c0c08080c0c08080c0c00000c0c00000c0c00000c0c00000bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbabababababababababababababababa
  | 12 => 0xcf00cf00cf00cf00cf00cf00cf00cf00cececececececececececececececececdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdccccccccccccccccccccccccccccccccccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc8888cccc8888cccc8888cccc8888c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | 13 => 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ddddddddddddddddddddddddddddddddd5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0000000000000000cfcfcfcf00000000cfcfcfcf00000000cfcf0000cfcf0000cfcf0000cfcf0000
  | 14 => 0xeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0eaeaeaeaeaeaeaea0000000000000000eaeaeaea00000000eaeaeaea00000000eaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeaea0000eaea0000eaea0000eaea0000eae8eae8eae8eae8e8e8e8e8e8e8e8e8eac0eac0eac0eac0eac0eac0eac0eac0ea00ea00ea00ea00ea00ea00ea00ea00
  | 15 => 0xee88ee88ee88ee88ee88ee88ee88ee88ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee00ee000000000000000000ee00ee0000000000ee00ee0000000000ececececececececececececececececeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae8e8e8e8e8e8e8e8eaeaeaeaeaeaeaeac8c8c8c8c8c8c8c8
  | 16 => 0xeeeeeeee00000000eeeeeeee00000000eeeeececeeeeececeeeeececeeeeececeeeee0e0eeeee0e0eeeee0e0eeeee0e0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee8888eeee8888eeee8888eeee8888eeee0000eeee0000eeee0000eeee0000eecceecceecceecceccceccceccceccceecceecceecceecccccccccccccccccc
  | 17 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f00000efefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeececececececececeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0eeeeeeeeeeeeeeee0000000000000000
  | 18 => 0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f300000000f3f3f3f300000000f3f30000f3f30000f3f30000f3f30000f300f300f300f300f300f300f300f300f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 19 => 0xfafa0000fafa0000fafa0000fafa0000faf0faf0faf0faf0f0f0f0f0f0f0f0f0fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa000000000000000000fa00fa0000000000fa00fa0000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 20 => 0xfafafafafafafafafafafafafafafafafafafafafafafafaf8f8f8f8f8f8f8f8fafafafafafafafaf0f0f0f0f0f0f0f0fafafafafafafafae8e8e8e8e8e8e8e8fafafafafafafafac8c8c8c8c8c8c8c8fafafafafafafafa0000000000000000fafafafa00000000fafafafa00000000fafaeaeafafaeaeafafaeaeafafaeaea
  | 21 => 0xfefefefefefefefe0000000000000000fefefefe00000000fefefefe00000000fefe0000fefe0000fefe0000fefe0000fe00fe00fe00fe00fe00fe00fe00fe00fdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfdfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcececfcfcececfcfcececfcfcececfcfca8a8fcfca8a8fcfca8a8fcfca8a8
  | 22 => 0xff00ff00aa00aa00ff00ff00a000a000ff00ff00aa00aa00ff00ff0088008800ff00ff0033003300ff00ff0030003000ff00ff000f000f00ff00ff000c000c00ff00ff0000000000ff00ff0000000000ff00fa00ff00fa00ff00fa00ff00fa00ff00ee00ff00ee00ff00ee00ff00ee00fefefefefefefefefefefefefefefefe
  | 23 => 0xff00ff00ff00ff00ec00ec00ec00ec00ff00ff00ff00ff00e000e000e000e000ff00ff00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00c000c000c000c000ff00ff00ff00ff00a000a000a000a000ff00ff00ff00ff008800880088008800ff00ff00ff00ff000000000000000000ff00ff00ff00aa00ff00ff00cc008800
  | 24 => 0xff80ff80ff80ff80ff80ff80ff80ff80ff30ff30ff30ff30ff30ff30ff30ff30ff0cff0cff0cff0cff0cff0cff0cff0cff05ff05ff05ff05ff05ff05ff05ff05ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00f800f800f800f800ff00ff00ff00ff00f000f000f000f000
  | 25 => 0xffa8ffa8ffa8ffa8a8a8a8a8a8a8a8a8ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff80ff80ff80ff80ff88ff88ff88ff888888888888888888ff88ff8888888888ff88ff8888888888
  | 26 => 0xffecffecffecffecececececececececffccffccffccffccffccffccffccffccffccffccffccffccfcccfcccfcccfcccffccffccffccffccecccecccecccecccffccffccffccffccccccccccccccccccffccff88ffccff88ffccff88ffccff88ffaaffaaaaaaaaaaffa0ffa0a0a0a0a0ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa8
  | 27 => 0xffff0c0cffff0c0cffff0c0cffff0c0cffff0505ffff0505ffff0505ffff0505ffff0000ffff0000ffff0000ffff0000fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfcfcfcfcfcfcfcfcfff8fff8fff8fff8f8f8f8f8f8f8f8f8fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 28 => 0xffff5555ffff5555ffff5555ffff5555ffff555500000000ffff555500000000ffff3333ffff3333ffff3333ffff3333ffff3333ffff3333ffff3030ffff3030ffff3030ffff3030ffff3030ffff3030ffff1111ffff1111ffff1111ffff1111ffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0c0cffff0c0c
  | 29 => 0xffffaaaaffffaaaaffff8888ffff8888ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffaaaaffffaaaacccc8888cccc8888ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff8888ffff8888ffff8888ffff8888ffff8888ffff8888ffff8080ffff8080ffff8080ffff8080ffff8080ffff8080
  | 30 => 0xffffe0e0ffffe0e0ffffe0e0ffffe0e0ffffe0e000000000ffffe0e000000000ffffccccffffccccffffccccffffccccffffcccc00000000ffffcccc00000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c000000000ffffc0c000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffa0a0ffffa0a0
  | 31 => 0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f000000000fffff0f000000000ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeefcfcececfcfcececffffeeeeaaaaaaaaffffececa0a0a0a0ffffeeee00000000ffffeeee00000000ffffececa0a0a0a0ffffececa0a0a0a0ffffecec00000000ffffecec00000000
  | 32 => 0xffffffff0c0c0c0cffffffff0c0c0c0cffffffff05050505ffffffff05050505ffffffff00000000ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfcfffffcfc00000000fffffcfc00000000fffffafafffffafafffffafafffffafafffffafaaaaaaaaafffff0f0a0a0a0a0fffff8f8fffff8f8fffff8f8fffff8f8
  | 33 => 0xffffffffaa00aa00ffffffffa000a000ffffffffa8a8a8a8ffffffffa8a8a8a8ffffffffa0a0a0a0ffffffffa0a0a0a0ffffffff88888888ffffffff88888888ffffffff80808080ffffffff80808080ffffffff33333333ffffffff30303030ffffffff30303030ffffffff30303030ffffffff11111111ffffffff11111111
  | 34 => 0xffffffffffffffff1111111111111111ffffffffffffffff0c0c0c0c0c0c0c0cffffffffffffffff0505050505050505ffffffffffffffff0000000000000000ffffffffffffaaaafffffffff0f0a0a0fffffffff0f0a0a0fffffffff0f0a0a0ffffffffaaaaaaaaffffffffa0a0a0a0ffffffffaaaaaaaaffffffff88888888
  | 35 => 0xffffffffffffffffa8a8a8a8a8a8a8a8ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffff8888888888888888ffffffffffffffff8080808080808080ffffffffffffffff5555555555555555ffffffffffffffff5050505050505050ffffffffffffffff4c4c4c4c4c4c4c4cffffffffffffffff3030303030303030
  | 36 => 0xffffffffffffffffececececececececffffffffffffffffe8e8e8e8e8e8e8e8ffffffffffffffffe0e0e0e0e0e0e0e0ffffffffffffffffcdcdcdcdcdcdcdcdffffffffffffffffccccccccccccccccffffffffffffffffcccc8888cccc8888ffffffffffffffffc8c8c8c8c8c8c8c8ffffffffffffffffc0c0c0c0c0c0c0c0
  | 37 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff8f8f8f8f8f8f8f8fffffffffffffffff5f5f5f5f5f5f5f5fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0c0c0f0f0c0c0fffffffffffffffff0f0a0a0f0f0a0a0
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x92449112489223fffffffffffff087083843821c21c3c187860e1810208082449110000000000000003801c01c00e00e1e0c3c3070e41020408000007ffffffffffffc2002001000800800000000000103f81fe07f03ffffffffffffffe001fff000fff8007fff0003fff
  | 1 => 0x20410100000000000000000000007003803801c0000000000000000000000000000000000000000000000000000000000000000002db36ccdb66d99fffffffffffffce7ce1e73e18f39f3f0e7e7878f6993464d22488bffffffffffffe7307083980c41cc18043030204
  | 2 => 0x3689b226d13644000000000000039f3041cf8420e7cc021f9e1021b02d80b645b1100000000000001cf801ce7c00e73e1e0cfcf070c922488924491100000000000000c60c106301083183008606040804082020912444000000000000000e00700700380387830f0c1c3
  | 3 => 0x491244492248880000000000000c60c08630084318300460602045beedbbb7ddb77fffffffffffff9cffc7ce7c73e73ffe3cfcf1f3edb36ccdb66d99fffffffffffffce7ce1e73e18f39f3f0e7e7878e6d9b6669224888000000000000073e70f39f0c798c18043030204
  | 4 => 0xffdff77ffbfeeffffffffffffffffff8ffff8e7fffffc7fffe3e7feedf3b7d9b666fffffffffffffffc7c63fe0731ff1e033c3c18336d5b556dab6aaffffffffffffff39f22f9ce297ce7cf179f98b97b2a58a96449113fffffffffffff9c1910ce01486706008c0c0408
  | 5 => 0x4b1654596adaaa0000000000000c67c0be33885f19f3c5e7e62e5a4892224912444000000000000063060431804218c18023030102008104041224888000000000000001c00e00e0070070f061e1838604082020912444000000000000000e00700700380387830f0c1c3
  | 6 => 0xdbfedffb7fdbfffffffffffffffce7fffe73ffff39ffffe7e7fffedab6aadb56d55fffffffffffffe73e45f39c52f9cf9e2f3f3172d6d5b5564892220000000000000339f22f9ce297c60c0118180810b6adaaa000000000000000000019cf917ce714b80000000000000
  | 7 => 0x200880040110000000000000000007000071800000380001c187feffbbffdff77fffffffffffffffffc7fffc73fffffe3ffff1f3db66d99b6cdb3300000000000003de3c31ef0318f78f019e1e0c19ffbfeefff7fddffffffffffffffffff1ffff1cffffff8ffffc7cf
  | 8 => 0x6dbb6eedb76ddc0000000000000f78f7c7bc7de3de3c3e7879f1e249926649324cc000000000000063063c3183ce18c181e3030f0e092a4aa925495500000000000000c60dd0631d6831830e86067468495255492a4aa800000000000006306e8318eb418c18743033a34
  | 9 => 0xfdfbefeffffffffffffffffffffff8ffc7fc7fe3ffffffffffffffefdf7f7dbb6eefffffffffffffffc7fe3fe3ff1ff1e1f3c3cf8f1f7e0003ffe00000000000000003fe3ff0000000ffffffe0000000fa67d99f4cdb300000000000001ff18f0ff8f387fc6078f0f3c38
  | 10 => 0x71c38f0e3871e00000000000000f80f807c07e03e03fc07f81fe07ffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffbffeffb7ffffffffffffffffe3fffff1fffff8ffffe1e7ffffbf7dfdffffffffffffffffffffff1ff8ff8ffc7fffffffffffff
  | 11 => 0x26ad3ab4ddb776000000000000031f37798ff5bcc7cffb9f9fdfbfffffffffffffffffffffffffffffffffffffffffffffffffffffdfff0003ffe00000000000000003fffffe000000ffffffe0000000fc07e01f80fc000000000000001ffe000fff0007ff8000fffc000
  | 12 => 0x7ffc000fff80000000000000000ffffff8000003ffffff80000003f01f807e03f0000000000000007ff8003ffc001ffe0003fff0001c70e3c38e1c7800000000000003e03e01f01f80f80ff01fe07f80926499924c933000000000000018c18f0c60f386306078c0c3c38
  | 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffffe49926600000000000003ffffffffffffc60c0f18187870ffffffe00000000000000000001ffffffffffff80000000000000
  | 14 => 0x0
  | 15 => 0x6ca962a5912444fffffffffffffe7064433805219c180230301022db36ccdb66d99fffffffffffffce7ce1e73e18f39f3f0e7e7878e04082020912444000000000000000e00700700380387830f0c1c3
  | 16 => 0x0
  | 17 => 0x40810000000000000000000000000000001e003c007000000000000000000000000000000000000000000000000000000000000000102040000000000000000000000000000007800f001c0
  | 18 => 0x20010004012000000000000000007000003800001c000078600000000000040810000000000000000000000000000001e003c007000000000000000000000000000000000000000000000000000000000000000102040000000000000000000000000000007800f001c0
  | 19 => 0x20410100000000000000000000007003803801c0000000000000010208080000000000000000000003801c01c00e0000000000000008104040000000000000000000001c00e00e0070000000000000004002000802400000000000000000e00000700000380000f0c000
  | 20 => 0x92449112489223fffffffffffff087083843821c21c3c187860e1810208082449110000000000000003801c01c00e00e1e0c3c3070c08104040000000000000000000001c00e00e0070000000000000004082020000000000000000000000e00700700380000000000000
  | 21 => 0xdb56d55b6adaabfffffffffffffce7c8be738a5f39f3c5e7e62e5a4892224912444000000000000063060431804218c180230301022db36ccdb66d99fffffffffffffce7ce1e73e18f39f3f0e7e7878e6d9b6669224888000000000000073e70f39f0c798c18043030204
  | 22 => 0x7feffbbffdff77fffffffffffffffffc7fffc73fffffe3ffff1f3f6d5b556dab6aaffffffffffffff39f22f9ce297ce7cf179f98b96962ca8b2d5b55400000000000018cf817c6710be33e78bcfcc5cb
  | 23 => 0x24a92aa4952554000000000000031837418c75a0c60c3a1819d1a49324cc9264999fffffffffffff843879c21f9ce10e1fcc3c3e7cc0080220010044000000000000000001c0001c6000000e0000706000000000000000000000000000000000000000000000000000000
  | 24 => 0x24212884842510000000000000031807018c7180c600381819c1812109442421288000000000000018c0380c638c063001c0c0ce0c0900480120090000000000000000c60000630000318000060600000040110008022000000000000000000e0000e3000000700003830
  | 25 => 0x30c18b0618316000000000000003803801c07600e00fc01f81de013569d5a6edbbb000000000000018f9bbcc7fade63e7fdcfcfefded3a6ae9a549557ffffffffffffce60fd0731de839830e86067468495255492a4aa800000000000006306e8318eb418c18743033a34
  | 26 => 0xb6edbbb6ddb777fffffffffffff39f3f79cff7bce7cffb9f9fdfb9b76ddd800000000000000000001cf9fbce7fbde00000000000000dbb0001b7600000000000000000e7cfde00000039f3fee00000006c03600d806c00000000000000073e00039f0001cf80003f3c000
  | 27 => 0x200880040110000000000000000007000071800000380001c1800100440020088000000000000000003800038c000001c0000e0c3f7efbfbeddb777ffffffffffffffe3ff1ff1ff8ff8f0f9e1e7c79fbf7dfdf6edbbbfffffffffffffff1ff8ff8ffc7fc787cf0f3e3c
  | 28 => 0x20010004012000000000000000007000003800001c000078600000100440020088000000000000000003800038c000001c0000e0c0008022003044c000000000000000001c0001c600000fe01e073e0000010001022400000000000000000000000e0000007800f039c0
  | 29 => 0x22418900401100000000000000007073803f19c0000380001c1801120c480000000000000000000003839c01f8ce0000000000000008900001320000000000000000001c1ce0000000070fe6000000004082020912444000000000000000e00700700380387830f0c1c3
  | 30 => 0x24a92aa4952554000000000000031837418c75a0c60c3a1819d1a01120c482649990000000000000003839c01f8ce00e1fcc3c3e7cc08906240100440000000000000001c1ce00fc6700000e0000706004483120080220000000000000000e0e7007e3380000700003830
  | 31 => 0x20810a0418316000000000000003003001807400c00fc01f81de0104085020c18b000000000000001801800c03a006007e00fc0ef00820428000000000000000000000c00c00601d00000000000000004100000830000000000000000006006000000001801f800000000
  | 32 => 0x26013004c03600000000000000031f00018f8000c7c0001f9e00013009802601b00000000000000018f8000c7c00063e0000fcf000092a4aa925495500000000000000c60dd0631d6831830e86067468495255492a4aa800000000000006306e8318eb418c18743033a34
  | 33 => 0x26ac0004dd8000000000000000031f3778000000c7cffb800000013549d526a9baa000000000000018f9ba0c7fad063e61d0fcfe8d09884e21310dc400000000000000c7c1c063fc6031f00e07e7f0604c0a6029916c44000000000000063e00731f00398f87833f3c1c3
  | 34 => 0x26ad3ab4ddb776000000000000031f37798ff5bcc7cffb9f9fdfb93569d5a4a92aa000000000000018f9bbcc7fade63061d0c0ce8d09ab4eac01004400000000000000c7cdde63fd6f00000e000070604d5a7560000000000000000000063e6ef31feb780000000000000
  | 35 => 0x482248890449100000000000000c6007063071831800386061c1824012004802400000000000000063000031800018c0000303000012009002401200000000000000031800018c0000c60000181800016ddb776dbb6eefffffffffffffe73e7ef39fef79cf9ff73f3fbf7
  | 36 => 0x51428d0a2851a00000000000000c80c806407a032033c06781ee06cb966e59324ccfffffffffffffe7067c3383de19c181e3030f0e124c9332499266000000000000031831e18c1e70c60c0f181878709044911208922000000000000018c00e0c60e306300070c0c3830
  | 37 => 0x6dbb6eedb76ddc0000000000000f78f7c7bc7de3de3c3e7879f1e6dbb6eedb76dddfffffffffffffe73e7df39fdef9cf9fef3f3f7ed6dd0002dba0000000000000000339f3ee000000ce7cff60000000b405a01680b40000000000000019ce000ce70006738000cfcc000
  | 38 => 0x410000082800000000000000000c00c0000000030033c00000000249926649324cc000000000000063063c3183ce18c181e3030f0e3ffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7dfdf6edbbbfffffffffffffff1ff8ff8ffc7fc787cf0f3e3c
  | 39 => 0x4a025009405a000000000000000c67000633800319c00067e6000249926649324cc000000000000063063c3183ce18c181e3030f0e104083020a146800000000000003003001801e00c00cf019e07b80820418000000000000000000001801800c00f0000000000000000
  | 40 => 0x4b365cd00401100000000000000c67c7be33f9dc0000380001c18259b2e680000000000000000000633e3df19fcee000000000000012cd00025ba0000000000000000319f1ee000000c67cff60000000944cb13299b66400000000000018ce0e7c67e33e3387f3cfcf9f3
  | 41 => 0x4b365cd96edbba0000000000000c67c7be33f9df19f3fde7e7efda59b2e6c9324cc0000000000000633e3df19fcef8c181e3030f0e12cd97364992660000000000000319f1ef8cfe77c60c0f18187870966cb9a008022000000000000018cf8f7c67f3b80000700003830
  | 42 => 0xfdfbefefb76dddfffffffffffffff8ffc7fc7fe3fe3c3e7879f1e36ddb776dbb6ee00000000000007bc7be3de3ef1ef1e1f3c3cf8f1b2adaab655b5500000000000003de0dd1ef1d68f7830e9e1e7468d806c01b00d8000000000000001ef0000f780007bc0000f0f0000
  | 43 => 0x6fbf7ef00000000000000000000f7ff7ffbffdfc000000000000037de0006ffc00000000000000007bffbfc000001efffffc0000001b80dc03701f8000000000000003dfc001efe000f7f0001fff8000c3061c1870e3c00000000000001e01e00f00f807807f80ff03fc0
  | 44 => 0x71c0000e3800000000000000000f80f800000003e03fc000000003881c6071438d000000000000007c06003e03c01f019e03fc0f701c20e283861c5800000000000003e00c01f01d00f803f01fe07780df7efdfbfffffc0000000000001effefff7ffbffbffffffffffff
  | 45 => 0x71c0000e3800000000000000000f80f800000003e03fc0000000038e000071c000000000000000007c07c00000001f01fe000000001c70a1438e102000000000000003e03e01900280f80ff018000800e383061c7040800000000000001f01f003800c07c07f803000200
  | 46 => 0x71c38f000000000000000000000f80f807c07e00000000000000038e1c78000000000000000000007c07c03e03f0000000000000001c70e3c000000000000000000003e03e01f01f8000000000000000e387001c7040000000000000001f01f00f800007c07f803000000
  | 47 => 0x71c38f041021400000000000000f80f807c07e00c00c001801d0038e1c78000008000000000000007c07c03e03f000000000000e001c70e3c104085000000000000003e03e01f01f8030030006007400e3871e000002000000000000001f01f00f80fc000000000003800
  | 48 => 0x71c38f0e3871e00000000000000f80f807c07e03e03fc07f81fe038e1c7861830e000000000000007c07c03e03f01e01e003c00f801c70e3c208106000000000000003e03e01f01f80c00c0018007800e3871e104083000000000000001f01f00f80fc06006000c003c00
  | 49 => 0x71c38f0e3871e00000000000000f80f807c07e03e03fc07f81fe03ce9e7a79d3cf400000000000007f07c43f83f21fc1fe23ff0ff21d72ebcbae5d7900000000000003e63e11f31f88f98ff09fe67f89eb975e5d72ebcbffffffffffffff31f08f98fc47cc7f84ff33fc4
  | 50 => 0x71c38f0e3871e00000000000000f80f807c07e03e03fc07f81fe038e1c7871c38f000000000000007c07c03e03f01f01fe03fc0ff01c70e3c000000000000000000003e03e01f01f8000000000000000e380001c7000000000000000001f01f000000007c07f800000000
  | 51 => 0x71c38f000000000000000000000f80f807c07e00000000000000038e1c7871c38f000000000000007c07c03e03f01f01fe03fc0ff01c70e3c000000000000000000003e03e01f01f8000000000000000e380001c7000000000000000001f01f000000007c07f800000000
  | 52 => 0x75ebafa49525540000000000000f98ff47cc7fa0c60c3a1819d1a3ae1d7875c3af000000000000007cc7c03e63f01f31fe03fccff01cf104078e000000000000000003e1fe0e00e007f80ff000000000e3871e1c70e3c00000000000001f01f00f80fc07c07f80ff03fc0
  | 53 => 0x75ebafa49525540000000000000f98ff47cc7fa0c60c3a1819d1a3af5d7d75ebafa00000000000007cc7fa3e63fd1f31ffd3fccffd1d7aebeb2d597500000000000003e63fd1f31fe8f18f0e9e067c68ebd75f492a4aa80000000000001f31fe8f98ff418c18743033a34
  | 54 => 0x7dfbefedb76ddc0000000000000ff8ffc7fc7fe3de3c3e7879f1e3cf9e7e49324cc00000000000007f07fc3f83fe18c181e3030f0e1e7cf3f3cf9e7e00000000000003f83fe1fc1ff0fe0fff1ff87ff0f3e79f924c93300000000000001fc1ff0fe0ff86306078c0c3c38
  | 55 => 0x7e8bf22fd17e440000000000000fff3047ff8423ffcc027ffe1027f65f997e8bf22ffffffffffffffff9c23ffc311ffe6013fff0811f80fc03f01f8000000000000003ffc001ffe000fff0001fff8000fbf7dfdf7efbf80000000000001ff1ff8ff8ffc7fc7ffcfff3ffc
  | 56 => 0x7f13f44fe27e880000000000000fffc087ff8843fff0047ffe2047fa9faa7f13f44ffffffffffffffffe443ffc521fff8023fff1023fb3fccff67f99ffffffffffffffffce1fffe18ffff3f0ffff878efd9fe67fa2fc880000000000001ffe70ffff0c7fff9804fffc204
  | 57 => 0xfffbffeff77fddffffffffffffffffffc7ffffe3fffc3e7ffff1e3ffc0007fb800000000000000007ffffe0000001fffe1f00000003fd5fd57fabfaafffffffffffffffff22fffe297fffcf17fff8b96feafeabfc4fd100000000000001fff917fff14bfffe008fffc408
  | 58 => 0x7e03f00fc07e000000000000000fff0007ff8003ffc0007ffe0003f01f807e03f0000000000000007ff8003ffc001ffe0003fff0001f80fc03f01f8000000000000003ffc001ffe000fff0001fff8000fc07e01f80fc000000000000001ffe000fff0007ff8000fffc000
  | 59 => 0x7e07f01fc07e000000000000000fff003fff801fffc0007ffe0003f03f80c80240000000000000007ff801fffc00f8c000030300001f81fc0520090000000000000003ffc00fffe00731800006060000fc07e01f80fc000000000000001ffe000fff0007ff8000fffc000
  | 60 => 0x7e23f88fc47f100000000000000fff0707fff183ffc0387fffc183f100007e2000000000000000007ff8380000001ffe01c00000001f81fc07f23f8880000000000003ffc00fffe007fff0f07fff8386fc0fe03f80fc000000000000001ffe007fff003fff8000fffc000
  | 61 => 0x7e23f88fc47f100000000000000fff0707fff183ffc0387fffc183f100007e2000000000000000007ff8380000001ffe01c00000001faafeabf55fd500000000000003ffcdd1fffd68fff30e9ffff468fd50001faa00000000000000001ffe6e80000007ff98740000000
  | 62 => 0x7eac101fd500000000000000000fff377803801fffcc3a00000003f560007eec00000000000000007ff9bbc000001ffe7fdc0000001faa0003f5400000000000000003ffcdd0000000fff30e80000000fd50001faa00000000000000001ffe6e80000007ff98740000000
  | 63 => 0x7f33fccfe67f980000000000000fffc787fff9c3fff03c7fffe1c3f980007f3000000000000000007ffe3c0000001fff81e00000001fabfeaff77fdd80000000000003ffcddffffd6ffff3fefffff7eefd5ff57b2adaa80000000000001ffe6effffeb7fbc1874f0f3a34
  | 64 => 0x7fb8000ff700000000000000000ffff7c0000003fffc3e00000003f9bfe6ff77fdd00000000000007ffe3dffffceffff9fefffff7edfcd0407f9800000000000000003fff1ee00e007fffc0f00000000fe67f99fccff300000000000001fff8f0ffff387ffe078ffffc38
  | 65 => 0x7ffd222fffa4440000000000000ffffff98c0423ffffff98181027ffed197ffd222fffffffffffffffffffce60311ffffffcc0c0811fff0003ffe00000000000000003fffffe000000ffffffe0000000ff77fddfeeffb80000000000001fffef8ffffbc7fff87cffffe3c
  | 66 => 0x7ffc000fff80000000000000000ffffff8000003ffffff80000003fff6aafffe44400000000000007ffffff39c52ffffffff0301021fff9113fff22200000000000003ffffff8c0210fffffff8180811fffd8a9fff9113fffffffffffffffffffce01487ffffffc0c0408
  | 67 => 0x7ffc000fff80000000000000000ffffff8000003ffffff80000003ffe0007ffc00000000000000007fffffc000001ffffffc0000001fff0003ffe00000000000000003fffffe000000ffffffe0000000fff8001fff00000000000000001ffffff0000007ffffff0000000
  | 68 => 0x7ffff01fffc8000000000000000fffffffff801fffffffe0600003fff2007ffe40000000000000007ffffff180001fffffff0300001fff0407ffe00000000000000003fffffe00e007ffffffe0000000fff8203fff00000000000000001ffffff007003fffffff0000000
  | 69 => 0xfffffffb224889ffffffffffffffffffffffffff38300460602043ffffffa48922200000000000007fffffffffffe6306010c0c0813ffffffda449117fffffffffffffffffffffffff39830086060408ffffffe00000000000000000001ffffffffffff80000000000000
  | 70 => 0xffffffffb76dddfffffffffffffffffffffffffffe3c3e7879f1e3ffffffc9324cc00000000000007ffffffffffff8c181e3030f0e1ffffffd25495500000000000003ffffffffffff31830e86067468fffffff24491100000000000001ffffffffffffe306008c0c0408
  | 71 => 0x7ffffff00000000000000000000ffffffffffffc00000000000003ffffff800000000000000000007fffffffffffe00000000000001ffffffc00000000000000000003ffffffffffff00000000000000ffffffe00000000000000000001ffffffffffff80000000000000
  | 72 => 0x7ffffff49525540000000000000ffffffffffffcc60c3a1819d1a3ffffffa40120000000000000007fffffffffffe6300000c0c0001ffffffc01004400000000000003ffffffffffff00000e00007060ffffffe00802200000000000001ffffffffffff80000700003830
  | 73 => 0x7ffffff49525540000000000000ffffffffffffcc60c3a1819d1a3ffffff802008800000000000007fffffffffffe00001c0000e0c1ffffffc01004400000000000003ffffffffffff00000e00007061ffffffed2a4aabfffffffffffffffffffffffff9cc18743033a34
  | 74 => 0xffffffffb76dddfffffffffffffffffffffffffffe3c3e7879f1e3ffffffc9324cc00000000000007ffffffffffff8c181e3030f0e1ffffffe41124400000000000003ffffffffffffc6000e18187060fffffff20090000000000000001ffffffffffffe300000c0c0000
  | 75 => 0x1fffffff6ddb7700000000000003fffffffffffff78f0f9e1e7c78fffffff24c93300000000000001ffffffffffffe306078c0c3c38
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x204081020000008408204202102103000600080000000000000001020408100000042041021010810818003000400000000000000000000000000000000000000000000000000000000000000000000007f01fc07e07e001f7f000bdf8007dbf0002fdf
  | 1 => 0x64c993244924918d1868c686344246428c8a1a28000000000000022448912249248848824424212212221444509140000000000000081020408000002102081080840840c00180020000000000000000000000000000000000000000000000000000000
  | 2 => 0x648992264924918d1048c684246345428e8a122800000000000003264c993249248c68c3463431a31a3a147450d14000000000000011224489124924424412212109109110a222848a00000000000000c993264c9249231a30d18d0c68c68e851d14345
  | 3 => 0x32eccbb32d92d8c6ac7c63473e31abe3c7451f3c0000000000000193264c992492463461a31a18d18d1d0a3a2868a00000000000000c99326489249231a30d18d0c68848c851914345
  | 4 => 0x64c993264924918d1868c686346347428e8a1a28000000000000000000000000000000000000000000000000000000000000000000081020408000002102081080840840c00180020000000000000000000000000000000000000000000000000000000
  | 5 => 0xa952a54a924924a648b2530a5929938527242c500000000000000448912244924921120490884248448429092122800000000000003b76eddbb6db6d6bd63eb5e39f5af5f1ebeb8f9e0000000000000152a54a952492494c9164a614b253270a4e4858a
  | 6 => 0xab52a54ab24924a6eab2534a5929bb9527252c50000000000000054a952a549249253245929852c94c9c29392162800000000000002a54a95224924929922c94c2964224a149490b140000000000000152a54a800000094c9164a614b00004000800100
  | 7 => 0x11204401120900a50a60528610294283050518100000000000000076eddbb76db6dad7ac7d6bc73eb5ebe3d7d71f3c00000000000003366cd9b36db6d4ad436a5631b52b531ea6b8d9e0000000000000152a54a952492494c9164a614b253270a4e4858a
  | 8 => 0x11204401120900a50a605286102942830505181000000000000000890220089048052853029430814a14182828c080000000000000055a3548d5a6d26d66d936b3949b59b1cb636e4ca0000000000000224088022412014a14c0a50c205285060a0a3020
  | 9 => 0x11204401769b49a50a605286102f76d72dadb93280000000000000890220089048052853029430814a14182828c080000000000000044800005da4002942980001000bddb5ca08040000000000000000224088022412014a14c0a50c205285060a0a3020
  | 10 => 0x162c5831628a08b84ba25c26612e12f505e819a000000000000000992260899048056a5712b531895a95982b28c480000000000000044b310cc4a6426942f9b4a19cda50b9cb41466ca000000000000022408803765b254a14c0a50c2077b736ae6eb4aa
  | 11 => 0x1bb56e55bb2d92ef6eeb77b6b5bbdbbb57775ad500000000000000bb66e99bb4da4deedf36f7739b7bb7b96f6dcd9400000000000005db20005da4002f76f9a001000bddbdca080400000000000000002e80ba02e816817ba080bdd4205ee8240bdb5020
  | 12 => 0x1bb50001bb2000ef6eeb0004003bdbbb5020100000000000000000dc03700dc06c077b0203bd9081dec0903bba4080000000000000068d1a1468c3043a13a89d09a84e84ee41dc06b0000000000000003362cc8b365b25ce5cd2e72d29739716ae2eb4aa
  | 13 => 0x1ffdff77ffbfdbffffeffffef7ffffff7ffffbf780000000000000ddab72add96c977b775bbdb5addedddabbbad6a800000000000006ed5b9566cb64bbdbbaddedad6e72ead5d5d6b540000000000000376adca8000001deddd6ef6d6b00004000800100
  | 14 => 0xfffffffffffffe44a91aa44d26d10911488494a442444a888a52affffffffffffff22548d500201208488a4424a5200000400002043fffffffffffff9108462111099042404021242010900202229021fffffffffffffc004011000804800002000021000000100000810
  | 15 => 0xfffffffffffffe89322cc00402442241921118c800000800004087fffffffffffff22548d522693688488a4424a5221222544452957fffffffffffff993a66e99349b463465a31a5ad18d1d2a3a296abfffffffffffffcc9d3374c9a4da31a32d18d2d68c68e951d14b55
  | 16 => 0xfffffffffffffee1c38f08104305845822c21e1100128025006c07fffffffffffff70e1c782041142c22c11610f0820032006402d03fffffffffffffb36ecfbb37dbfd4ad476a5673b52b533ea6b9dbffffffffffffffd126459912c96c844832422319211211a4248c9a
  | 17 => 0xfffffffffffffee9f3afc8964b65a659b2d31ed908928d25246cd7fffffffffffff72f5cfd72eb3eac6acb5634f5ab1abe557c53f57fffffffffffffb97ae7e91349b563565ab1a7ad109192a32296abfffffffffffffdc3871e1c30c70b08b045843c22c22f805f00fc0
  | 18 => 0xfffffffffffffeecabbaaecd6ed5af114ad794a56bc54aafae52affffffffffffff76fddff76fb7fad7acfd6bcf7eb5ebe7d7d73f7ffffffffffffffbb7eeffb37dbfd6bd67eb5e7bf52b5b3eb6b9fbffffffffffffffdd3e75f9d3cd7cb4cb365a63db2d32f9a5f48fda
  | 19 => 0xfffffffffffffeedfbbfe44d26d5af59fad79efc42464a8c8a5aaffffffffffffff76fddff0020122d7acfd6bcf7e00010402002443fffffffffffffbb7eeff80000016bd67eb5e7bf00008001000201fffffffffffffdda67799dacdecb5e8325af3192d7a31a5f5cc9a
  | 20 => 0xfffffffffffffeedfbbfeedf6ff5af59fad79efd6bd7cfafae7efffffffffffffff76fddff76fb7fad7acfd6bcf7eb5ebe7d7d73f7ffffffffffffffbb7eeffb37dbfd6bd67eb5e7bf52b5b3eb6b9fbffffffffffffffddbf77fd12c96cb5eb3f5af3dfa11251a4a48d9a
  | 21 => 0xfffffffffffffea972adca964b64a649b2531ad929938d27246cd7fffffffffffff449916644b25b21120c9088c648448469092326bfffffffffffffbb7eeffbb7dbfd6bd67eb5e7bf5af5f3ebeb9fbffffffffffffffddbf77fc89a4dab5eb3f5af3df8848c951914b55
  | 22 => 0xffffffffffffff1004401100900a50040528210294002050508107fffffffffffff76fddff76fb7fad7acfd6bcf7eb5ebe7d7d73f7ffffffffffffffbb7eeffbb7dbfd6bd67eb5e7bf5af5f3ebeb9fbffffffffffffffddbf77fddbedfeb5eb3f5af3dfad7af9f5f5cfdf
  | 23 => 0xffffffffffffff1224489124924a50a7052871829428385051c187fffffffffffff993264c99249256a5792b539c95a959c2b28e4c3fffffffffffffc48912244924929429c14a1c60a50a0e14147061fffffffffffffe20489122092494a00a0a506305280050a0a1830
  | 24 => 0xffffffffffffff56ad5ab56db6db59b74dacf5a6d66c7ad8dbd3affffffffffffffab12ac4ab25b25acd382d678c16b341c2c6de0c3fffffffffffffd52b56ad536db6d645536b2d69b5911ab636b4ebfffffffffffffead5ab56adb6db6b36e9b59eb4dacd8f5b1b7a75
  | 25 => 0xffffffffffffff62c58b1628a28b84ba25c27612e12f505e81da07fffffffffffffbb76eddbb6db6deedfb6f77bdb7bb7bd6f6dedd7fffffffffffffd5ab56ad5b6db6d66dd36b3d69b59b1eb636f4ebfffffffffffffead5ab56adb6db6b36e9b59eb4dacd8f5b1b7a75
  | 26 => 0xffffffffffffff76eddbb76db6dbddbf6deef7b6f76f7adedbdbaffffffffffffffbb76edd0000005eedfb6f77bda00010002000403fffffffffffffddba0005db4002f76fda001000bddbdea0804001fffffffffffffee80ba02e816817ba080bdd4205ee8240bdb5020
  | 27 => 0xffffffffffffffdfbf7efdffffff7bf7dfbdfdefdefcfff9fff7fffffffffffffffcd9b366cdb6db73973cb9cbce5ce5c5eb8baf2ebfffffffffffffd5ab56ad5b6db6d66dd36b3d69b59b1eb636f4ebfffffffffffffe24489122492494a14e0a50e305285070a0a3830
  | 28 => 0xfffffffffffffffc07f01fc0fc0fff0407ffa103ffc1207ffe8107ffffffffffffffffffffeffffffffffffffffffef7f7ffeffffffffffffffffffffcf9f3e7cf3cf3f53fc9fa9fe4fd4ffe1ff47fe1ffffffffffffffc78f1e3c71c71f09f44f84fc27c27fa0ff03fc0
  | 29 => 0xfffffffffffffffffffff124924ffffffffffffe942a385451c987ffffffffffffffffffff0000007fffffffffffe00010002000403ffffffffffffffffe0007ffc003fffffe001000ffffffe0804001fffffffffffffffbffffffbffffffebbffff7fffffafdffffdfff
  | 30 => 0xffffffffffffffdfbf7efdffffff7bf7dfbdfdefdefcfff9fff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffff7bfbfff7fffffffffffffffffffffffffeadb6dbffffffffffffdacdcf5b9b7b75
  | 31 => 0xffffffffffffffe7ef9fbe7de7df8dfb6fc6feb7e37fdaff8bfeafffffffffffffff1e3c78f1c71c7c27d13e13f09f09fe83fc0ff03ffffffffffffff8f1e3c0000003e13e89f09f8400008001000201ffffffffffffffc780003c70001f09f440008007c27fa00402000
  | 32 => 0xfffffffffffffffcaffabfcdfedfff154fffb5a7ffc56afffed3afffffffffffffffe03f80fe07e07ff8203ffd081ffe0903fff4083ffffffffffffffdfbf7ef5f7df7f77fdbfbbfedf59fbebf76ffebffffffffffffffefdfbf6adb6dbfbbfedfddff6dacdcf5b9b7b75
  | 33 => 0xfffffffffffffffff8001fff000ffffff8004003ffffff82010007fffffffffffffffdfff7ffffffffffbeffffef7fffefffffffbfffffffffffffffffcdff37fdbfdbfff9e5fffe72fffe6f5ffff975fffffffffffffffbffffffbffffffebbffff7fffffafdffffdfff
  | 34 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffef7f7ffeffffffffffffffffffffffffffe6db6dbffffffffffffe72eaf5d5d7b75ffffffffffffffffffffc000001ffffffffffff80004000800100
  | 35 => 0xffffffffffffff9a266899a4da4e72a7073971839ca8387175c187fffffffffffffcc9b366ccb6db73922cb9c9ce5ce4856b8ba72ebfffffffffffffe60198066036039c8101ce4840e720081c5d2041fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 36 => 0xffffffffffffffa3468d1a30c30e84ea27427a13a13b907701ec07fffffffffffffcd9b366cdb6db73973cb9cbce5ce5c5eb8baf2ebfffffffffffffe6cd9b366db6db9cb9e5ce5e72e72e2f5c5d7975ffffffffffffff366cd9b36db6dce5cf2e72f39739717ae2ebcba
  | 37 => 0xffffffffffffff9b366cd9b6db6e72e7973979cb9cb8bd7175e5d7fffffffffffffddbb76eddb6db77b77dbbdbdeddedddebbbaf6ebfffffffffffffeedc0006ed8003bdbbec001000ef6eef40804001ffffffffffffff700dc03701b01dec080ef642077b0240eee9020
  | 38 => 0xffffffffffffffe3c0001e38000f84fa20004003e13fd002010007fffffffffffffefdfbf7effffffbdfbefdefef7ef7e7ffcfffbfffffffffffffffeeddbb76edb6dbbdbbeddedef6ef6eef5ddd7b75ffffffffffffff366cd9b36db6dce5cf2e72f39739717ae2ebcba
  | 39 => 0xfffffffffffffffc07f01fc0fc0fff0407ffa103ffc1207ffe8107ffffffffffffffdfbf7ecdb6db7fb7fdbfdbfedce5d5ebabaf6ebffffffffffffff8f1e3c78e38e3e13e89f09f84f84ff41fe07f81ffffffffffffffc78f1e0000001f09f44f84fc200004000800100
  | 40 => 0xfffffffffffffffffffff56db6dffffffffffffed66e7adcdbdbafffffffffffffffffffff0000007fffffffffffe00010002000403ffffffffffffffffe0007ffc003fffffe001000ffffffe0804001fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 41 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffef7f7ffeffffffffffffffffffffffffffe6db6dbffffffffffffe72eaf5d5d7b75fffffffffffffffffffffbffffffffffffffffffbdfdfffbfffff
  | 42 => 0xffffffffffffffdfbf7efdffffff7bf7dfbdfdefdefcfff9fff7fffffffffffffffefdfbf7effffffbdfbefdefef7ef7e7ffcfffbffffffffffffffff7efdfbf7fffffdefdf7ef7f7bf7bf3ffe7ffdffffffffffffffffbb7efdfbbffffef6abbf7b7bdfbda9dff3fdeff
  | 43 => 0xffffffffffffffffffffe000000ffffffffffffc00020004000807ffffffffffffffffc000fff8007fffffc002001ffffffc1008003fffffffffffffff01fc07f03f03ffc101ffe840fff0481fffa041ffffffffffffffc78f1e3c71c71f09f44f84fc27c27fa0ff03fc0
  | 44 => 0xffffffffffffffe3c0001e38000f84fa20004003e13fd002010007ffffffffffffff1e3c78f1c71c7c27d13e13f09f09fe83fc0ff03ffffffffffffff8f1e3c78e38e3e13e89f09f84f84ff41fe07f81fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 45 => 0xffffffffffffffe3c38f1e38430f84fa22c25e13e13fd027016c07ffffffffffffff1e1c78f1c1147c27d11612f09f09fe80740ad03ffffffffffffff8f0a1478e1043e13e88909284f84ff409c04b01ffffffffffffffc783063c70411f09f441848c27c27fa01d02340
  | 46 => 0xffffffffffffffe3c78f0810430f84fa27c27e1100128025006c07ffffffffffffff1e3c782041147c27d13e13f0820032006402d03ffffffffffffff8f1e3c0000003e13e89f09f8400008001000201ffffffffffffffc78f1e3c71451f09f44f84fc27c27fa0bd03b40
  | 47 => 0xffffffffffffffe3c78f1c38e38f84fa27c27e13c03ed07d81fe07ffffffffffffff1e3c78c186187c27d13e13f09c01d483a80f603ffffffffffffff8f1e3c50a28a3e13e89f09f84b00b9417207681ffffffffffffffc78f1e2041041f09f44f84fc25005420a803900
  | 48 => 0xffffffffffffffe3c78f1e38e38f84fa27c27e13e13fd07f81fe07ffffffffffffff1e3c78e1c71c7c27d13e13f09e01f683ec0ff03ffffffffffffff8f1e3c70e38e3e13e89f09f84f00fb41f607f81ffffffffffffffc78f1e3061861f09f44f84fc27007520ea03d80
  | 49 => 0xffffffffffffffe3e78f9e3ce3cf84fb27c27e93e13fd87f81fe87ffffffffffffff5ebd7af5d75d7d37d5be9bf2df4dfeabfd2ff2bffffffffffffff9f3e7cf9e79e7e37e9bf1bf8df8dff4bfe2ff8bffffffffffffffc78f1e3c71c71f09f44f84fc27c27fa0ff03fc0
  | 50 => 0xffffffffffffffe7ef9fbe7de7df8dfb6fc6feb7e37fdaff8bfeafffffffffffffff3f7cfdf1e71e7c6fdb7e37f5bf09fec3fc0ff43ffffffffffffff9fbe7e91349b7e37edbf1bfad109192a32296abffffffffffffffcfd2357cfa4dbf1bf6d109a94fc6ffb51516a55
  | 51 => 0xffffffffffffffefffbfecdf6fffaffbffd7fefd4ad6cfadae7effffffffffffffff5fbd7ef5f75f7d37ddbe9bf6df4dfeebfd2ff6bffffffffffffffafdebf22592dbe9beedf4dfb64224a349491b35ffffffffffffffd7e459bd7c96df4df76422b197d37fba464ac9a
  | 52 => 0xfffffffffffffff7efdfb56db6dfddff6feeffb6d66e7adcdbdbafffffffffffffffbf7efdfbefbefeeffb7f77fdbfbbffd7fedffd7ffffffffffffffbfeefffaf92dbebfefeb5f7bffa6ff749c95b35ffffffffffffffdfff7ffdffdfff5ff7ffaffdffd7ffbfff5ffdf
  | 53 => 0xfffffffffffffffffffffdffffffffffffffffffdefefffdffffffffffffffffffffbf7efdfbefbefeeffb7f77fdbfbbffd7fedffd7ffffffffffffffdfbf7ef5f7df7f77fdbfbbfedf59fbebf76ffebffffffffffffffefdfbf7afbefbfbbfedfddff6facfdf5fbb7ff5
  | 54 => 0xfffffffffffffffffffffdffffffffffffffffffdefefffdffffffffffffffffffffffffffeffffffffffffffffffef7f7ffeffffffffffffffffffffefdfbf7efbefbfdbfedfedff6ff6fff5ffd7ff5fffffffffffffff7efdfb36db6dfedff6ff6ffb739757aeaebdba
  | 55 => 0xfffffffffffffffc8ff23fc9fc9fff144fffa527ffc562fffe932fffffffffffffffe03f80fe07e07ff8203ffd081ffe0903fff4083fffffffffffffff01fc07f03f03ffc101ffe840fff0481fffa041fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 56 => 0xfffffffffffffffd17f45fd2fd2fff4497ffa94bffd1a57ffea557ffffffffffffffe03f80fe07e07ff8203ffd081ffe0903fff4083fffffffffffffff33fccff27f27ffc71bffe9cdfff1d8bfffa6cbfffffffffffffff99fe67f93f93ffe38dfff4e6fff8ec5fffd365
  | 57 => 0xfffffffffffffffe07f01fe0fc0fffa607ffe103ffe9307fff8107fffffffffffffff00000ff00007ffd300002001fff49801008003fffffffffffffff55fd57f4bf4bffd32dffead6fff4e95fffab55fffffffffffffffaafeabfa5fa5ffe996fff56b7ffa74afffd5aa
  | 58 => 0xfffffffffffffffd37fcdfd6ff6fff4597ffb9cbffd1ad7ffee5d7ffffffffffffffe57fd5fe6ff6fff8aa7ffdad3ffe2b57fff69d7fffffffffffffff2bfeaff13f93ffc553ffed69fff04a1fffb061fffffffffffffff84ff13f89fc9ffe0a0fff6307ff8250fffd830
  | 59 => 0xfffffffffffffffdffffffcdfedfff5dffffbfffffc76afffedbafffffffffffffffefffffccb6db7ffaeffffdfffce4956baba76ebfffffffffffffff7ffffd536db7ffd77fffefffb5919ab736b6ebfffffffffffffffb7ffdffbffffffeabbfff7bdfffabdffffdeff
  | 60 => 0xfffffffffffffffe27f89fe4fe4fffa707fff183ffe9387fffc187fffffffffffffff10000ff20007ffd380002001fff49c01008003fffffffffffffff7ffffff7ffffffd77fffeffffff5fbffffbffffffffffffffffffbffffffadfedffebbffff7fffffa75afffddba
  | 61 => 0xffffffffffffffff37fcdff6ff6fffe797fff9cbfff9bd7fffe5d7fffffffffffffff98000ffb0007fff3c8002001fffcde81008003fffffffffffffffabfeaffb7fb7ffedd3fffd69fffb5ebffff4ebfffffffffffffffd50003fda001fff6e90008007ffdaf50402000
  | 62 => 0xfffffffffffffffffbbfffff4b6ffffffad7deffffffffa7256cd7ffffffffffffffffc000fff8007fffffc002001ffffffc1008003fffffffffffffffee8b37ffd2dbfffdf6845632ffff7fe8c95935ffffffffffffffff70003ffe001fffefb0008007fffbff0402000
  | 63 => 0xffffffffffffffff37fcdff6ff6fffe797fff9cbfff9bd7fffe5d7fffffffffffffff98000ffb0007fff3c8002001fffcde81008003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffbdfdfffbfffff
  | 64 => 0xffffffffffffffffb8001fff000ffff7d8004003fffdff82010007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffd92dbfffffeb5f7bffffeef49c95b35ffffffffffffffff7ffdffffffffffefbffffbdffffbffffffeff
  | 65 => 0xfffffffffffffffff9123fff249ffffff884c427ffffff8a8b122fffffffffffffffffc000fff8007fffffc002001ffffffc1008003ffffffffffffffffe0007ffc003fffffe001000ffffffe0804001ffffffffffffffff7ffdffffffffffefbffffbdffffbffffffeff
  | 66 => 0xfffffffffffffffff8089fff024ffffff8005083ffffff82014087ffffffffffffffffd52afffa497fffffd29a52dffffffd392962bffffffffffffffffe8917ffd24bfffffe845212ffffffe8c94915fffffffffffffffff0003ffe001ffffff0008007ffffff0402000
  | 67 => 0xfffffffffffffffffb8f1fff430ffffffac25e13ffffffa7016c07ffffffffffffffffd9f7fffb7fffffffd4aee77ffffffd5d7bb7fffffffffffffffffe8b37ffd2dbfffffe845632ffffffe8c95935fffffffffffffffff2357ffe4dbffffff109a94fffffff1516a55
  | 68 => 0xffffffffffffffffffffffffdb6ffffffffffffffffffff775edd7fffffffffffffffff366fffedb7ffffff9cbce5fffffff9baf2ebffffffffffffffffeefffffd2dbfffffeb5f7bfffffffe9c95b35fffffffffffffffff77ffffe4dbffffff5afbdffffffff1d16b55
  | 69 => 0xffffffffffffffffffffe000000ffffffffffffc00020004000807ffffffffffffffffffff224924ffffffffffffe21232146450d17ffffffffffffffffffff8000003ffffffffffff00008001000201ffffffffffffffffffffc000001ffffffffffff80004000800100
  | 70 => 0xfffffffffffffffffffff120900ffffffffffffe942a3054518907ffffffffffffffffffff8904807ffffffffffff4a15182a28c483ffffffffffffffffffffd5a6d27ffffffffffffb59b9cb736e6cbffffffffffffffffffffd124925ffffffffffffa11250a4a4858a
  | 71 => 0xffffffffffffffffffffecdf6ffffffffffffffd4ad6cfadae7effffffffffffffffffffff44b25b7fffffffffffe8449469292366bffffffffffffffffffff91349b7ffffffffffff109192a32296abffffffffffffffffffffc008049ffffffffffff80004100800910
  | 72 => 0xfffffffffffffffffffff56db6dffffffffffffed66e7adcdbdbafffffffffffffffffffffaa6db6fffffffffffff6b23356e6d6dd7ffffffffffffffffffffd5b6db7ffffffffffffb59b9eb736f6ebffffffffffffffffffffe249249ffffffffffffd285470a8a3930
  | 73 => 0xfffffffffffffffffffffdffffffffffffffffffdefefffdffffffffffffffffffffffffffeffffffffffffffffffef7f7ffeffffffffffffffffffffffffffe6db6dbffffffffffffe72eaf5d5d7b75ffffffffffffffffffffeadb6dbffffffffffffdacdcf5b9b7b75
  | 74 => 0xfffffffffffffffffffff9b6db6fffffffffffff9cbabd7575edd7ffffffffffffffffffffcdb6db7ffffffffffffce5d5ebabaf6ebffffffffffffffffffffe693693ffffffffffffe72a8e1d5d7261fffffffffffffffffffff32db6dfffffffffffff39255aeae9dba
  | 75 => 0x3fffffffffffffffffffff7ffffffffffffffffff7bfbfff7ffffffffffffffffffffffffffbffffffffffffffffffbdfdfffbfffff
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x6eaccf44946ea6cc047459a08dc4546eacce4524
  | 4, 0 => 0x77ae12264292b816891321495d4b959a6916a9141200f85256eb696660292b7598b9539ed60add5e9b88cadd6c2ccf43b56e9f4f86e1dab75b6b33d1495badb59974a4ad348a08f85256eacd4c64242bc16691409495e0b748990a4add6daccdc525782cd3c64292c15bac33d1255baa74d9908ead359a08dc52596b75665d252c15869f3011d628f261aa8e8add67accba5256eb25666e292c51e8c34d2116290575a74deadd59a9cc84756ea00f86e292c51bab3389055bad759974a4b056ea74c0475
  | 4, 1 => 0x375b09b301495bad4599b8a4add6aaccdc5256eb0d0e6e22ab7572b33794960add6117494b14829cce041591b75666e232b7572b33d1055bad3599b8a4b056eb0ce4525
  | 5, 0 => 0x82b75869a451499bac259aa8ba5268a415ba9d30101a0add6db0cc05268a415ba70379499bad959a98c852682b75007e37149a0add61a20de5268a374fc7c370eda55056eb0cde5266eae566aa371499bad659a45164f675b01669132149a0add61a68f052682bc1869140949a0add3f1b8c84f68a3a986b34d22da0add5c9f8dc3b66eafd66913d9499bac059a9cc84068a435ba9d30101a0add56244c85168a415ba7a38105a29056e9c0ba41676b75709132149a55056eb0cf44168a415ba7e378ed9bab959a44a421678345869132149a0aef5b244c85268a375429d30101a22f05ba44c8526
  | 5, 1 => 0x93415bac3379499d6bb59a44c852675ae566913d949a0add6c30cf43b68a431d4c34d22d9d6bd59a44c852696415d4c34d22d9bac0599b8c852687bc18691321499bab959a451641682b0d3e60269019babb59a9cc84066eae566a73d901a28dd61accf441692c15bac337949a29056e9f8dc4167db75869132149a0add6db0cf45268a375665d22105a47056e9f8dc3b66eaf566a732101922823e9f0c852682b759ca732141a29056e9c0dc3b68a3a9869a45a1da0ac356a44c85166ead9228b3213d9b0c350a7cc852682b7586a6321219bab959a69165266eae566913d0ed9ba91459f4f83b6
  | 5, 2 => 0x82b7586a33d9499bab9599ecdc5268a4153e9d3d949a0add6d30cba526783756e9132149a28dd61a1cde5268a3c986aa2d949a0add3f1b89a3b66eaf5666e32149a0aea61ae5348b66eae5665d29105a0add619d8de5268a30d429f3d949a29057630d348b66eae566a730101a0ac348a25043b65ca7d369132149a28dd599b8883b682b7586a43d949a2905551cce05268a4153e9d301019bab93e1b8c85266eae566aa3d149a29057532d348b66eb0d2289438eda28fe61a34f652682b75b4c3301499bac3439b89a3b696b75b8b32e949a0add619e8ec4168a37586b337949a290575269167e6
  | 5, 3 => 0x8a415bacb37949a47056eb0cdc4668a415d8c3551e9a0add61ae4f44166eb6186a130149800f05ba44c852582b759ac330149a3f056eb0cf44168a37590c34d22d9babe599b8c852691c15d4c34d22da29054fa74c841682bad86a7511ed9bab9599b8a43b68a415ba7e379499e0b348990a44368f415d6c3539eda290e6eb0cde52695415bace30149a0add65a45145268a431bac337949a5b056eb0cde52696415bac3379499bab653244c85268a415d6c3539bda02dd61a44c85268a415d4c34d1e9a290561a08de5268a415ba7e2e905a290e6eb0cf441682b7522893f0eda5b056eb0cf4416
  | 5, 4 => 0x82ba9869a45935a0add6b2f4dc526782dd226429141a290575b0d348b682b75aac337149a28dd59a74c04066eb01669a32149972b3411b8c85268a415869a45a0d9d4b959a45163b68a415d8c3379499bac059a44f652682b75869a459459babc59aa8ba5268a415d47e370eda0add3f1f4dc3b66eae5667b2e949a14e461a44c852690c15ba9d30101a470575b0d4e7b68ec15ba7e370eda29056eab0ba41695375b2b330149a3d056eb0cde52682b75869a45941a0add61ae4de5267830d6e9132149a3f056eb0cde52682b75867729105a29057630cf44166eb0166aa2e949a0a9f4f274c8526
  | 5, 5 => 0x8a415bad0379499bab948a2cf83b682b75866f29135a0add441f8dc3b695415ba7e370eda0add61a95164168a415d0c3551e99ba7d3e1b8c85268a415bad03d105a29057530d348b66eb0d429130141a290575b0d547a682b75867a26905a0ac344208dc3b682b75949145149a0add61aa8f44e682b75867b3b949a0add61a69164f682b61869f301499bac34421cdc3b66eaed66913d949a0add61aa8f45168a375867537949a0add61aa8f45068a415ba7f370eda29056eab0dc3b68a375867a3a905a290d6eb394e7b682b75a8c3371499bab548990a419682b7586aa3c149a29057430d348b6
  | 5, 6 => 0x5cacd228b410eda3f056eb40ba52682b0d3e9130141a5b056eb0cba4a682b759ec32e949a29056eb0cde5268a415867337949a5b056eb40ba52690415bac337949a28c3551d4e65268a415bac338905a0add6e308ba5268a415bac33d105a2905619e8e64168a415bac3541e9a41056eb0cf44168f415bace30149a290575b0cde5266ea4516803e1499bab959a44ca52682bad86a53d9499bac357244c851682b7586aa3c949a29056e9f8c0406
  | 6, 0 => 0x82b8d86913214830ef46eb0d22642913de290575245167e1dbc8e0add619ecdc52782b75228b3f1f476f1482b75968b370ede54dd61a9d4264203c15bac34d22d103b78a415d4c337190a4f146eb0d547a3a949e55056eb0d348b1dbc51bac3551d4ba52782b7586b95399082f1d82b75228b3f0ede550575b0d4e64203c520add61aacba5278a3d1bac337190a4f14863a98691458ede290d6ea44c85215bc520add61974a41d78a3750e7e37190a4f1482b75869129085e0add51a752264293c8dd6c359a44c85278a415bac33d17482f2182b75866029101e4f0d6eb0d227b293c7e0add61a9cc84178ec31bac348a2c76f056eb0d7c6e32149e0add61aa9228b28bc15bac35c990a4307
  | 6, 1 => 0x82b7586b9459b876f1482b75867a37949e47056ea752260293c520add619bcba5278a415d4cb48a2c76f056eb0d54a632149e55056ea9d3a64203c51bac348a1cc25278a415bad048a2c82f1482bb186a732105e28dd61accc052203c760add65a45163b78a415baac4899082f056eb0d80aa2e949e54dd61acd2260293c8e0add61a9cf65278a419bcc348990a4f2a86b7586a732101e28c3552450e82293c520ade61a9cc84078cc15bac34894842f057230d226429065e55056eb0d345d293c560add62244c85278a415bac3459bc76f056eb0d228b26905e0add61aa8c05226bc520a823f1b8c852792415bac348994a4f056eb0d4e7b26901e0add61a9d446420bc8dbac350a44c0527
  | 6, 2 => 0x91c15bac33714876f2a6eb0d6691458ede3d056eb0cf65d293c158691351a0c85276eb0d728737190a4f147f3758691458ede29056eb38f66e293c15bac35c9ecba5278a3758691459f076f2782b75867b37149e28de61a85226429380229056ea74c040682ba5869132148a0f146eb0d54a130149e550d75b0d2264293c15e0c353a44c850782b7586aa2e948a0f2a82b75b2c330149e28dd61a9d427b203c15dec348990a44278a415bac347180a4f1482b7586aa3d101e29056eab12260293c8e0aea61a68c85278ec15bacb48974a4f056eb0d166e3213de43056eb0d3460293c520aeb61a9cf640790415bac3489e876f0548a08fc7d32149e0aeb61a44f65226bc520add61aa8dc527
  | 6, 3 => 0x82b7586aa2e9489cf1482b75869d30101e29036eb0d545d293c5186ae56a44c852791c15bac35399082f057130d228832149e29056eab1228b1dbc520aaa48a08fc5278a415bac35818080f1482b793a9132149e0add61b013464293c1586b9411b8c85278a37586b34d180a4f1482b75549d30149e29056eb0cf46e1dbc51bac359a44ca5278a415baa74e9ec80f056eb0d545d29145e29056eb394e7b293c15bac3551e8a44d795431bac34d190a4f2382b758664290c1e0aea61ae5228b1dbc9e0add61a9cf652782b7586c0489eca4f1482b75866e29105e29056eb0d348b293c51f4dd619b8c85278a415bac3489e876f1486b7586a73d901e0add61af1545d293c520ac3489e8e63b7
  | 6, 4 => 0x8a415bac3539ec80f146eb0d669a458ede29056eb0cde52203c15bac3489eca451782b75869244190a4f1475b0d66a732101e55056eb0d2464293c520ae861aa8ba52782b7586aa48a2c9ef1482b75a05d29105e29057530d348b293caa0add65a68c852791ba986b348990a4f1482ba986913d0eddbac359a44c8520cbc51bac355284ba52790b7586b348980a4f147530d2264290cde0add61a68c852283c520aeb61aa8ba5278ec15bac34d22ca4f1d82b7586913d0ede3add61a44c85219bc15bac32e9489a4178fc39bac348990a4f1482b75626e32149e29056eb0d3463293c521aeb61a44f652782b7586a73013480f1461a45047c32149e29056ea44a42b10bc520add489f8c2527
  | 6, 5 => 0x95415869145a0876f1482b7586a745905e290d6eb0d4e60203c51ba7e3e1b8c852791b75868737190a4f056eb0d226428021e0add61a9cf65226bc15dec353244c85278a415bac3551483ef14873b1869132149e29056f3112264293c51bac359a68ba5278a415baaa4e974a4f2d6eb0d66aa2e949e29056eb0d166e20bc41bac353244c85276eb0d228b4421c76f056eb59869145149e28dd61a9d4260203ca9bac348a2d0e3b78a415ba9d4898080f2d82bb1869132149dbac350a44c05226bc1586a24fa44c05278a37586913a980a4f2382b75868b370ede0add619ecdc5226bc520aeb61a9cc04078a415589141190a4f1482b75866022101e29056eb0d228b20bca224dd61a44c8527
  | 6, 6 => 0x8a435bac33d9b8a4f1582b79869132149e28dd61a9d427b293c520add4ea44f65278a415227338190a4f1482b7586aa3d149e0add61a44c052283c520ac3551e8e652782b753a9c48980a4f2c6eb0d669a32149d86914421d0464293c520add61a68de5279530d228741190a4edd48a2cfa7c32149e470561a08dc64293c51bac35729cc84078a37586a14d190a4f147b375866e32149e0ac351a7d2264293c520ae861a44f65278a415d6c33d9b8a4f1482b754e9d30101e290575b0d3464293c820add489c0c852782b753a91301489af2d82b75589132149e41056eb0d547a293c29bac348990a419782b7586c048980a4f0561a451688410ede28dd61a85227b293c520add61a80c8407
  | 6, 7 => 0x8a3d1bac355174a4edd61acd228932149e47056e9f8dc64293c520add53a74f65278a415bac33d14882f1482b75865d29105e290561a6916821dbc8e0ac34fa44c05278a415bac35398080edd61a44c85228095e39057430d2264293caa0ac353a7cc84078a435bac3539eca4f056eb0d2289290ede29056e9e8e064203c7e0aec61a44c852791415bad248990a4f056ea4516883f0ede55056eb0cf464203caa0add48a2cfc3b782b7586642913460f1482b759c7b2e949e29056e9c0dc64293c15bac360245163b793c15bac33d974a4f1482b753a9a32149e29056eb0d505d293c520add61a68d652782b75866e2913476f2a863758691458ede41056eb0cba5220bc15bac35da44f6527
  | 6, 8 => 0x8a415bac3371b4a4f146eb0d4e8732101e29056eb0d227a30bc5218dd61a68ba52782b7586bd48980a4f1482b7586aa2f149e290561aa93e60293c51f0dd61a44f652782b7586b048990a2f1e82bad9c9132149e28dd61a9d426420bc520ac348a2d063b78a415ba9d4899082eef61acd22642913de29056eb0cf67a203b75869143990a45078a30d429f3214880f056eb0d446029101e29056eb0cf66e293c152288411f8c85278bc21bac348990a4f2a61a853e9132149e550548a08fc64293c520aea48990a43178e42dbac348990a4f1e82b75866029101e3b056ea44c85218bc520add61a44762f796415bac34d22c76f056eb0d726029101e55056eb2d228b1dbc15bac348a2ca03b7
  | 6, 9 => 0x82b7586bd48a2c76f1475b0d228732149e0ac3411b8c85226bc15bac351268c05278a415bac34922c76f1482ba18691458eddbac348a250e64293c51bac3571b8c852782ba986914593476f1484b8d869132149e29056eb2d348b1dbbb5bac359a44c852782b7586b94d180a4f2a82b759c913d949dbac353a852264283c15bac355220dc5278a415baa74e99082f056eb0d729132949e55056eb0d546e293c520add61a2cba4178a415d6c348a2c76f147a375869a32149e28c359a4516821dbc51baa74ea6cc840791c15d4cb48990a4f056eb0cf65d29135e29054fa74c852203c15bac348a2d123b78f37586b3489eca4f2a82a7d3a9132149e28f46eb0d227b293c5e0add61a48c8527
  | 6, 10 => 0x96c0dbac348990a4f2382bad9c9132149e3b056eb2d228b293c15d6c353a88c84078f37586a75099080f1482b75227b290ade290561a490464293c51bace48990a42d78f415d6c35399080f056eb0d829a32149e29056eb0cdc60293c520add61a69163876eb0d72a75099080f1482b75867b30149e29056eb0d166f293c15bac35d245163b782b7586b94d22c76f146eb0d667a32101e47056eb0cc052203c760aea61a68c85278a415ba9d48a2c76f146eb0d248732149e0ac357ab52264293c15baa74ea44c850782b75869a45a20a4f056ea44fc6429141e29056eb0cf4401dbc8dbac359aa8ba5278a415d6c33d974a4f2a82b7586913d0ede29057431d2264293c520add619b8a43b7
  | 6, 11 => 0x8a4155aac48990a4f1482b75247e32149e290571b192264293c8e0add61a68c05278a30d429f48980a4f1482b759c6029101e0add619e8ec6420380229056eb0cbc5268a431d0c348990a4f2a82b7586aa30149e290575a44fc64293c8dbac359a68c85278a375869a3214866f1482ba9869130149e55056eb0d4e7b203c820add619ecba5278a3d1bac348980a4f1482ba98664290c1e46dd61acd227b293c51bac359a44a421792c15bac3551b8a4f0561a44ec7332149e29057530d348b323c51869145a1d043b78ec15bac33214860f1482b75869a31149e29057530cdc521dbcb20add65a68c8527883bdbac348990a4f1482b758691458f9e0add61a44c05227bc520ac353a7cc0407
  | 6, 12 => 0x8a415bac34d22c82f147530d228732149e0add61990a434183c15869132148683278a415d6c3539ecc8f2a86b7586913d949e290548a2d047e1dbc8e0aeb61a9cc84078a37586a7321005af1461ab93e9132149e29057432d2264293c760add61a2cdc3b78a431869145a0876f1461a44c852168b1e3f056eb412264293c5a0edd61a44c85278a37586b3551b8a4f056eb0d226427931e0afc6eb0d2264293c520aea61a45163b76eb0d2287321489ef147a3758691458eddbac359a45166427bc51ba9145a1cfc3b7903c9bac348990a4f1482b0d4e9f3d949e29056eb0cf67a293c75d4c359a44c85278f435d6c348990a4f1482b75867b2e949e0add61a892263293c520add61aa4ba527
  | 6, 13 => 0x8a3e5bac348990a4f0561ae5228b410ede0add61a44f464283c15bac3451b8c85278a3e9bac348a2c76f2386bad869132149e0add61a98c852203c15ba913f190a44f78a415d4dd61a6916f1482b0d4e9f32105e55056eb0cba5220bc520add619e8c84178f415d0c348990a4f1486375228b3f0ede29056eb0d547a1c3c520aec68244c85278a415969145a0876f1482bc5bac34d22de46dd61acd2260293ca9bac359a9cc84078a30d226934190a4f056eb0d2264290d5e47056eb0d345d293c512287411f8c85278a3758664290cc60f146eb0d669a45949c011077b0d22642934520add551e8e05278a415baaa38174a4f2a82b7586aa3d149e28dd65a4516871dbc520add489f8dc3b7
  | 6, 14 => 0x8a37586a14d180a4f1e82b0d4e9f32101e29056eb0d547a20bc520aeb61a44f464791c15bac349190a4f1482a44d06732149e43056eb0d4e60203cb60add61aa8dc52782b7586b93d19080f1482b75869a3d949e0add61a44f464273caa0aea61a68c85279037586b355174a4f146eb0d5caa2e949e289f4ea6d2264293c520add619eca42278a415ba9d3014880f1475b0d66913d949e290d6eb0cc052203c520cdd61a44ca5278a415bab148a2c76ec35ca450e8232149e29056f30d2260293caa0add61a9cf652782b758691329489af1482b75866f32149e2d056eb152264293c15bac348990a85278a37586b348a2c82f0561a4516823213de290575244fc64293c51bac350980a4407
  | 6, 15 => 0x8a415bac3301482cf2a82b75868b370ede29056ea45163b18bc15bac35caa8dc52782b75acc348a2c9ef0575b0d809132149e43056ea752260293c45bac353a44c85078a415bacb489e876f056eb0d547a3b149e29056eb0d4e63203c620ae361a44c85276eb0d66a648990a4f1482b7586aa37949e28eb61a9d4264203c51bac359974a441789bb9bac348990a4f056ea9d3a6426901e28dd61acd4e60203c85bac350a44c05278a415ba9d4d180a4f2a82b7586a732105dfcdd61a44c85227bc520a9132148643178a415e2dd61aa8f4f148637586913d0ede55056eb0cc852183c51bac33e1b8c85278a415d0c3489e8c8f146eb0d66aa3d149c011482ba9869a45b37586a7509909a407
  | 6, 16 => 0x82b75107e37190a4e008a415bac337949a290561a7cc052203c760add61a69163b78a4158664290c860f1482b89869232149e29056eb0cba4420bcb60add61aa8f45278a375867a3a99080f056eb0d22642901de28f26eb0d545d293c520add4ea44c6527004520add619483ad1461a44ea7332149e3b056eb0d346029380229056eb0cf441691c15bacb48a2c76f117830d226429141e0add61ae5348b293c520add61ac0ba4176eb0d108737190a4f206eb0d227532149e0add61b09545d293c520add61a2cc04078a37586a14898ca4f1482b75889132949e290e6eb0d228b20bc7a0add67244f652796c15bac348a2c82f1482b75866f29105e0add61a2d106e1dbc520add61a44ca527
  | 6, 17 => 0x8a415bac3379b8a4f0548a08fc6429135e29057630d545d293c15bac35c974a44178a30d668237190a4f1f82b75865d29105e5add61ab92264293c75bac359a45163b796415d4c34d190a4f056eb0d72aa3d149e28dd61a450e60293c15d4c348990a45078f435bac3489eca4f2082ba1869132149e210577b0d2264293c15bac33d1909a40782b7586914514874f1485ba1869132149e0add61aa94664293cb60add6e30cba5278a415bac3458ec60f2582b0d046e32149e0aeb61aed2264293b0d228741190a44d782bad86b9489eca4f1487375865d29105e0aeb61af52264293cb60add61974a44178a415bace4894842f0561a451682268ede39056eb1d2264293c520ac3411ecdc527
  | 6, 18 => 0x8a415d8c3489eca4f1b73375869132149e29056eb0d348b203c520aea65a68c85278a415d8c32e94882f1482b7558aa2e949e29056ea74dc64293c5218dd61990a4307
  | 7, 0 => 0x8a415bac353990c04080046e0ac3489904c0078a415d4c348990a41a882b758691321489e2888a415bac355174a438895415bac348990a438891c15bac34c244c852800415bac348990a02678a415bac348990a41b88a3d1bac348990a41a88a415bac348990b8528004520add61990a43d78a415bac348990a42388a415fedd61aa8ba5280048e0add61a68c85270045186a14fa44c8527004520a91411f8c85278a415bac348974a40988a37586913d1d4c852895415bac348a38c85288a37586913a990ba5288a41586aa53a7cc85288a415bac3489eca42680048e0add61a44f6527004520add61a44a421782b758691321489e1a88d415bac348990a42288a415bac3551e8c85288a415ba913f190a41088a415bac353990803b88a41600dd61a68c85288a41604dd4ea44c8528
  | 7, 1 => 0x82b75869132174a45088a415bac33d9b8c85288a415bac348990a43c88a415c6c348990a41680049e0add61a44f65278a415bac3489e8c84088a415868b411b8c8528004520add61aa8dc527004520add61a58a41678a415bac337190a413800415bac351a44c852700415bac348a2cc84f700415bac348948a01a78a415d0c348990a43b88a415bac355174a40388a415bac354a44c852895415bac348990a40388a415eadd61a68c852891c15bac355244ba5288a415bac348990a4138004760aea61a44c85278a415bac348a30c85288a37586a148990a43b88a375868b439b8c852891c15bac348990a43688a415bac332174a44188a415d6c348990a43b88a415eadd61a44f65288a415bcc348990a4048004520add619eca40d78a415bac355245164188a415bac348990ae528
  | 7, 2 => 0x91c15bac34d244c85288a415bac348980a42680048e0add61a44c052791c15bac348990a41688a415ba9d48990c052882b7586a748990a44f891c15bac348990a42088a415bac348998c8528004aa0add61a9cc840791c15bac348990a42288a415bac3489eca42e88a415bac353990ba40895415bac348990a40488a415fadd61a45163b8004520add61a691652700451bac350a44c8267004520add61a44f43b78a415bac3539b8c85288a415d6dd61a44f6528004520aeb61a44c82678a415bac3539ecc85288a41586b04fa44c852891c15bac353990a44088a415bac3489eca4388004520add61a9c801a78a415bac348990a40a88a415ba9d48990a43b88a415bac348990b45288a415bac355174a40d88a37586a148990c05288a415bac3489aca43b88a41586a74fa44c8408
  | 7, 3 => 0x8a415d0c348990ba5288a415bab253a44c85288a30d4ea14fa44c8528004a9bac350a44c852700451bac34aa44a41a78a415bac337190a43b88a37586a148990ba528004aa0aeb61a44c85278a415bac34d190a40d88a415eadd61a44c05288a415bac355174a44188a415d6c348990ba52895415bac348990a441895415bac35529cc8528004520add61980a40d78f415bac332174a44088a415d4c353a44c852894c15bac348a3cc85288e415bac348990a4388004520add4ea44c82678a415bac3489eca40d895415bac348990c45288a37586aa48a2d0e5288a3d1bac353a44c85288a415bac34ca44c852882b75869132174a44e800451bac350a44a41a78a3f5bac348a1cc852895415bac348990a40888a415ba8b3f1b8c85288a415ba9348990a41a8004520aeb61a44a41a7
  | 7, 4 => 0x91c15bac34d190a43b8004520aeb61a44f652796c15bac355245165288a415bac3489eca441882b7586a751a44c85288a415eadd61a45163b8004520add61898340d78a399bac348990a42688a415bac348a2cc85988a4154e9f4ea44c8528004520add61974a40378a375869143990a4268004aa0add4ea44c85278a415bac348990a41f88a415fedd61a44c05288a415ba9d48990ba5288a3d1bac348990a43b88a415bac348990a412800415869132148a0007004520add61a45164178a415bac348990a42488a415e2dd61aa8ba5288a415bac348a2cc25280048e0add61a444c1a78a415bac355244dc528004520add61a9cf64078a415bac348a2c762688a415bac348a14c852890415e6dd61a44c8528004520add4ea44a41a78a415bac355244f65288a415bac355190a4228
  | 7, 5 => 0x91c15bac353a44c05288a415bac33d990ba528004aa0add61948340d795415bac348990a44c800415bac3489489e1a7004520add61aa8f452791c15bac332174a44088a415bac348a2c763888a415bac348990a411890415bac348990a41e88a415bac348980a40d88a41586964a244c852800451e8dd61a44c82678a41586913d1ccc85288a415fedd61a45163b800415dcdd61a44c85278ec15d4c348990a43b88a415bac3459b8c83b88a415e2dd61a44f65288a415bac3582a8ba52895415bac358244c85288a37586ae55244c85288a3d5bac348a1cc85288a415baaa48a2cfc528004820add61aa8ba5278a415bac348990a406890415bac3489e8c85288a415bac35523cc852895415bac353a44c8408004520ac3539908000795415bac348990aa528004520add619b8c8267
  | 7, 6 => 0x8a415bac348a2c760d88a415ba9d48990a44089537586a750a44c85288a415bac348990ac528004520a9d48990a40078a415bac34d22ca43b88a3d1bac348990ba5288a415d6c353990a44088a37586913214876338004520add61974a4417004520add61990a4057004520add61aa8a41e795415bac348990a4148004520add61a9cc04078a415bac348990be52891c15bac34b244c8528004520aea61a44a41a78a415bac355244c05288a415ba913f190a42688a415d4c348a2cc83b88a415bac348980a404800451e8dd61a44a41a78a415bac353a44f64088a415bac348988a43b88a415baac48a2cc85288a415bac33d190ba4088ec15bac348a2cc83b88a3fdbac348a1cc85288a37586a148990a44088a415bac33d1b8c85288a415bac337190ba5280045186a148990a4007
  | 7, 7 => 0x4960add619b8c85278a37586aa48a1cc85288a37586b057244c85288a415fedd489f8c85288a415e2dd61a44c05288a415bac348990aa0888a415bac355258c85288a415869f48990c05288a415eedd619b8c85288a415baa74e990a4408004520add61a9cc82e795415baa74ea44c852895375869145a1cc85288a415bac355245163b80048e0ac34894834007004520ac3320981a00791c15bac3459b8c852800451bac350a44c0527004520add619ecdc5278a375869143990a40d890415bac355244ba5288a415bcc353a44c85288a415bac35529cc052895c15bac34c244c85288f415bac3489eca44088a415eadd489f8c8528004aa0aea61a44c852791c15bac348990a409800415bac353244c85270048e0ac3489904c007004a9e8dd61a44c85278a37586a750990a4408
  | 7, 8 => 0x95415bac348990b25288a415d4dd61a45163b891c15bac3489eca440895415ba91459f8c85288a415bac348948802188a415ba913f190a40d88a3d1bac348990a44088a3f9bac348990a4268004520add619b8a43b78a415bac358244c05288a415d4c348990a436891415bac348990c25288a415e2dd61a45163b88a415bac348990a40f88ec15bac348990a43688a415bac35529cba5288a415bac348a2ca409891c15bac348974a43b882b758691321489e4088a415bac358244c8418004520add49a44a41a78a415bac337190a440896c15bac348990a403895415bac3489b8c8528004760add61a68c8527004520ac337190a40078a415bac353a60c8528004520add4ea44c05278b415bac348990a4098004520add61a447610795415869145a08c8528004520ac3290681a007
  | 7, 9 => 0x8a415869145a08a43b88a415bac350244c85280046e0add619904c0d793c15bac3489eca44088a415d4c34d244c85288a415bac332180a44088a415bac353a2cc84088a37586b048a1cc85288a3758691321485c2d895415bac348990c05288ec15bac34d244c852891c15bac3489acc85288f415d6dd61a44c852896c15bac348990a44188a415bac353a68c85288a415bac348990a40e892c15bac3489b8c85288a415ba9132148763188a415d6c332174a44088f415bac348990a43888a415bac358245163b88a415bac353a44f65288a415bac348980a41a88a415bac348990a42988a415bac355174a43b88a415baaa489f8c85288a415bac3489ecdc5288a415bac348990b05288a415bac349190a41088a3c5bac348a1cc852882bc1bac348990a45088a415bac348990a4178
  | 7, 10 => 0x95415bac3489e8c85288a415bac348990a40288fc15bac348990a441896c15bac358244c85288a415bac3489aca40988a415bac348994c85288a415bac34ba44c852891c15bac348a38c85288a415bac348990a4398004520ac3411b8c85278a415bac353a44c84188a415bac34922cc852800415e0c348990a45078a415bac34c190ba5288a41608dd61aa8ba528004520aea61a45163b795415bac348a2cc83b88a375869143990a41a88a41604dd61a44c05288a37586a148a2cc852890415bac332174a4408004760add61a45163b78a37586964aa44c85288a415bac348990a43088a37586ae53a44c8528004520add619ecba5278a415e6dd61aa8ba5288a415e2dd489f8c8528004520add61aa8ba2678a415bac3489eca43b88a415bac348a2c761a895415d4c348990a43b8
  | 7, 11 => 0x82b75869145990a44f882bd5bac348990a45080048e0add61a9cc840782b7586a648990a44f88a415bac353a44c84c891c15bac348990a404895415bac34c244c852800415bac3321481a0c796c15bac355190ba5288a415bac3489eca411882b75869132148a02688a415bac3489ecba5288a415ba913f190a41a88a415d8c348990a44188a415baac55244c85288a415bac355174a41e895415bac348990a41e891c15bac348990a42e88a415bac3489e8c83888a415d4c34d190a43b88a415d8c355244c85288a3f9bac355244c852895415d6c348990a44088a415bab0489f8c8528004520add61a44f62678a415ba9d48a2cc85289541586a74fa44c85288a415ba913d1c0c8528004aa0add61aa8ba5278a415ba9138190ba5288a415bac33d190a44088a415bac3551e8ba528
  | 7, 12 => 0x8a415bac33d9b8a44088a3f9bac348990a41a895415bac34d244c8528004aa0add61a44c05270048e0add4ea44c85278a415bac348990761488a415e2dd61a44f46488a415bab056244c85288a415bac33214880228004520ac3489eca400700415bac348990a427700451bac350990a40d78a415bac355a44c852895415bac353990a44088a415bac34c190a42280048dbac350a44c852782bfdbac348990a45088a415d6c348990a42688a415bac348a18c852891c15bac35529cc85288a375869134990a40d88a415d4c348a2cc852891c15bac348990c4528004520add61a44a41778a3d1bac348a2cc85288a415ba91321486c3188a415ba913599cc85288a375228b439f8c85288dc15bac3489b4c852895415bac355244ba528004520ac355174a40078a3754e9d4da44c8528
  | 7, 13 => 0x96c1608dd61a44c85288a415d6c355244c852882bc5bac348990a450800415bac348990a41978a415bac348990a40b890415bac348990a43880048de8dd61a44c85278a41586b056a44c85288a40dbac355244c85288a415bac348990a65288a415bac3321486c30882b7586aa48990a45188a415bac348990a41588a415bac35399080048004520add61a44ca5278a415bac3489b0c852891c15bac348990a44c88a415d0c348990a438882b7586aa48990a45088a375869145a1cc83b88a415c6c348990a41a88a415d6c348990a43888a415bac348a2ca44188a415bac35529d165288a3e9bac348a2cc85280048e0add619904c0d7004520add4e990a40d700451ccdd61a44c82678dc15cedd61a44c85288a415bac353990802e88a4158691321485c2c882b758691321481a0c8
  | 7, 14 => 0x8ec15bac348a2ca43b88a415bac348990a42a88a415bac355174a42688a415bac348990a43788a415869141190a4108004520ac348a2d043b78a415bac34822cc85288bc15bac348990a41088a415bac32e948803b88dc15bac348990a422890c15bac353a44c05288a415d4c348990a40d893c15bac3489ecc85288a415bac354244c85288a415bac34d245163b88a415bac348984ba52882b758691321489e0d88a415bac353a68c05288a415bac348990a4018004520adf61990a40d78a415bac33d974a44080048e0ac3321481a00782b758691321489e3f8004520add53a74c8407004520add61a44a41c7004b60add61aa8ba5278a415bac353980a440800451e8dd61990a40d78a415ba91459f8c83b800451bac353a84c84078a3c9bac348990ba5288a37586a148990a4048
  | 8, 0 => 0x4520add61aa922520d400229056eb0cc85220036229058237586aa48990a520095415bac348990a40d800002290561990a40d003c520add61a44c85d29036629056eb0d60a748990a52008a415bac3489b8c85288a415e2dd61a44c8521dc80229056eb0d227b3214a0011482b0d228b41190a50008a415bac355244c82688a415bac348990a44013480247056eb0d2264291020011482b758691290681b0008a4158691321484c00800002470561a44c852003c520add61a451664290424011482b754e9d48990a511482b75869848990a4269004520add61a44c82606c4520add61a44c85d290e24012a82bfdbac348990a511482bfdbac348990ba5298a415e2dd61a9d2264294c520add61a44c8520d052400008a415d4c348990a4e008a415bac355190ba5288a415bac355244c8521dc80001147a375869132149c011482bfdbac348948350008a37586a750a44c8528
  | 8, 1 => 0x229056eb0d227b29380229056eb0d22642907a0012a82b758691321483511482b7586a748990a43b9004520add61a44a41a0a4000011482b7586aa2e949c011482b7586913d190a50008a415bac348a2cc83b8004820add61a44c85d294002290561aa92264290020011b82b758691321484d0008a415d4c348990a43b88a41604dd61a9d22642948023b056eb0d2264290ee0011482b0d2264290340100095415e2dd61a44c85288a415e2dd61a44c85d294c520add61a44c8521d86a629056eb0d2264291005d2008a415e2dd61a44a41a88a415bac348990b2520d4c520add61a44c852200e2629057fb75869132148812008a415e2dd61a44c82688a415bac353a44c8520d480229056eb0d22642c94a229056eb0d2264290984520095415bac355244c85288a415bac355244c85d29480229056eb0d226d3214a229057ab758691321488131482ba9bac348990a43b9
  | 8, 2 => 0x4520ac353a44c85200400247056eb0d22642909a000008a415bac34889834f1482b7586aa48a2cc85290000229056eb0d228b1dbc520add61a44f664291024011482b75869147990a511482b75869132174a43b98a415bac348990a40d04c802290573b7586913209a0012d82b7586aa48990a5000004520add61a44c0527004520add61a44c8520b400229056eb0d22642908a0011482b85bac3321481b0008a415bac353990a4408004520add61a44c86129400229056eb0d22592906a0011482b758691320ec4d11482b7586a748990ba5298a415fedd61a451664294c520add61a44c8522006a4011482b758691321486d11482bd5bac348a2cc8529004520add61a44da6413400229056eb0d1664290360011482b7586a7489904d0008a415bac3321481a0988a415cadd61a44c8520d4c520add61a4516642909a4012382b75869145990a511482b7586a748990c0529
  | 8, 3 => 0x4520add61a44c85225c002290561a44c85d29002229056eb0d228b321483531482b7586aa48990a42698a415eadd61a44c85206c80229056eb0d22522006a229056eb0d2264290981b200004520ac3489904c0078a415bac3489acc85206c80229056eb0d2c913214a229056eb0d22642e9483d200004520add489f8c8527004520aff6eb0cc85206c00229056eb0d4e913014a0011482b7586642e9488100095415bac348990ba5280048e0aff6eb0d22642944520add61a44c852200ee629056eb0d227a32174a52008a41586913214876008004520add61a44ba520d400229056eb0d3464290ee229057ab758691321484d2008a415bac3321484c0d80000247056eb0cc85206b80229056eb0d2264290420000095415bac3489904cf1482bcdbac348990ba529004520add619acc85206c00229056eb0d22642e89a000008a375869143990a4f1482b7586a748990a4409
  | 8, 4 => 0x229056eb0ca41a06bc520add61a44c85d2909a4011482b7586b048990a50008a415eadd61a44c82680000247056eb0d22520d3c520ae76eb0d22642909a4011482b75869132148830008a415bac348990a40888a415bac348990a41a06cc520add61ac154913214a4012a82b75869145990a500000415bac348990a4507004520add61a4516520d400229056eb0d22642900e2290578b7586aa48990a52008a415bac348990a43888a415bac355244c85220cc520af16eb0d226429036629056eb0d5491321481b2000046e0add61a44c82678a415bac353a451664294c520add61aa922642900e4011482b7586aa48a2ca511482bc5bac348990a42698a415fedd61a44c85206cc520af56eb0d54913214a4011482b758691320984500095415bac348990a4408
  | 9, 0 => 0x8a415e2dd61a44c85288a415bac355244c85288a415bac348990a40d88a415eadd61a44c85288a415bac348990a4268004520ac348990a4007004aa0add61a44c85278a415bac348990ba528004520add61a44a41a7004520add61a44c82678a415bac348990a43b88a415bac353a44c8528
  | 10, 0 => 0x4520add61a44c8527
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xaabf7f08919ee48d3c699d170f7941b5
  | 4, 0 => 0xf61d9ebbe2d4701dd9fd9c8dd9c3ec33cac5acfbc2b93358c0966430bf90e8c3be031496bd28cc97b2cc6f9aad3320e8a1908b77a0b1a0db9ff818809440857892c9b27d8bb129248b058f2783674d6280fcc4d780bf922b7d90126f770ce27867eb6d1d60b6688857d685ec530043334e12aced4652b9ab3ee741bd37a036b636f3fa0a3044542a2c8b7fda2b4422202892e42b256ba28e22c954f721ad369b1d7af1dd0f16a33404ba4721
  | 5, 0 => 0x30709844304b99e92ff4c5d82e58bd0c2dda80c72bca8a462902c902287ac16e2851734c282c9223279694db2767677b2710936a2703519c24fd1dae24d1721c24a2fff2244ff2bc239e82fd2335bd7722e657d822282b8c1f3472b41e3842dc1dd8b9831c7712691c33a5f81ba1d9e21a60105d17ff2a61179f729716b709da16453b921571c5d8153524541340bd56119ff963118f587f11771ab311186ea0110db19310a8e17010155ae20f0e6f060ec0dee70e8b4b630b3e9b020a6558c009b1dde109443e7f0645707905dcac7905c23570050f61e204dd60fe04a02e520431861603e6490b021c692601d749ad01b1c74000b41d40003207fd000de61a
  | 5, 1 => 0x6307282f62e416a8619caa4f6156427b60e44b9560b668885fbb47305eaf9fc95eaf3b035ea4e1a25df64db85c64892b5b8221f55b24cd495aba496c5a29b2cd59f486c459f00e7158d4b7f558719d4c57ee8ce757d4823a5316d52252b918c3519b9c484f33f9454f04e2d14de5a46c4dba7e5b4d2d760c4b2eaf1b4b11e9d54a73d49f49aea85f495e3fe04865b61747f178f847ecc5a347eae429477a508345846ccd4404cec0418cb8bf4142d36441098a2640603ae340039bc33e5a0a1b3d7510783d3697873cc86c0c3bcee9673ac070a039f056ac393b99cd38f31c0f38612b52381b28b13793b35d34acccba3491981f34803aff33c5ea0130a63d4c
  | 5, 2 => 0xb0732107acca16dfac4eece4ac43d23fabd4450faaa8dadaa4104a3ea3dd49a7a3b088a2a2132326a1ba1b36a08ff5fd9f8c547f9f6f2d3f9f60d4dd9d2f450f9c4a12bd9bfd76429b72b43899764e76986c9ed59786c3a197096e8490cab3e38f83cf228b2351558a46d61f87a7cad686279e02836060e982d5fb2482d3dad2823ae0c4812553eb80c6bfaf7f5386917d50ca727cd3df0f79bac55c799267df7784315a7727003b76ed945276e1e3d3764a543575855d8873cbe0347331317a7297b49e726312e57255427371d8f1c571a7ec13718b3ccb70f93c8e7025eed76f8e44776e18dae06ba851286b72382e6b3f16de6a2afbed69a535d6661cd1c5
  | 5, 3 => 0xec6c2812dddd5feddc4883d9daf3649bcfdeadbfcc272f46cb9541dcca3fa9f9c51a0d2fc1385e88c0ce1fc2bfaa94c1bf6496e1bed2a977b9bf0924b85774cab851c55cb5e0e000b4fcf313b2e37334b2710e8fb2351e3db12dbfe1b076a517
  | 6, 0 => 0x117474120fdc3eaa0fc463b70f9f0bfe0f687b6f0ea5b4cd0e6aab9c0e1d7cef0dda062f0dcf9ba50d491c810d44874e0d06b94a0cf863bb0cb00ca70be617e00bcf16e20ba623550b87556f0b32f8460b2730cb0b10210a0a96ebd50a8139490a4c9eb909b5d20c09b5a4500987045008d069820899d3530895915b076fadfd0743595e07407fc8071b9cac06f3553c0680edf20662c1610615f5e205b40bc005aec253057f5b5605447e90054228aa04fae23304f7a88b04d2c2f304b17fe60450729e044fe027042a89c403c3fc6b038e25870338cbf80305f59402fd77ca02dc739902ca7fe5029ffbdd02543f81022bec0601f80f8701b0412e00b4cd36
  | 6, 1 => 0x20b8e93820270cf41f910bfd1f16ffd11eec612b1eda36871e730dcd1e54d9381db395131daf135d1d0df3411ce595c41ce1f1ac1cdf80151c7488231be3b03a1bc3af181b1067ca1ae1908f1ac4d9b61abe88bd1aa64c2e1a7a2e201a7940a61a3511b81a052ecb1960acac1951f8cc1900f4e218ff26d118d88b6d186f077818697a26182fa21c17f7f67a1714d90916ecb6fb16cc21d915eecdeb15eae28315ca53e515867e02155a5da3153524541520242e148aca5b148a55c3148491ad1454580c144c6a73136ef95e13654e12135ad836130c447f12f3785812d1f0d31296f49312958e5312635510122bc66f11f3d2cb11f20fa4117e05c11176dd2d
  | 6, 2 => 0x324f5c8731f46a5331f22f2a3183add830de35f330db2930302aaaec2ee516db2eab44152e5125fa2e2f01442db3f4662db182cf2dabf71b2d01a7af2cf8718a2cc60aee2ca9623b2c6201b72c567dbe2c50618c2c3599c32bb441092ba746d02b71df002b65f30a2b37e8482b1ecec829e42f7f29add79e298e146e290498d1287215b528618721285d2e82284d15c72849bee827efcb8427da31b82799ee672763633b273a2ccb25d9f9fb25d7240525bd145f257a423125678f1a255ccd15254e789c253b98142469e79224199a2623b605da23564e102317a3f32315f8a822d5c9d622995519220988d321e3593f218cdbac213b7597211462dd20eb00b8
  | 6, 3 => 0x457ae70644b04bf543abb9bc435486b1432b6db642ee3b0a4281418c41fe16a041651e0e4130ce9940b53a7740a45e85408ffe6a40626bca4043a6733fd34fb73fa849963f938eb73f4c8e803f2401873eeadf3a3ed7da2a3eae3f213ea7af863e6f8a413dc712553d48ad4d3cd38be73cae0d323c5845023be118f33bbfccba3b9d3bc63b4b4a363affd0f73aee30cc3aa8be763a9d1c183a840e623a0b2eae394d051f3903d98938372ca037f603ad37c79f70372d061f36d714bc3620f50035725c9b3557c10a353fa87d34d69c6434c9db6434b6b771342f29ac342d89c93408f6c333d30d4d338ffa01333ea15d33281a1132bee9b732997b1232505147
  | 6, 4 => 0x5bb15ae55b4128da5b1ba7c85acf91b359a5d30259493a3258d7279758bf09f558b040245826efbf57a2c54f5780c2235734e28b56fcecd4566df05456681c87565acffc5636a11955f88f5755eab3ee55c8e5f15590768c556c6518551118e154fe528d5420f48753b98976535ee4ae533a11b55320799c52b7950352b3a3b4529bc718525cf66c52461f2151dc974c5031c5704ff427054f1932fe4ecc59c94e7b936e4e58f54f4e061a424df990ba4df47a174d01e5e74ca591fc4b7be6c04b64d3bc4b36bc884b102aaa4b04b0694aff5c6f4acbc3e24a95233949f6e97149ba095149a9215747d2f55047d1545947b27242479c0d604770e04a4603a3d7
  | 6, 5 => 0x71f1437671eb99b4716508ee712661837117cfb7708905076fe680746fdaa2dd6ec3445f6e0f98dc6e0eaca36df75e3f6d75e1f46d08ed116cf3c7df6cec14d26baa9d5c6b3c6eeb6b1e7cb66ad786b36a4ccb956a4b987769eb3f25699340ba69187aca6906378c68ff9ce3684517b7676fb65767592c9b66f3402d66f06a5a66a05748663d605065e2679465dd6b8b6593034965782e4e6516f4b4650f1cb5644fd05a6431d2266403330363bfbf1a6385ef526327342f62ea7eff62da8d7b62b4780062699711618d8c5861441f6f5f60ce9a5f1e15eb5ed83f005ec2a60e5e51ec065e496a895e1bb6e65de1ceb95db2e7a35d82a70c5ce8565a5c864f94
  | 6, 6 => 0x909ba7f58fbf55f78fa488f28cdd53a38c2bb8ff8bebce2b8ac22fe18ab89c54894e3396889482e5876fed34873cb2e086faa64f8669acfe84fc2e8684d4389084ada346846a58bd8411850f82b7ccf482aea26d8221825781f8643d81d9076c81c38a9e80ff67678034a5e78015e6357fd8b3897f1ece427eb4c47d7e6dd01d7e41ab9d7e00c56f7df5c4e57dcea2787dcde3327cab5aaf7c60c4837c343b5b7b05f7c07ad6c30079dbdfa779d821a6799507fe797928f97958dc6c791eca16791597e87900b76178b958337888828677eb188b772a32d176c0b5cd7667e5ba7643d453758e399a74366995742f42fb7407632a73f936e972e24c6672748c7d
  | 6, 7 => 0xb4180be9b4047aa2b3caef96b36888c7b2619cebb2140cccb1015744b009ba1dafe0edcbafb8c036ae2b6ff0adb8449aad462898ac40b36eab4df472aa8cf5c5aa431afeaa10b710a903d8c9a8aca18aa894d054a78ae8c3a6e26ed0a657b98ea5a6c829a4c85283a344d3c6a2f093b2a2ea1f4da23bd6d3a2132326a1bc0156a0401a9aa0216bec9f7e1b099f69cb0c9f3baa209ef400e69e853c2d9d2430219cbc87f09c502e989c091a1e9b70786b9af1821099e97e5d99c6e6e19971eca998fbfb2998f502de963772e295b692679573154c953798e0952b37f994849f78946cb31d93ff4b45932f863891deef16912ccf2990e0703890ce493890a7456f
  | 6, 8 => 0xe6b5ffbfe63b2eade5264e78e4dfe6a4e292a4e5e23943f2e0f8c9a8de034920ddde6c1ddc8ec7b2dc55361fdc2f9db2dc286816dbeec4a7daf37607daf299f4da37c9d9d93aba93d8b2a321d7e4c604d5107510d3c9d892d39ec7ced36daae4d347f3bdd0b71a35cf1db82bce9b8dfece176f39cdf567fbcd67a518ccce9fd0ccb9ce84cc272f46cb35ae12cb182594c79d3f08c77f94f8c6f1b0e2c64a6f0cc5ad1b94c45016bac1eefe13c0a78b07c04c1fb3c0123397bf98901fbf6496e1bed258b2bd6282d7bb525846baf76e57b9ec4abbb996feeab8c4f3bdb8a6daaab852d54db8167cc9b756f399b679fa3bb53b6762b4cf050cb47407d2b444f57f
  | 6, 9 => 0xf262fc75f20d54f2f1cfd513edcebf2aedb4a016ecc3c202ec870e67ea8a7f3d
  | 7, 0 => 0x132e2d1b12e846a9123b3b991233ad071212eac111e6198e11b739e31176dd2d11049d23104452cf0fb45c310f21fb120e66e1490e24dd4d0e03822b0df008fc0de72cac0d72fed60d5e51360cd0bf8e0c9088400c1139b30be7bbfb0bbe5b1a0bae6e060ac657090aa4890c0a9a1d4d09d96b5309c3a8cf09a79896098c9b0c093d3a0d0910556d08c3dbf708ad52070885d2af08697d300829006f081c69b7079ca36f07658c4207486867071cd20a06a5a764066f8a8f0658a384064a11b80613710f05d1600004593065042a0999041bfdb903cd081c03c98792037fc1fb0338cbf802ae2f1302abe10d02753817020bae4a01c0569e00efbb9500353af7
  | 7, 1 => 0x2673c376266a920d25cba4d5254077962511f6d2245e6b932436a22423fd44a723b7c790238d25a62307bf3222f36f3522eb69b322c36dfa22b6b1282253401021bcc22f21a2dbd221a11ebf2179947a20dee60720ac6e86208c3002205e727a1fafd28b1f92be471f6f56521f31ef861f2f438f1e8bdee31e3a80141e2c23631d73e0bc1cbc8feb1c72ca541c48b5b41bb955241ba7154b1b774a1f1b722ad31b1912391a959ecd1a864d9f1a0f3cc719bf854619b9ac9d1960acac1924dec01900f4e218b708211891589317e1abd117db094d171d38311641617615c280ac1547f0f514ff114d143c71b513cbdd4713a2380a13649f6a1348eb47133de993
  | 7, 2 => 0x3bf45d713bd152e83b1b36393ae59ff53ad613143a9d1c183a37ab113a351e7a3a3163f33a05ba6d39d1ee6039c85b6d3942f8b138e503bd381ed65a37ec877c37b97ecf375ae477366d1a4f362ff38e36139e0f3564fadc3484fe043359b3cb3352c755332c539b3269cf10323564fd32344f7132283a813204d237319b8e5831819a13315648233073ec9930446d2f2f35ef4e2f0cbb1b2eff9d632ee2c5372e4bc83a2e205a8f2de9fe032db468492d952d502d8519242c9f40e52c8b57de2c05d5ec2c04fb872b472ad5298e146e294b29b929306c52291b364b28bbb68f28921a65287215b5283c256027e74cc827d9411427c40c0c27b61b9127b0bb2b
  | 7, 3 => 0x520b636c51a0fc48511b80d650649d0c4f6022a84ea7f8da4e5293eb4df3080d4dccae254dafd0474d4b17094d16c06d4ccc7a034c28b95f4be677ad4bdfe6ef4bdbef4f4b8c836b4b102aaa4ac9c6be4a6e048d49df0d17490f79cf486947de47d15636475281cd46bce13c4614c9d945a76ddd459c001b455e9187455b1a8d455183d545497a6244c20ab344a5626c44a455984489a33b4454bc154417e79e43eb415442ee3b0a424b72b84239077541dd848041651e0e415ad3ad4137778d40ebbff840a923ea4081ec1240609e85400b911b3f8d70433f8d52ed3f7b96ec3ee90a123e42b90e3e3caa643d9719433cf4c4a83cea84683cad51bc3c4f9fde
  | 7, 4 => 0x7194813270fc66186fa68c616e48e9fd6e0a03796d827dc56d5aafc86d5782426d1a2faa6ce96deb6be60f586bdb3b496ab5627e6a170a7d69f70c0f6948634e6926a0a468a692b1680e313967e68a9767df3f59671e2a8667184ca766eb7acd6588dffb646e8011622b67e261c75d4c610f31ef6057fb066004e5d55fd523fc5fd101805fc392f65fb5c1375f99fdcc5f6ecb345d974a875d12de995cabbe8e5c864f945c5fa9e45c4490c35aff2b105adfb81d5a6e9e215a209ca259e17c89591cd301586dc39d585b816a5672ead656626415556b74405512cd7654d2646654cad22054c64f7654ac2bc253e13925538a4210530297df52c558cc522a5e81
  | 7, 5 => 0x92e8d1e792b3d647927a8aa19226f6cf921eaa139120fdae90c78807908677a58de5585f8c0c19998be3408c8b1474218adda8ce89301c95883f3e8185b0e42d85948eae848ec28b83d603958217bcd080a1caf78098528d803343e38025060b8002b0bd7fd6cadf7f5073567eefbb447ee19b967eb288987e91b32b7e14f8d07df8a3517dda26a77db4c0717d3f3ed97c8fb23c7c1d117e7bafe2927b8b82017b577d377af3ea2a7a2473d17a1bcf4778c9d56578a2755d789069c578888286786903607810250577b15f937782152577475e6876648e6575f3d12475de5ed474cd09d173f936e973846ad473257ecf72c602c072c58df87297e21c71e5d7cb
  | 7, 6 => 0xbf9fb510bf9516a5be86d349bdc8d45fbcf1e001bcdaa8efbcc009efbb5d7502bb0c887cbac4a592b8cc834db68be449b63e1031b6135168b444f57fb2f6f34ab247185db121d001afcfd48baface793ae18b08dada17bc0ad54eb43ad2cef8aaca1b544ac32370fab3a8c8cab1bee62a9f4de27a9811645a7f4477ea7a1b4dda74629e6a7077b4aa6126854a51151eca4f6a5b8a4bdf210a4809d38a3f5c47ba3cd363fa32d71dba2fad1f5a2e5d6d2a02cfc659edfe90e9e1b2b1d9ca1effe9bc5f1869ba882a69a84535f9a24e6629a03af5798fe7ecb980de6ee97fd07fd97a02f169786fdd3973cee2696dde1ff9657cfba95fcd8ce95f0c3de93bd2db2
  | 7, 7 => 0xfa2b653afa2b28f3f68cd995f598b56cf537094aedcdaa5deae0dd24e2d3b84ae1a55b0fde09f41fdd3150fedb7d7db0d9eb06c0d8c429ccd7de099ed5cfc34ad567d0ccd4c4ca0ed1191778d0cdf47dd02f3625cf5cf82dcd3cbdddc9e8f972c8e3bb46c60d3c60c52bf4e3c303f0c3c27a6b5cc19443b8c0c8d322c03ab6c5
  | 8, 0 => 0x479c97694112dc8440cc40d2406c6b6f3c0c633c3a5fe96c3976f12733e75136322c9c64316c405d314651d02d6425a12c6534b12b4031802a950ad3291416d3280a41612773853724e197352342f58f21d7fc3b201dca421e0782221cf87dfd1bcc21c51b4f4f561adf64641a5d1815195342a317004fd614f566e3149f3611148bf6d1141ef265140be6441385e28b1379cd9b127c0d1911137f021050b23c0fbb5b380f74b3680e43a6a20e417f3f0e24d1280ddb0b910db4c1470d7fac5e0d35e6c70a3be3dd08950e430872c606076a49b5075fa7be0653351005495f9e0413f7c603e47f3b023b2f120238056b01045c7a00dcdf5d008213cc00405889
  | 8, 1 => 0x95df9cd994ca98ed930dde61920856149201b64590a871e58b31208a89b8d589893a5f5585544cfb848ab93c8454fbe983f8944c801132df7e54807f7dbb70a57db4ad787d20d78e7ceecddf7c7bb2c477ea4f61759e6f8174ec57d07415e35273cc1dbb7378942472a9ad41725e3fe3721f221d719fd7cf718778207179741c70d44f526dd1fc7e6cd88bfd6c9eb5a46c0f35376baab2a469371e0d6462b50a6373ede5630377976188b8df608f9fc260658b225eb2743b5c547b085a5e36e45a30029159ffe03c5950f1a658bb51985894d29f58808de44fcb43744f82b7604f66692a4eac42e24da98e344c58b0ad4b11b40a48b221a548685c0e47e94ede
  | 8, 2 => 0xf699840ff566aea4f191ebe5f12580fbf0559d3be6ca4e6cde69b789daad9165d58cdd46d1ab700dd106e3a6cfb65063cb35c262c9657a82c4abe8d1c3e7cb06be833bb1bdd4b347af1db489ad7f7afbac06c499a97efeaaa4c699a5a0bf54d29b13d18498d8ebcf97188d8f96799329
  | 9, 0 => 0xe49264a9d5db65ebcf043061b8bf67a7b1eed1ec5152bc353a4393ed3939be7b347272a92e27fb1720ead852154374e0
  | 10, 0 => 0xf5c1e1c3
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 4, 0 => 0x8fddbd43820a089c2a34479e
  | 5, 0 => 0xc8b75dd5c61c82dca41585ff9f7644259c79283368ae164a62b0c54062ac2666607bfa7c5cef8ab3408e3955255d36812412c01008d30f97
  | 6, 0 => 0x14f4850c148e0b2e13aefcf013ad10f013311ab5132e3c74125dd14f1212eac1119b8ff9112ea14610d24c401093a937101c598a100df4c810024edd0f3813e20ea6e3170e5df7ac0e5895990e278ade0df73f9d0df6c7f70db0d91c0da025c30d888d130d562cac0d07840a0ca1ec4a0c09f13f0b5a09570b32388b0a78d0300a2c00e4089ecf7d0867710908515758080ae35707d3e22f07af4f4a07720df707718ca00735bca70658a384061ceb1e05ff544b054312e3053e8cad0525d32b04b4d20a04b3bdfb04306902042b728904189933040f1d0a03d955ab03ac7bcd038ace32037fc1fb030a5791023b2f1201a462fa0129744500dcdf5d0032241b
  | 6, 1 => 0x2b6e43032afd8a742aecfa882ae318162aac21752a5d79fa2a5b28df2a17a3aa29fd869829e156ab2853bb7a2822048a27928eef277d98e826e546ee26350a552604e50d246cd1d723fd44a723eb50b6239fd009238c9e1d22f4af6f22d38b9a22a66fa4223d438b21b0ce7a219106092188715c216dd25b20e5767020cbedac2027164b2025ea731fd64e491f1eb5591ec0c1501eabdb2d1e9217671e8f85ae1e8ae1521e6aa9571e3924171cf984ad1cc1182f1c72ca541bb530d51b4d2e0f1b19123919c7f55719b6a7ac199cebcd198c43721929d0ba18efbc2718a9b43f189210f91806b0d917b1d32f1713d2e216cb2b0915b9eaca158637b115541c33
  | 6, 2 => 0x3f2ee8333eb80f3b3e2180d93e151b373de7e5c53ddee38b3ddb6b3e3dd2afbe3d34e6363ccd2bc43c6c74c43c661b613c01a5943b53013d3b3aabe03b028a0e3ae21d393a5fe96c3a4b1fc43a3367ed39cdfc0239b1a68339a214413944d2de390be11137f4ee0e377954fb375ec74e3754f07b36edd87836678612364ab5c53615b3fe3605a7bc35f7e03035dabe5435bfc51f35a381bb3450b3c833b77e2e328c273e317ed6ae317b613e311035ba309ebd41308267c2301ec5272f11e88b2ee4ce6a2ea32fd62e840d252e3ff2b82e3c8a472d4a165e2d16c3af2cefc2ce2cb262332c744b3c2c3afe4b2c2c21592bf7c2c52be8892a2be2ae1e2b917bf1
  | 6, 3 => 0x58e8caba5855d535581f2ad2580e0be557ab1794578b87b456f62c575613a40655eedff355c83736559c30cb54701aad541d8d6b5328954152a8820151f1f09751f18bbd51c3dfa5511cb0de50a98f035083cfab4f8d27934e2085064db2151b4d477b114cf403fd4cdd3bf34cb2c3cd4c0448224b3abdd44b2493c2498f74d7498e5fff4944d57c493c555948c6d0dc489d1017479c976947708e79472c6e6c46c4b93846bce13c46339945462dad0845ce1eb745c157c545a76ddd451bffde450bd1a044c11da844b5429a449c4470441ff26f44097b95432015b442f119c742c9720a42013caa41dd626d415190ee408f755240721b223fcc56183f6deb80
  | 6, 4 => 0x6d27e3b56c6c18606c0f35376ba951df6b5d71a66b42f01e6b28e5716ae4f8f06ad1f04c6a7a56096a37526f69f2913368f1585d68a2eff268a12f486890992a6811acca6696494c66191ac765be2aa965bb26786502132064d9118364a156206461270c64179c1b641701326408e4eb632aad0962fb13d5629368ce627d3a92624e090c6244b303623bf86c61f005a8618a9a4f61299dce608f9fc2607e05246039a06a601645505ffdb2585feb35b85f3903a65ef5bc1a5ed312615ebf18e25e9bff2f5daf45d45d62ad6f5c9c46535c77c2bf5c6b71615c3385595b7dae045b602b035a8bb3fb59a81e1c5991e5e859827dab596bbabf5968021959626be9
  | 6, 5 => 0x90edbbda9020f4138fff75298f6ff9838f66b84c8eca25028d123ab78ca1daac8c8dd6c38b47ee7c8b41d88089ed0fb089a35425892ad4ee886057b088497ef4881d17c387dcf842852165b384e2c7f88454fbe98358bde9829b548381ff4e4c81afd03381893f64816f34b781497eca7fbc5e0a7f5128c67ee19b967ec0c12f7de3f7547de07b007d47d9d27cb1879f7c0c0b0b7bed636d7bdcd14e7bd495a87b7073bb7a821a3078f4c910788cf4e8786d4c2e765b8b66753ab844750f747974dad8c773924e09731748b472f594d872b5d50e7272d5a27260e58b718778207172d82770edd683708e1fb57000c53e6fbadedb6edf2c246ecd63b36e511922
  | 6, 6 => 0xc60d3c60c5fbf0b1c4c5e403c4557c65c4141845c3abc85cc23db42bc19443b8c1890705c14ec3cfc0c160b9c0a42101beb43b96bdc8d45fbdb8b7b4b9b76950b9221733b8bd4cbfb6de7a50b5e00f94b44c5908b38331b3b0564ffeaf7b8d8aada2b68fad8580ddacf81bb4acc88478ac1dec75aa28cea8a9d3ab56a74fed1fa6693a1fa639eea3a60af457a555eb22a53e1b84a51151eca4db9eeea4717fb1a2f1b078a2db24dea2567b85a1ed0d47a10db367a08846cfa07285d1a012c17b9ec1cfc69bd513229aeb58359a3cb60e9a133f229971ac4e9880492498512dd398193d25979cdab197156c46962641b294b0a0f294a5fd869483628091d9fdc8
  | 6, 7 => 0xf9c99598f9bc3dc7f98050eaf68fc25af5c1e1c3f4964ad4f3b0200feea48c72ee22d242ecbdc9b5e9c28620e7c2047be6e7a051e62a6f4be4f39381e441578ae383fce1e34da365e2fbe6bee21f2ad3e0e29c46db6e2005db6a595dda5c3b8fd9aaf254d9aabd8cd91fb066d91d4f10d86e7066d813e51dd7ac3d46d7337eabd6726021d5dc0291d5ba6652d5657694d4a57557d37646c1d349ea5dd33e4cbccfb65063cfac5d69cedbdb5ece8b1759ce5fdf5dccc87e96ca8a0da9c9e8f972c828c897c6f4174dc6ee9ffbc659f733
  | 7, 0 => 0x69fe7d6069dfb94069034fa0662bcf8065bbf0906541da2061bfa840618086305f51d7205d085fc05bf38a205b5e262059437fd057c939805366d13052670a30522372e0519c08604e59a8e04d68c47048551ad043a422b042953c6041861bc040e5ca103efcedb03dfbbbe03cdb3bd03cba66803bb70d1038261c4031c3be902ef2e2002dbf27602d656e402b4293c0293f713028f1569028d7eca02814b5c0272cf9a026c19b9025736bc023b2f12020adbbd0165cd220145fed8013245ac01179dfa00ffc1b100f8c1d300e948ea00cb500b00c4bf4d00c0756600a41fd500946da80090351b00803da8006c31b700405889002eb66c001a92460001c484
  | 7, 1 => 0xe4fb8b50e3652c90e1bd4710e00e0d10debaf2e0de8a7860de116c00db54d5d0d8be33f0d85dfb30ce3a1940ccc914b0c9b34fe0c7e686a0c6554600c5eecb20c34074c0c325c530c2924e70c1e1e630c17d9380c14031d0c0ccf680c0684270be9696d0bdcb1600bd238ca0bc0d08a0b968c3d0b7151600b39014a0b3855170b28c9a70b1e17670b0c7ae60b0b75690b01c1e80a48f0f30a1db0f50a057bbf09fa224409e789c009e502f209ab27d409a1db52092144010920ce7608ebeb6908a72c0a08950e43088f795f087251d3085c176b081449f6074f2250074b5d11073fd10c070f36df070aecf807026b9106ebc43106c2c24006b61f4706afb1ff
  | 7, 2 => 0x16d844641643fc68156a3fbe154374e01534ddf31534abcd152170c7151e35b61506159014f4850c14e7e548149b2fa7144efdd514414c1c140f0ed413f56fbb13daa99113ce42b1139d78a81385e28b137923ba1372cc3f1363f217134d587613280508131eb4631310d67012eabd0012cbbc2e12b0e1e212823b45127b3aaa123adca1121fb30211fc568611d01dd711b36f4a11a227a211988a6a118c6d4b118c46061177e96e1172c26e1144f43311210e2b110559af10fc773910c7fa6a108cfe001050b23c10141fce0fe0a3c90fd0a5100fc190ed0f8420790f74b3680f6223ca0f5dc6490f57214b0ef476040ef2969a0eca37970ea6e3170e80bd94
  | 7, 3 => 0x1d2a34b11ce83cb21cda790a1cd790a11c80c65c1c6e34571c63a4d71c5313d81c315f761c0f44421c0643a41bcb1e011bb8f74e1b8030d91b6806801b65d54c1b62f1211b4f4f561afa74f51af67eca1ae3e1da1acca5451ac28db01aa648e61a9e91eb1a99b3b01a8dbaae1a87a70a1a71652f1a570f721a4a58311a3907311a30f85f19f9980a19ddb63b19c7782819ae387a199eaec519634af11962fd7b193e88851920441d1914fc2a18f1983d18cb713918c24ac5189580181872bd5d184e3ab7183284701806502417b6309617b2607c17b1f1c817b1d32f179c48df1796cb7217901b1b17810755177eda0f174ea8bb1729ac2717004fd616fbaba0
  | 7, 4 => 0x264d9ef0263175e02631451c262fa508261c8af82601180225eb9a4f25b89ca6259d8da1258e873d255afdcf254372e9253cda25252ace4f2529ba40250a03092506a0b624ff83c5249ea49f2472d4ab2471a8ce2459c9cf2414985723ef806b23eb368423b8a04d23b265cd238ab04e23652a6523409a6222ed2a9d22a3bbcf226d7d8d2202de7921e3414b21d5daf42184d89c217ed196213a9a2220ead85220c9c1ae20c055a7204b7c9920462c1920382f1d1ff3dd4f1fcf702f1fcc73f51fb992581fb62a671f98ce0e1f899b8d1f791b291f78b67e1f2e66891f12110a1ec984b91eb50c331eb298461ea79a7d1e8f61481e2b81f81dab99971d6d234a
  | 7, 5 => 0x2e101a972df7f1ac2dea47f82d6550922d6425a12d2b6d742d071ca02ccdb1ea2c859eb52c6d937b2c50f7382c3ea2d52c34a1b92c2992f32bf6dc8c2bdf66082bd0059c2bb0af8b2baa81232b8dea7b2b8a005e2b87033b2b8685c12b7114252b3b37ea2b30df8f2ae19a892ad0a5092ac773b92a9d5e432a5d79fa2a4e61932a4b6d182a4a82572a3a90682a27a5142a06c5c129e9720629e4b49c29dde4ea29c6cf97299fe5682983a403295d97d8293f56d129226b2b28ebf9f628c3ad69287b48c82851f6ac27c4550727ab1378278ed9b7277c3a412753fd5d274e78bd2747122a2745f89527208582271ad9002714baa926f6ea3726d5242426bd0a62
  | 7, 6 => 0x372e9e2036ed612f36ddb69236c3b1d936832b3f367bd5a13679bd593640502a3634bb6435f27805358ebba1350c99a434c74b6634bee40b348fba6c347272a93467a62734677af7345ab6b3344342de33f2621c33b5960933ad471233847d6033766556336a91f43363817b335fc523335176c4334fea2632d434863291bf373232d0b932118c3e31f4f8b531f24ecb31db529c31d4871731b73f8131a2e4423190dc5f31613ce9314651d0314090843104353d30fba6b33095d33d30816c6c3080456e3055364d304a52b42ff7b87a2ff301122faa2b8a2f7892502f2416f22ee6632b2ecf2eef2eb786172ea80e0c2e7a0d882e6cc0122e69e5f32e27fb17
  | 7, 7 => 0x3e7d958a3e7a8fa23e361aca3e3555fb3dfe63583dd43aa23dcb90463dc58a483db62f8d3da14df23d9c24e03d3e7ae03d1635e23cdc8dd73cc1bad43cb924943cacf2c93c5efc853c433dd23c2c75fc3c015fe63c002b623bdd90943b8ce6063b87d4923b3aabe03b0ea64b3aead3533ae14be13addbae83ace0e3b3ac4f6623abe24203abc8e173aa7aacb3aa231613a9ab39b3a85f4823a7ddccd3a57c02f3a5031b23a4393ed39d9d41139cbd28639bb85c739a7684f3976f127396477dc3939be7b38f3df8338c3b13838a7d11138a753a038a59e61388715f03880f44c387d5445384d475f3829a8853816e78b37fa6f0237d1487337550b1e3740730d
  | 7, 8 => 0x4736470a471a4d3846bf85b846b8453f4676249e4656b5424643b872462c94804608724445f23ab545d70f9f45bb241c4515633a44f4d1ab44e2ab7344b0689644ad6e67448907254486c548448231be446cbd9f446cba9b4445ba5f43c9771743a8ca3f4396461d438ff80c438f17a9432d84b642fc608542ba19c74284da7442833005427079ff424c4c20424790db422a361942277da041dfcd5141d70fd741cbe2ff41b873c841af1de7419a06ad413bce024122ce364112dc8440cc40d240b75d60409798c3408d48c040839c4b403d747c3ffecb513ff940e03fd328313f8bd8983f352b7e3f0493443eda31d93ed921173ec7cbd73e9d77c43e96e521
  | 7, 9 => 0x5082696e5047476c50232b2b4fcb43744faf28a74f9f60904f9427f34f8b62a64f6fb11b4f66e4164f5fcdb84ec8ec124e97d02b4e5bb0454e41bcd54e04bd664dfe1f9b4d98e0874d8202ab4d540a664d3c07334d00499b4ceea4194ccb9a864cb4ec5e4caf83244ca07d654c748c0b4c37e30b4c36f2d54c218af64c14d9b64bd683444b0f775a4b0e4d794b0b04444aee731c4aeb48004addfbef4ad59c3c4ace5af54ac48e834ab0156d4a9350554a7b28dd4a591ae44a459a1e4a37f1dc4a19660649cb09b7499baa82495edbab4940e83548cecad548c74cea489d33e34875141b48666f10483b4852482469614803dde247ace5ec479c97694761d006
  | 7, 10 => 0x58b17bcf58a5211e584c255758375ac25826a7b758124a3957f457f657edc7385799db115792889a577b2cae5774c6c757744a925763d4bd56ffe3f856fecba25650c0c75650ba99564df06a564cd9c556109434560ca62255ed917d55e83ebe55d34aa255c62d1f5575377955556c7655553ca955515802554b76b45541f196553faee45532e5cf552fd42c552797555521dac854a398b75447fe165440703c541cc95853c4a2df53b3476353a051c2539fb70c537b357c537591185340cfa95334e5fc531e5a6352e9b96352c8713852ac70c7524a1c8e522d62b2522b433f51ece33051b6b99151af35be51aa14cb51a9e064516553be5152bc3551031f22
  | 7, 11 => 0x6134fac060d42fbf60a38f91608f9fc26078262460658b226038f07d601d656c60098afc5fabcd6e5f9c5ee75f9acffd5f3ea5ae5ed321c55ec6f8e15ec50ac75eb2743b5e9bff2f5e82a44c5e7c3e1d5e383eca5e0f3ed15e087c065e02a8865db9c13b5d955b4b5d754deb5d364f065d301c7e5cedb5ce5cd7c2225cd73e855cbe27385cbba3c85c6db9cf5c4d3a2d5bfe72e55be5380a5bda49ce5bc633535ba815635b9f5b605b81a0f85b2506e05acb8e025ac7c3ef5ac5c4bc5ab183555a7ff8f95a72b9e85a6979915a2835d45a0bd5b25a050c2959b137c559950c415991e5e8595aeaaa594eb5f85930a6a0592c1d5f59281fb45920208258d5b13c
  | 7, 12 => 0x6cbce08d6cbb5ed46cb474c66c8e6f886c882f616c51eaa56c38737f6c3296b46c143f876bcc73d46b7b2ef16b5c601d6b57261c6b213c356b13e66e6add85e16a9d43936a8abebf69e0932769d6c02668b2dc0c6895608567e0104067d22a4c675ddda867151b2b66ee73d066a94fe065e4294a65dc17ac65d976a065d6ab2a65d1e83c65d04277657c0a9965242f4d64dfd48c64c59295649f4495647cb9876469f7f4644d32dc6410b2bd63e9e48d63e121ac63d1044863c926c863a44516637c5449636e3136636deb8462cc867b62b50b52628eb2db626d2d616253df93622efa9a6229cb1761a2c38c619a03096188b8df6158366a6153c994614a4f2c
  | 7, 13 => 0x77ef6cf777832d4b771c13f477136e23766244f97616f32976075a77760166ee75e2615d75b388a2759e6f81757c15b8757b427b7579c64c753d9d2375266ed375263a0b751961a77509b92374f6ca9674d4a1827479b2d774651f1973edad5573d981e473b115d773a7ace573a4c4ac73811ae573789424736815557360428373193a7172678802726392ff71ed38b3719cc06971947caa7192ca5a713f2db070e543237059c24a703fb79d702b0ab96fae515f6f912d356f8cf40a6f5099bd6f1f82ce6f1f106d6efde6bd6ef40c3f6eeb66f16ed34f626ece9c6c6e904fff6e1a5c066df1efcb6de03d8e6dd1fc7e6db0131d6d9200016d62b2fa6cc943ce
  | 7, 14 => 0x826247e0824eb5a982332a758228e0da81fbd2d081f0972c81e0115e81cc2a8581b4f33f816f34b7816d3e1781580c7480ea013280a68c03809e2e08805b63238056386b805117fe801132df800283407fff47b67fbd8fd37fb3d6997fa99b9f7f97811a7f8bcac37f8060637ea42c0b7e9f0a917e77dbba7e2afdd57e276b737e0903ce7dbb70a57d2bd44e7d1242987d0f7ecf7cca044c7cb1879f7c9f3cff7c84e8077c83af967c82ee757c27572a7c23bad17b8112ca7b725d927b1888567aecc11a7ad3e8237aca2dde7aa039ff7a8fc3f67a88864879f122c379da257c79d634dd796eafdc7963f71a7951c4cd78eed5bc78d89090787414467850946b
  | 7, 15 => 0x91fc0dbb91c7b7a6917100a590f1721590dcc00590339a7e902cfc4c8fa448e18f9c2e938f74cba78f4f514b8f39a2b98ecb14188e9fd5e88e99cdcf8e8d6b408e1f01a08e028cb38ddb50cd8d738df78cd8c9c38c974ef68c200d098c1f48968c0e233c8bfdf4d58bb489b78b7a7a0e8b57e1f68b1e4f0e8abd89988a68824b8a4db27089ed0fb089d100fc8987a095895da1b2890875eb88ceeab78891243a888c6286881892478811ec4987c3573f878129aa877cfac687759836864b202e85c832f4858f7529857823fb856caf4f85544cfb84ee574384874c3b8448f0218441d08b83f1de8983ee021c83ce1692838ac0ee831f601182eaa06c82c7966a
  | 7, 16 => 0xa2320423a1fea427a1d91d58a19caab0a1857cc8a115abe2a08c63d1a08846cfa0494e39a0425836a01d61a79fadce6f9fa6ef089f6392ea9efbfd489ed5739f9e5677459df9cae89d750f4f9c3e69ec9bbe73419b437fdc9ad747ee9a2e885999cb571f99971e03991b27fb98ed143198e50c8b98961743988b2fa9985c8ae697ea5e0a979a17989717a2cf9701ea0696f3123496e9205996da8aaa96a0d51596799329965a48949643fb8f958ee98c95276360950ceaab950cb5e39502e05c94caaeb994bdd7a794b3b8b294949fd69469fd359448cecb938a3b3a9383977f932a879192d7faf09252db5c9225b6b69217048f92168f8a9213db3e920b3ed9
  | 7, 17 => 0xb2a188c4b26ffc56b2425dd6b21e067fb1eed1ecb1b24590b1b11ecdb19af74eb14ac45cb10611ebb0f96e68b035523cb00a46d4b00716c9afe88e58af3b5224ae929545ae556299ad797884ad2e737dac982b46ac718d39ac69b26eabb9a4a5ab8b33a0aae1afd5aab1628eaa35f035aa315f39aa2f2383aa1a357ba9ef1aeda98d3820a9619dfca90a49bea8d0f3d9a8b1973fa8760445a873e03aa86afb8da825ba59a7d0f710a7afa024a7610cbca6c87b50a6ab4e93a658cddaa64b538ba6359b34a5946c5ca586c44aa577a744a4931fa6a429b105a40f88a4a40d109ba396f691a33d1983a319320da2dc46aaa2791861a258ea28a247b094a2321d71
  | 7, 18 => 0xc51c52f1c507f400c4e7116fc4cafd94c4395fc9c3e7cb06c39d8109c376521ec2b5a94ac2b40a7dc28a222dc23fa358c23e4c57c1d35e3ac0dd6a32c0d543d1c0c160b9c0a42101c018e0d8bfdd54f0bfaeaed7bfa3501bbf96e709bf8d6ae0bf1a848cbf1844f1becd91b6bea6560fbe917527bdf52dcbbd92a95bbd5d6ba3bc8076ecbc719643bc020913bad54f03ba2757acba269edbba194a24b9f50b96b9d54e0bb94723adb938a915b8f1fb70b8bf67a7b8914088b8913e5fb889aae2b83b18ebb7edbd88b757b192b72adef8b72795a0b7078f21b630e7cfb58d36cab576ce45b4b51984b40f9bbdb3b2543ab3262e17b317a2f9b2d11a59b2b45541
  | 7, 19 => 0xdc6b04c9dc519506dc3c6363db6ad876db689cc1db28d332db289e6adaad9165da80fdb6da64b752da5356a9da0dd384d9fecd6bd975f183d9636244d8b9aed2d8967328d7337eabd6c141add600965fd5db65ebd53e0a71d508bacdd3833cc9d32c1cb8d2f7b4e9d28c2cbad25900eed1fc1d95d1b9a983d0aa3c19d0a2ac4cd008f837cf7ad979cf55d13bcf497608cf043061cee290eecece43d4ce4c1563cdaaddabcd64ec68cd20b956ccf6ddbdcc6708b5ca88cfa9ca36f72ec9ba4db0c9657a82c927739ac9003f91c8c6cc26c82a6030c80445ddc7f70e4ac789269ec755f821c72d905cc724712bc6c321e4c6b6a2edc6512ef6c61fa833c5fbf0b1
  | 7, 20 => 0xfcbd7447fa34fcaffa2c6a3cf96e9569f85a25f9f78e2c79f5c1e1c3f52ff459f50cc7bcf40950dbf33f53faf2ebbb61f198a6b0f191ebe5f16e535af1579044f133e81ded4e817fecf84eb2ec00b598ebf20c9aeb2d3a73eb0ebcaaea11b4fce98e4303e9791160e8d7d9e8e8bccbe1e7afed9ae7a1654fe7653356e746edfde62a6f4be602a5fde50c8290e4ffbc24e49264a9e3a1bae8e383fce1e36832a1e304881ee2fbe6bee2bdd885e2bd4759e0681627dec81e43de69b789de49910edd854292dd000f29dc862405
  | 8, 0 => 0x13104e3e12db873b12a84d061211f22111d1d88811d01b4311448ad50e92f28b0e4fb8b50de931140d9f6b7d0d77857f0d74b0da0d698a340d6516340cfa1c960ce3a1940cd260b50cc041780c5fb4c20c5049be0c3e92340c0ccf680bd7b74b0ba1486e0b2993850b0869270ad60ace09fa9e2a092b8f9c08f86c73087a92bd082ff145079868f00793278c07710613068f62ed066a8eaf05e9753405e0a7e505bdf1830577d0a3050a336704bf360b049d6dc804904645043f37c40414db55033be0eb032b33c202883e7f0277a19402545a1201b0605f0189e042016dcc220158bbbb014df15e011295f000ebb82900b084d10046e71f00173af10002033f
  | 8, 1 => 0x21c9c502216ebe182163d27c2147529c20b115b5205e2262203da2e61f87ade41f4f14e61eb12ddc1eae64c41e9935611e35f3271e342a0d1e32c8bd1e083b981d90ce5d1d7eef7d1d3529e61d2354dc1d0dc18d1d068fc41cd98f451cd92ebb1cd684401cbcca2d1c8006ca1c25709f1bbb5a841b4d2e0f1b3864871b2f53181b2a1b441a68275a1a2beea619f35839198d8ca71986c9dc19678fbd19617c191943c71018d5444418a750cd1884d9661866b64a1822065417e28e5a17419b011722cc2d16e6f0031663104316358f38159c4985158359ff154661ab14b9c6cf149a304714556bda1450421913e3525113b047101386f6e3131c22af1310d670
  | 8, 2 => 0x31d5c51331b3a4e731a832a4319a6640317a79d331695f9d31608b22315e6d0d31068c8b30270e302fc44b4a2ee6632b2e9f1a022e76dd162e61ab732e0b513b2d61a0772cfe8baa2ce940be2ce5cc8a2c89ff622c34a3f12b8df1b82b6aadbc2afe8f892ab77d3a2a9d5e432a60d84a2a2be57a29d40014295570fc28ed15c028ebf9f628b524ff28aa56f727c86ce027928d5d275e4f8b26090c9525b927b025998c78251dd74624bd5bfd24824f202478b27c247396662471a8ce244f85382440c928242c3cd823f3ea9723d7257f23c969c6237910ba237879ae235b4fbf231d761923118a282300b10122fca62922e9eb6b228e34cd2209d19c21cbe984
  | 8, 3 => 0x4284f21b4279d604420de09a41d2ba7241557511410fe8db410dc2ff41040b2840f323c3408cc3d14070ae34406280f640233f1b3f1d96c23ed789053e9dade73e7b4a083e3f48e83e3944cd3d84f8733d7a20a63d70ba303cab3b713c8c6c9d3c7b23013c6175da3c3cbf563c184fef3c1289173b9177683b8ce6063b871b053b7d958c3b38d1943b15cef03acd28b63ab3211d3a50f01e3a38b3513a1bee3939f6b4383960505638e726bc388dcca53878c85f3827ee0d37fb621437b3d72f37a253e1372c3fc836a2eb1c367185c235f247c435976d0c35827ebf3504ed1c34d0a83334a00cf733fc92fb33f2621c338d7836333e00b932f9421c31e092cf
  | 8, 4 => 0x58c4358d58c343a4580f5fc257edc10f57e926fa5760eeba5704611555fee27c5594c6a355753779555a8620550dd84154d6727354b93f23549420bb546ba13c543b020354314da953f6f41853e07d8653cb4be35381864c5351cf4e533f63ac52f7f6c351f39fd2519ed55451075198502359954fc6e7994faa22814ee2bc574ebd91194da8f4434cd27fc54c6f1d974c58ec8d4c311f644ab946bd4a78947749e94c6949af714b4940e8354900857748bed9b248a9effc48939e914804d5fc4798003a4747e3be472e7e7746d85e8846332378462e98eb45f771e24510a4ff44e825794489072543df43f54396e01d437bd12c435d025842e6806942a55cae
  | 8, 5 => 0x6db70c7b6d24b0d56cfcf5106cacef1a6c8e6f886c89e82c6b98395b6b8e49d56b57cced6ae3be766ac4f2876abd5e5c6a8d91556a81586f69edbb7d67c29c5a678dbf05670c5de266a025b86669df0d65266fab6502caa064b99d7b6487373264622438644bc561643d719b6410b2bd63edbcfd63b6c334638bafba6332ef6762a76eed6264b51e62024a2361c86f05617824c860fb2eb96097cf70607c86716079009c5fab27c35fa4d81e5f7d64a05edbf8195d918e7d5bcd77f65b9baf7d5b010d7c5aff28a95ab747e55ab618ce5ab113415a9be19e5a583a115a53eb145a376bf659da9ec359c56d2059c099e659a1cb125951b361591d08e258dd22bd
  | 8, 6 => 0x86841043866edea0865afeb985b5c98c8514c83384fd79cf84cf08ca84a2e5e68497328f844c6c5983a7478f81a8ce8d819c95a781893f64817e227c816f34b780f3754e80d3927180cf09a48077f7d0801d00d07e584fb77e2ce4147d51b0c97d10b4f17d0f7ecf7ce5377a7ce22f9b7c05a95d7b493b557b1cf2827ad3bdb17aa6ecf27a467e047a22df93797bf145784884eb77cd118577b7dfe27796625a77623a57773e5d8b76c3ecaf75e033d1751961a77492c59d744c5cc77402973073dc2e14736897a97268cf16723fed6571925a98713dd40870f5dbfb70f3e5f970e0aa586f4ece2e6f2fff5a6f2c5a3f6f1918b96f08fe476e0f76f86e0c1890
  | 8, 7 => 0xa5def07ca5d3b17ea46e416ba4517c53a315ebbba2fe22daa22a26a8a2197813a1f99f92a0f68528a0d87936a0ccfbc8a0a4390aa002903a9fb5a3069eff3b5c9e3bcc189e0f73929d5b89a39d40370f9c76cc119c2d8d1f9b99ca9f9b9120009b42428999fc660d99f98738995c7e07993fb8ef98e725459838f0c69793c34c975135ef97383e08972ac9ef96e546a6960fd34d95c6b5d295341da39322a3da9309a8f8923cdc0f92168f8a9161bb3c9035213a8f84cd5a8f46e4898e8444958ca1daac8c91e9898c1f5b428c02962a8be55dee8aafdb068a225a3f88e3b4d688ad97d08889930d888972e98873cb318810e0768764d42b86e8295986aff2b3
  | 8, 8 => 0xc7cc73b7c78b1d3ec7027fbac6b6a2edc6800fbec4f802ddc4c66b10c4ba2247c3f62800c31187b3c2dc83ecc2c75249c26484bcc149ce2ac0efa638c089b454c054da1dc02b4a30c01a211ebfe5cb00be55b070be0d633fbde8fa0cbc873f25bc6a7a0dbc00cc2dbb354a2ebacfcfa2b9e80642b9b91e99b942eb94b8f31f33b8f176f0b8e4649cb7b85af0b711c482b68033b8b6032389b5d464eeb5303672b2f024d0b29783ddb1eed1ecb0dea830b0d076d1b06ec013af74ec45af2bedffade15bcfacc67250ac08488cabb011c0aba741d7ab3ba194a9e68176a9015c32a8ec3f60a7a4a166a78fea8da7412e11a6efef84a6aacc1fa69993e6a670b501
  | 8, 9 => 0xf949de1cf65c08bef6434438f5c1e1c3f5081779f4babccef49da91ff3e69ccbf39b6382f34467cff32f362cf2e325eaf1578a1bf08585f2eeb4bfacecdd5995ec5cb156ec0f9158ebd223c1e9e891b9e97364a9e7d3c92fe7d16286e7b2ef8fe65118bbe63c48d1e5ccaf69e53efb9de4dc7b0ce355cf7de2d24b33e2a2ceeee1adf2dee0c0605de084ee8cdf030dccdda5b298dd84ae39dbaddc7bdb2b6a15db163872da905ee0d9cab7a8d93e8c61d91cca71d8327811d65cc860d5efb305d5b97e78d24594e7d0c31960d07e75c4d019a6b1d004750ecf043061ced11fdcce2cc8fdce234b17cd9e00d8cc9ff8cacc8d94e3c9351a77c85a5c12c81f031e
  | 8, 10 => 0xff10122afcf578c6fc1f0c10fb974956fa660d3ff9f8dd78
  | 9, 0 => 0xfd8c2e70f9034649f5c1e1c3e6e8fb92e0009cf6ddcf75e4d5e99f61c8e7d80ac1fff3ebbdf5ef6ab81f6c9eaf6b4932a85a4709a1649e5497b38d5d979e5bba95c6afa98aab6e5f807e4b48805f7c74757b427b68906bd4672e5f9660f664b360d99f9b5d609c7e51bc40eb4faac72242e3220139d9d411388dcca529120b7428166d1d2675dec51c0587e806716fb106379493
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 4, 0 => 0x1c000000380000007
  | 5, 0 => 0x30a40101204802020000000e0000001c0000003e4440202429084040000001f102090165501204c48804040000001d0a4210100000007
  | 6, 0 => 0x40000001000a4882e5480200c028a402000000080000000e1480202208804040000001c000000380000006c6082402411008131820902654852010000000a0000000800a488000040102c48804078051480c000000100000005a490240000000014000000380000004000000044110080b2882902204802020000000f9110080b2020900000000070000000b891008080000003e2440203000000054941080f1220101000000070000000e0000001d0a4210000000007208804064110080a8a82101a1484203002922000052440c000000163041204c40824098520080800a2882800000050000000e00000010000000280000007
  | 6, 1 => 0xc2102400000000110a421008000000700292200000000170840901904402030028a20a0000001f18209022148420200210206005244170a40101e2440204820804079120080800a4882800000070000000e0000000c0000003104402000000000a0042040f00a2901e14802020000000f911008080000003000000050000000e00524407288490263081200c40824068521080300a49018014910000000004005244168a84101800000070029220b8420480800a488080000003409004040000001c000000151504203002922060000001c0000001800000010000000e00000008000000380000007c80824040000000b282090262440200
  | 6, 2 => 0xc89004058520080800000010014910042908407942048130a4010090440203c89004080000001c0000003e40412000000000d9010480c0000003e24402010000000885210800000000000000006429084060052440c000000300000007c810a4060000001c0000001640c920000080206411008000000002204802020028a20b8420480c0000003904402030000000f8520080902401022048020400000005492108010a42101000000004290840200524404000000380000007000000078801880b2020901801451010000000e0000001f1220102000000020000000f8c20480f204090265109204c888040585200800000000000145100
  | 6, 3 => 0xc40824048120080c000000380000004c210240584204808004288100000007409004098051480c0000003800000010000000a005244140000001e1480204208804020000001f084090090440201409004000000001f1820901800000070000000e00524414000000100084102c89004059521480f0a401018000000700000004005144140000002000000070000000f852008000000003e4440202c8108406005244171840902620412020000000e005144000040882000000040000000e000000190a42102000000070000000e005244150240101620412030000000f842048069284101e3041203c29004080000001c000000380145101
  | 6, 4 => 0xc290040794204810822010000145101c819240191200807224010261081204c610240794104813182090080108103ca8804060000001f2a4210062041204000000098052480000a2881e2041202ca90a400411008100000003e0145203c21024018420480c00000038000000720880404002144080000003e4081203208804028120081000a2880e4041200001082040000001f08409000000000700000007942048130840901a14842030000000e0041040f224010200000004000000060000001720209009044020120880400005144140000003e01492010000000e00000008000000380000002c2102408002044071a4010052504203
  | 6, 5 => 0x28a2060000001f2a4010080000007c48804040000000f184090200000000c29004040000001c822010100000002000000079110081300a290180000003000000018c10480c0000001e20412040000000f9010480c008208180000007c2102404000000040000002000000070000000e852108090a4210100000005c028a4064110080f182090200000004000000080000001f2820902000000020000000f842048080000003e2041204c81024098d2008000000000e4041203c61024020051440c0000003800000000000000a4110080b08409018000000600080204000000000000003624402030000000800524415024010162041202
  | 6, 6 => 0x4290840400000010000000080145105c408240188104810000000320480201c2900400000000100000003000000060029220a00018410000000121484204c028a4060000001c00a4880a048020342908401902048080000003a148420200000009805248000000002e0145203c2004405891008080000002614802020000000f91100810002008161480204000000038420480b288290200000007000000004110080c00828808000000740900408000000170a4010200000003c4082404000000040000003800000074290840594424813102090100000007429084099010480c00000026304120300102200000000130a40101e2041202
  | 6, 7 => 0xc8004406000000190a42101a1484203000000000000001f182090200000005ca9084060000000b102090080000002c2900408000000032a42100800000050000000400000004000000280000002ca082408000000008220102000411014290840885210808008088200000004c890040800000008002008180000001000000098810480f2240100e14802010000000e000000130a401026014920300000008002044000000002a1484202002922000000001c00a2882a048020042908403852008100000003c2085203
  | 7, 0 => 0xc208852108031a40100000000070028a20600000013084090100149103c488040000204407224010100000001208804018d1008000000002610c120000292201911008068a40900001491050000000191100809082010000084100c608240780514800000000300000000c21024040000001b122010061480200208804000000001c00010826444020142908400005244072020901610812000000c20984204807100310000000005c0292403891008070a40101000000060000000388104800822010080000005a280c4020a008806920110062002200c21024059510080720409000014510500102202000000100000003e1480201
  | 7, 1 => 0x4204002044100003081904402002088040200524414822010000000007c888040485210800000000280000001c028a403891008010a20900000811020000000f842048090a42101000000000000000841100808000000200145100ca804400001044129242100000000060000000f85200800000000200149105c418a4008521080400000038000000600292203902048040000001e3440200c290040081200807102090162041201c2102406000000140003082204802010000000e002044030840901000000050029220b45304800000000220480202c29004060a0188069203100000000070000000e0042440b220510100000004
  | 7, 2 => 0x6000000183420900000811000028a206000000148220101e54022000000000e00000008008488200000007c02924020000000082201010000a102c29004018052480c00000038000a1020000000e00000000000000300000007c2102402000000080000001e4440202c89004039110080700a4901e1480200000000040052440c00000036448020100102208000084080000002800000070000000e00100404000000380149103000822098c104803100310080000007a28804018810480000a488000000007c2900400000000080000003e14802000000000f850288080000003800801030000000e06008800000000280000003
  | 7, 3 => 0xe0000001f2a4010060149201c2814404002004100000003a04802010001c2018420480000000030000000600014204000000180000003800000040000000d810188000000001e4081202002922000021440b0a40100000000030028a2079010480d0a42100a14842020000000e0052440c0000002e10812020000000f884048040020082000000070000000b812108090240101800000050000000e0000000000408800000000700102206000000180000001001051020000c20400104410002008165440200ca9084004110080800000038000a102c28144018910080312201010000000700014204001004070a0110000149103
  | 7, 4 => 0xc0000001c0040882001491000000000800048410000000110440202c21024040020040c000000380002102409004000010440c00208810000000600292206000184050a4210000040103000142040000001e8a031000480a201a481c4008120080400030816408120300082200000000130840900000000074290840184204801024010080006103002122040000000834421010004010000292202000000140000002a10802000000000a0051440c0000000d14062000000000400524400004088264440202c40824058520080d0a42100000000070000000a000084040000002104402010000000e000000168a09100e1480200
  | 7, 5 => 0xe00524414000108180006104c68804018c20480c0000003e1081200c4082403890088090a4210064480201002922000000001c0000003e308120300082205805248001c0110000006102c4082402852108071020100001451050000000a0000001c000000300149101c890040200000014000000280149101000042099020480b1003100000000070000000f881048080000001000000050010820200000008008088100000005002922020001840c00000026108120000000002841008070a40101614802002088040000000010000000380040102c418240189018800000000380002104001022078c104808000000380149105
  | 7, 6 => 0xe0000001c000000280002102c48824040000001400a2881e40412000000000e00000014004288101802200208804040000001f222010080006100001002060000000c8220100904402000000000b842048000001081800000040000000e8410080000a288180000003000000080052440c0005081204802000000000a001044081c0310000000001c2900400000000030a40101214842020000000a000000040001081000801030d10a4018910080400000030010110440900404002104083440100000000070d080405852008000042080800000030000000a0000001c000508100000006c028a40241100800000508100002100
  | 7, 7 => 0xc0014404005244050240100601452010000000f8810080000a4881800000070000420285210800000108221484201000000021a204800004208180000007000000088521080b108090080145101c40824074502880000000008000a1020000000a0000001f184090060149201429084034900880300a490000000007000000020000001c0000003e20412000000c208812008080000001e11012020000000c000000080000001e54022000000000e0002840f024210064480202001082000051440f0a40100800841030000000f4910480000000038000a10200004208411008030a40100801051040000c2078031480300a49000000a104
  | 7, 8 => 0xc00144058d2008000000000a14412000008020788104804000308180000007c010a400000000180000001e20412020000000e000000140000002800000040000000e00000014008288080145100a2880400004144100080881610c92000000000a000284100000001800841040000000e0000001c0000001601492000000000c0000001f000510000000002429084008120080400090808000000540900403891008090240100514802000000c20580524804344210000006102c21024040000001b100310100000007c028a406002004080001081800000030028a206411008000000002e200220200000000000184132a4290021484201
  | 7, 9 => 0x500c40585200808004008206840200c4080402003144000000003e1081201c0292407852008031a201000000a10000000008000284100000002e40412010000000a00424404000000362440201ca0824040600880800000030000000400000004411008031820900e2440202c2102404411008080000003801491030000000e85210808000000280084103c4880402812008070a4010021484201c21024000000001f2240100e3480200c2900402000000140009082028022020000000a000000030a401016210520200000008000084008220101e10812000000000e00018410000000361480201409004020000001f0a4010000000005
  | 7, 10 => 0x1922008120080b0a401010380620000100207852008068a03100028022000010a2060052440c0001081104402000000000400104403020510100000003409004060010440c8220100028062020028a20b805248000001082000021040000000789100808000000100000005c028a400812008000000003620412020000000000214413102090000000002c08144000000001c0000003e548520020880401883048000001081868412020000000400000010000000380080103c808240588104808002008200000007c88804058d2008032a42900800000060700440184204804000000380000004a280440000524414000000180000006
  | 7, 11 => 0x40900405881048010a4210161081200c810240788018803084090100000003c60824040000001c0000003000000060000000584204803282090100084103c40044000000000c0001082210802020500c401490088029207100600c9200002082079520080000050811044020100000000812008001401101000000050020a209452108000000002800801040000000e0000000c0003081000000070002420989100800000000062440202000142038810080000000038000a1040000000f80524803122010080000005c081440400524401024010000000007000000041a1048048220101624412000000000000000008000000280000001
  | 7, 12 => 0xe002144010a421008000000520880402005144000000002600852010029220a0000001c0000003800000070d10a4000000001d0a42101000000020d100400005244042401101214842000000000f45100804000000061081201002122040000001f122010100000005000142000010040b102010000000005c690040000424413120310165402201a498a401881048072a4010000000007c4082403881048000000001801011040d082401842048000040081800851010000000b84204804000000080000007000000098420480b004290000145103c4082407950088040042880e20c12000010a20549200801024010000006103
  | 7, 13 => 0xc40824000020040c0000001614802000029220200000013008290100000006c60824019500880312201000000000700000007452008032220100800851040010a204000000131a2010000081102a281c40180524803224010080000006208804000000001f2220100800000070000000c1a10480000a4882e5485200000042040010440400408820000a101ca9004078c10480b00a4900e10812020000000c0040440400808820480620200000001952008030840901104402000000000000524414342010160145200000042060000001c0000003800000050000000b493248030a40101000021024290840380514804240510100149101
  | 7, 14 => 0xb80524804000000180002104a490a4019521480400000030008110200000006000000131a40100644802010000000c0000001c002008160085200c68804018420480308409000480a2020000000e005144150a42101a04802030029220788104803224010100040104c28044008521080c0042081000000060000c206002104090a4210180041101000242058910080400000026000a2002088040200514400000000251441200409004040000001c00608800380a200c290040200000018344090100000000000000060000001b0a40100800851040001420685210808000000380000007c40824064110080800a4882e1480202
  | 7, 15 => 0x44110080000000018000a103c48824040000001c00000032048020000000005810288000000002800401020000000a0000001c0000000e2440203c408240391100804000108100040102c8880404000284080000000800000070000000c000284030a4010180000007a498a401912008080000003e1480203ca9004020000000b20409018000000320880404000284040000003801011040000000e0000001c000308080000005429084020000000400a288000000007c210240600524404000000280000006c480c4008510480a920110064440202a281440388104803084090021481202000000034900880400000038000a100
  | 7, 16 => 0xc8102400852108031a401005240a200c2900405812108000000000800000050000c208001004100000003800000020010a2079521080c0000002a148420200082206000000040000002800000070000000a00000008002008004802201ca908400000000131a2010000084102ca80440000000018140310051484200c02924018910080000a2880000811030010820800200408002088200000006001002048521080000090816014920300000006000000100000001634402000000000f85200804000000260149201a4992400852108083440100624412000000c2000021440c822010163081203409004000000840b00a490000085103
  | 7, 17 => 0xc69004019120480b102090000000007000042000041441000010818008510400000008000484080000001630412000000000d451048000000003e1480200c09084040021040800408812148420000080208000000180000002634802000000000a0000841000a2881800000030000000e000000100000001000000050d10a405952108000001081000000040d108400000284069242900524062000000000e8521080b1a401000000000300000007842048040000000e108120100000006852108040000003a14842000000000e85210803102010163440200c29004000052440c0005080601492000000000a00000017102090180145101
  | 7, 18 => 0x42908400000084000042082001491010000000b88100800004288100145103c010a4000041040c008088220480202000142080000000b00a4900e54802000000000c0000001b1003101000000062088040391200808000000000000003000000080052440c14031005140a200c010a405950088072a0110000000007208804059010480800a4881e000a2020010a201881008050a42101e0149200000042080001840c3440100e1402200000000068120080000420825140620000100206000000140040081d24c12000d10a405951008040003081e2440200000042078810480000a488280000003001082000000001f0a40100e1480200
  | 7, 19 => 0x6852108010a42100d140a200c09084000000001000000016000a200c80824068521080b0a40100000000000000c204812008040042881d148020040900404000000041403101000000000010a2001a2108088220101e54842000000000d805248000005081e1480200c21024038910480800090826448020100000005950088031a20100214842010001420195210804004288200000005c08144040021040800a4880000851020000000e000000000000002e34802000d10a401952148029240900001451050029220788018800000508263480200c29004060000001d0240100e54852030000000b88008800000508100000004
  | 7, 20 => 0x852108030a4010080000000000042080021040d0a421000000000000000006852108010a4210161480202ca9084020000000712209000000000707004401491008071820901a1484201000000020000001f0840901214842030000000f852008030a4010080080100c6102405842048030a401010000000640900404000000010a4210165480201000000000000000c240110100000002ca8044061a2108000000002800000070000000b942048080000003600852000000000200404410000908261480201
  | 8, 0 => 0x400104400008288100040101000142040002840c000000080041102000042040000840000a28800008010000000008005244000000002800061020000000a00038400000308080084100000042000010440c00000020000210200100204001004000000002001011020000000a002144040020080000000060010a202000184000000001800401010010a20400204404000000180000003000142000021040000050808000000400000006002004040040880800061000000000a0000001c000000180149100000142020000001400050808008410000014202000084000020081000811020000c2000001840c000000200000005
  | 8, 1 => 0xa001044040020080800841000000000a0031440000010818000a100000042020001840000000018000000500100200000000080001080800841000001c2000000840400a288080002101001022000000840000a28808000a100001002000051440000030800000a101000000060000000c0001080800851030000000e0000000c00400800008510300004200000384000042080800841020028a2000000000c0042881800811000000420000204404008088080041100000822040040440400000028000210000000006000000000000001800000030000c2040020040000000018000a1000001c20000204400000508180000003
  | 8, 2 => 0x10a2000000000c000108180040102000242040000840000200808014510300004202000084080042881000000050000c202001044000020880800000050021220200018408006488000000003000822040000001400628800014910100014200000284000000002800841010020a2020020040c00050808000a10200000008001004000000001800801000000000a0000000c0000000800811010000c202002004000001080001491000001c2000051440000050810010510100102204001004000082880800c510000080202000284040042080000021010001420200514404000508000085101000802040001840800408818000a102
  | 8, 3 => 0x1002020004840400a48800000a1000000000a002144040000000800841000010a2000000000c000508080006103000000060010440400010810000210100202204000284000020081001491000010a20000210404000108000002102001082000051440000030800008410100100204000384000005081000811020000000c00210408000000180105102000000040021440800050808000a1000001420400038400000508100000003000000060010440800a2880000061000001420600000000000508000006102000042000010440c00000020008110000000008003244000001081000000050000000600424404000000100000001
  | 8, 4 => 0x20a2040010440000408818000a1020010a204003044000000001801011010010a206000000080005080000000040010020200104400000708000002102000802020004840400400810000210000004202005144040009081000401010000000800008408002008100000004000000000040440400608800004110000014206004144040005080801091020000000a0030440000a48808000000300108204002104040000002000000050000420000214400004088080041100001022020021440400200810000210100000008001044080040881000021020000c20200000014008488100000007000000060041440800000038000a100
  | 8, 5 => 0xc202005144000000002000411020000000a00210404000108100084101000000060000000c00428808000000400014204000284040042081000061010000c2020000000c0080881000000050000c2040010040c0003080800021010020a2040000000c00a288080000003000142020010040c0005081000000020010020400204404000908100012101000042020002840c0042880000021010010a204001044000000002000841020000420400008408000000280000006000042060020440400a2881800061020018a20000414404000000180000004000000040002840000050808000a100000142040000000c000708000000005
  | 8, 6 => 0x182200004044040042080800000050000420000314400000000180012101002022040020040400090808000a10200014202000000040042881000000040018a200002044040000001000811010001420000018408000108000084103000000060052440c002008000081100001082060000840400628800004010200014204000284000001080001011010010820400214400004288080012102000042040001840c00208800008510200000008001044000001080001451000000000a000284000000001800021030001420400204400000508000002103000142020000000c0080881000811020000c20000028408002008000040101
  | 8, 7 => 0xc20200524404004208080084100000042020031440000050800008510000004202000084000042080000c510000080206000184040003080800021010000000600214400000508000000006000042060000840000408800000000200014200000084000000001800021010000420000414408004288000000000001022040002840000000018000000600100206000084000042080000841020010a2000000001400010810000a1000020220400214408000000380041102000000000000001c0020080800401000018a2000000001400010800000000200014204001004000001080000851010000420400524404000308100081101
  | 8, 8 => 0x10a200000000100042880800000050000000200008400004008000101102001082000000840400200800004010100004202000084080020081000c51000000000a0002840400428800000000300102206000000040042880000121010001c2000031440000000020008110200014204000084000005080000841030001c2000000840000608800000a1000000c204002144080020080800021000000000e00000010000108000000004001822000000000000030800000a1020000420600304400004208000149101000802000004840800828808008510000000000002144080000001800401000018220000210408004288080000003
  | 8, 9 => 0x600008400000000300000000002022020000840c00000018008410000004204000384000009080800841020002420400008400000000200000002001822000041440400420808008410300000006003044000001081000000000010a20200048404000000080002101001082040052440c00000030000210200000000000084040000001801051020010a2000001840c000000280084100001082020000001c0001081000841020010a20000008408004288080000006002022020002840000408800000000500004200000084040005080000c110000004204002104040000001800c1100000802040041440400a488000006103
  | 8, 10 => 0x1080800121020010a20400210400000108000000001
  | 9, 0 => 0x80000000000000000000000800000000000000000000000000000000000001000000010000000400000000000000080000002000000020000000000000010000000300000000000000040000000800000000000000000000000000000100000001000000060000000c0000000800000010000000400000008000000100000001
  | _, _ => 0
def widthAt : Nat → Nat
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
  | 3 => 4
  | 4 => 43
  | 5 => 216
  | 6 => 584
  | 7 => 480
  | 8 => 156
  | 9 => 12
  | 10 => 1
  | _ => 0
def CN : Nat → Nat
  | 4 => 3
  | 5 => 14
  | 6 => 500
  | 7 => 1331
  | 8 => 646
  | 9 => 37
  | _ => 0
def facts : List SliceFact := [(Restriction7.dom, Restriction7.roots, Restriction7.goal, 9), (Restriction9.dom, Restriction9.roots, Restriction9.goal, 9), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 9), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 8), (Restriction15.dom, Restriction15.roots, Restriction15.goal, 8), (Restriction18.dom, Restriction18.roots, Restriction18.goal, 7), (Restriction21.dom, Restriction21.roots, Restriction21.goal, 7), (Restriction23.dom, Restriction23.roots, Restriction23.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 302, 9, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction7.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction9.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction15.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction18.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction21.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction23.lower⟩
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
private theorem tagChecked_300 : ∀ i, 300 ≤ i → i < 302 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 2 300 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 302 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split (range_split tagChecked_108 tagChecked_120) (range_split tagChecked_132 tagChecked_144)))) (range_split (range_split (range_split tagChecked_156 (range_split tagChecked_168 tagChecked_180)) (range_split tagChecked_192 (range_split tagChecked_204 tagChecked_216))) (range_split (range_split tagChecked_228 (range_split tagChecked_240 tagChecked_252)) (range_split (range_split tagChecked_264 tagChecked_276) (range_split tagChecked_288 tagChecked_300)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 4 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → dat.check 3 i = true := z3_0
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
private theorem z4_36 : ∀ i, 36 ≤ i → i < 43 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 7 36 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → dat.check 4 i = true := (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 216 → dat.check 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 z5_36)) (range_split (range_split z5_48 z5_60) (range_split z5_72 (range_split z5_84 z5_96)))) (range_split (range_split (range_split z5_108 z5_120) (range_split z5_132 z5_144)) (range_split (range_split z5_156 z5_168) (range_split z5_180 (range_split z5_192 z5_204)))))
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 584 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 8 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 584 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split z6_36 (range_split z6_48 z6_60))) (range_split (range_split z6_72 (range_split z6_84 z6_96)) (range_split z6_108 (range_split z6_120 z6_132)))) (range_split (range_split (range_split z6_144 (range_split z6_156 z6_168)) (range_split z6_180 (range_split z6_192 z6_204))) (range_split (range_split z6_216 (range_split z6_228 z6_240)) (range_split z6_252 (range_split z6_264 z6_276))))) (range_split (range_split (range_split (range_split z6_288 (range_split z6_300 z6_312)) (range_split z6_324 (range_split z6_336 z6_348))) (range_split (range_split z6_360 (range_split z6_372 z6_384)) (range_split z6_396 (range_split z6_408 z6_420)))) (range_split (range_split (range_split z6_432 (range_split z6_444 z6_456)) (range_split z6_468 (range_split z6_480 z6_492))) (range_split (range_split z6_504 (range_split z6_516 z6_528)) (range_split (range_split z6_540 z6_552) (range_split z6_564 z6_576))))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 480 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_12) (range_split z7_24 (range_split z7_36 z7_48))) (range_split (range_split z7_60 z7_72) (range_split z7_84 (range_split z7_96 z7_108)))) (range_split (range_split (range_split z7_120 z7_132) (range_split z7_144 (range_split z7_156 z7_168))) (range_split (range_split z7_180 z7_192) (range_split z7_204 (range_split z7_216 z7_228))))) (range_split (range_split (range_split (range_split z7_240 z7_252) (range_split z7_264 (range_split z7_276 z7_288))) (range_split (range_split z7_300 z7_312) (range_split z7_324 (range_split z7_336 z7_348)))) (range_split (range_split (range_split z7_360 z7_372) (range_split z7_384 (range_split z7_396 z7_408))) (range_split (range_split z7_420 z7_432) (range_split z7_444 (range_split z7_456 z7_468))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 156 → dat.check 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_12 z8_24)) (range_split z8_36 (range_split z8_48 z8_60))) (range_split (range_split z8_72 (range_split z8_84 z8_96)) (range_split (range_split z8_108 z8_120) (range_split z8_132 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 12 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 12 → dat.check 9 i = true := z9_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true :=
  span_ok (by decide +kernel : span (dat.check 10) 1 0 = true)
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → dat.check 10 i = true := z10_0
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, dat.check s i = true := by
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
def target (x : Fin 7 → Bool) : Bool := (312248723351729720163225313910817597608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114966

theorem PEqualNP.Outside.L_meta_114966 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248723351729720163225313910817597608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248723351729720163225313910817597608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312248723351729720163225313910817597608 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312248723351729720163225313910817597608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114966.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
