import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114741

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
def dom : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def goal : Nat := 0xaa88a080a888a0000000000000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (67, 83), (69, 77), (71, 79), (71, 87), (71, 103), (73, 77), (75, 79), (75, 91), (81, 83), (85, 87), (85, 93), (89, 91),
  (89, 93), (89, 121), (99, 103), (99, 115), (101, 103), (101, 109), (105, 109), (105, 121), (107, 111), (107, 123), (113, 115), (113, 121),
  (117, 119), (117, 125), (65, 77), (65, 79), (65, 83), (65, 87), (65, 91), (65, 93), (65, 103), (65, 109), (65, 111), (65, 115),
  (65, 119), (65, 121), (65, 123), (65, 125), (67, 127), (69, 127), (71, 127), (73, 127), (75, 127), (81, 127), (85, 127), (89, 127),
  (99, 127), (101, 127), (105, 127), (107, 127), (113, 127), (117, 127), (65, 127)]
def dictW : Nat → Nat
  | 0 => 0x888800008888000000000000000000008800880088008800000000000000000080808080808080800000000000000000222222222222222200000000000000000a0a0a0a0a0a0a0a000000000000000000aa00aa00aa00aa00000000000000000000aaaa0000aaaa000000000000000000000000aaaaaaaa0000000000000000
  | 1 => 0xa0a0a0a0000000000000000000000000a0a00000a0a000000000000000000000a080a080a080a0800000000000000000a000a000a000a000000000000000000088888888888888880000000000000000888888888888000000000000000000008888888800000000000000000000000088888080888880800000000000000000
  | 2 => 0xaa00aa00000000000000000000000000aa00a000aa00a0000000000000000000aa000000aa0000000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a0a0a8a8a0a00000000000000000a888a888a888a8880000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a000a0000000000000000000
  | 3 => 0xaa88aa88aa88aa880000000000000000aa88aa88aa00aa000000000000000000aa88aa88888888880000000000000000aa88aa88000000000000000000000000aa88aa00aa88aa000000000000000000aa880000aa8800000000000000000000aa00aa00aa00aa000000000000000000aa00aa00a000a0000000000000000000
  | 4 => 0xaaaaa000aaaaa0000000000000000000aaaa8888aaaa88880000000000000000aaaa8888000000000000000000000000aaaa0000aaaa00000000000000000000aaaa0000888800000000000000000000aaaa0000000000000000000000000000aaa0aaa0aaa0aaa00000000000000000aaa0aaa0000000000000000000000000
  | 5 => 0xaaaaaaaa888800000000000000000000aaaaaaaa880088000000000000000000aaaaaaaa000000000000000000000000aaaaaa00aaaaaa000000000000000000aaaaa0a0aaaaa0a00000000000000000aaaaa0a0aaaa00000000000000000000aaaaa0a0a0a0a0a00000000000000000aaaaa0a0000000000000000000000000
  | 6 => 0xaaaaaaaaaaaa00000000000000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaaa0a000000000000000000000aaaaaaaaa000a0000000000000000000aaaaaaaa888888880000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0xbb73fff9f9f3c3cd9fffff0f1c7e78ffffe1fe07fc0fffffc003fff
  | 1 => 0x20400000c00300002000000000e76eaffffcf3f22
  | 2 => 0x122a00006181ba24000000c3000048000001860000004000000001c
  | 3 => 0x440000060600008100000c001800002000000000e00000000000000
  | 4 => 0x448c0006060c3c24540000c30375123000181830f22000003030000
  | 5 => 0x180000007800000200000000e0000400000001c002b57000333c6df
  | 6 => 0x193000007871c00200000000e00064c00001e1c700c0000003c0000
  | 7 => 0x1b3a000079f1fa36600000f3e38068a80001e606e8d0000003cc000
  | 8 => 0x60000007800000c000000f00000176f00019f9f7f2e0000033f0000
  | 9 => 0x61c00007807e00e7d4000fc3ff75c800001f8600030e00003c03f00
  | 10 => 0x65cc0007867e3ccb80000f0cfc019230001e1830f32000003c30000
  | 11 => 0x7e000007ff8000fc40000fff0301f800001ffe0003cf80003fc3fe0
  | 12 => 0x7e8c0007ff8c3cfd00000fff1801f800001ffe0003f150003ffc0dd
  | 13 => 0x1ff00001ffff803f980003fff8e0
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0xd0a1d15302000064c5070c6400003860ba03b000000fc001fef
  | 1 => 0xfffeb0e2c11713fffd1120c02313fff8a9488a12e0000a2868e3422
  | 2 => 0xfffebaf2e397bbfffd75c5c72e67fffae80b8e0087fff5d7971cbdd
  | 3 => 0xffff2e062e8021fffe428c005823fffcbd78bab3f7fff868e161466
  | 4 => 0xffffbffeefbfffffff7ffddf7ffffffcbd78bab3f7fff978f175476
  | 5 => 0xffffcc057c4001ffff9b3af8f39bffff061541e407fffdfff77dfff
  | 6 => 0xfffffdfffd7fdfffffe3cfa2fe27ffff3675f1e737fffe68ebe3466
  | 7 => 0xffffffffffffffffffff3ffff3dbfffffbdfff5eeffffff03ffe010
  | 8 => 0xfffff0e7d15713ffffe00fa28003ffffbf7dfbf7f7ffff703bf6010
  | 9 => 0xfffffdfffd7fdffffff7efe7ff77ffffe81fcf0087ffff8f3e8bf89
  | 10 => 0xffffffffffffffffffffcffffe67fffffd7fffb3f7fffff03ffe010
  | 11 => 0xfffffee7ffd733fffffd2fffa353fffff81fff0087ffffefffebfef
  | 12 => 0xffffff5fffecfdfffffe8fffd863fffffc7fffa3b7fffff7bffebdd
  | 13 => 0x3ffffff9ffffccffffffcffffcf6
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 2, 0 => 0xa982ce47503a5928e37913
  | 3, 0 => 0x91740b489944a49594474cea64b4cab64b49183cb48d94494c247914ba47d14d6964b492030b4d247514
  | 4, 0 => 0xb676512d6d91e44b5b64651216db1544b59206512d6d91934b5ba46512d6891944b5b646502d6d91b44b5b699192d6d9994475b647d1196d69944b5b646112d6471944b5b636512d7191944b5be46512d6d91944a5d626512d6d9195055d245d12d7291944b5ce464f2d709194495b64652456da9944b5b64759456d92130b5b645912d6591944b5
  | 4, 1 => 0x2d9194cb5b6b64e2d6d91944b5
  | 5, 0 => 0xb646512c2602d91944b5d6d91944b6b647d944b6b6b91944b6b646512c96b646513cb6b6485944b602d9112c25b6489944b602d6512c15b6465138b6b646512c46b6c91944b6b646512c36b6465130b602d9192c3502d91944450246512c05b6465444b6b646512c16b6465744b6c2d91944b6b646512c06ced91944b6b646512c76b6691944b6b6465544b6d2d91944b6b646512c66b646512c56
  | 6, 0 => 0x2d91944b5
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 2, 0 => 0xc7e74c0f8f7490d8730b9b5b5f0a1d02
  | 3, 0 => 0xc3f8f77491ed51c87b2f704477e8d5556fdc44176f787abc45b8d18f36c33b40314cf4be1c40b510108f427604055003
  | 4, 0 => 0xfa3e6b78ee691d0be4bd492fe0da2293df370a34d4be4550ce68d99dc4094704c2d5dfe9b10ed2c197fd140393a388799361ea8389deb51088e8046784a2a3ca82b25ef7792c12065c9113a3575b2c2356cb11b0403d8ac53b4800f13b226b7d39fed49a3889b69f26a66ed81f7a04021d71efcd12f7cf45119f96e60771107304c60e580406370702c1a4df
  | 5, 0 => 0xfb1877f4e4bd492fe47d1aa6d3b032e1ce7f3c3dc5e5bec1b930c593b84012e6a9b21cbaa8c06b7da8bdb741a53347cc92a35e639276bdc18ea935db8b544fde85fe85d87554f1e8565c6ad5429b1e78409f250d3bf5770f2f144a612bd8ce80292d9b4c125aeedb107a390209f72e11083447a4046481cd021a1bcf
  | 6, 0 => 0xe4bd492f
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
end Restriction0
namespace Restriction1
def dom : Nat := 0xff0000000000000000000000
def goal : Nat := 0xe80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (89, 91), (89, 93), (90, 91), (90, 94), (92, 93), (92, 94), (88, 91), (88, 93), (88, 94), (89, 95), (90, 95), (92, 95),
  (88, 95)]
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
def dom : Nat := 0xff000000ff0000000000000000000000
def goal : Nat := 0xea000000e80000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953138925153547590470800371487866880, 89, 121)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction2
namespace Restriction3
def dom : Nat := 0xff00ff00ff00ff000000000000000000
def goal : Nat := 0xea00e000e800e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def essential : List (Nat × Nat × Nat) := [(338953139004072225094913792896307036160, 75, 91)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction2.lower)
end Restriction3
namespace Restriction4
def dom : Nat := 0xffff0000ffff00000000000000000000
def goal : Nat := 0xeac80000e8c800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8)]
theorem lower : Lower dom roots goal 6 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction3.lower
end Restriction4
namespace Restriction5
def dom : Nat := 0xff00ff000000000000000000
def goal : Nat := 0xe800e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(78918677504442992524819169280, 75, 91)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction1.lower)
end Restriction5
namespace Restriction6
def dom : Nat := 0xffffffff0000000000000000
def goal : Nat := 0xe8c8e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(78919881707896124284348661760, 69, 77)]
theorem lower : Lower dom roots goal 6 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction5.lower)
end Restriction6
namespace Restriction7
def dom : Nat := 0xaaaaaaaa00000000
def goal : Nat := 0xaa88a00000000000
def roots : List Nat := [272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (35, 51), (37, 45), (39, 47), (39, 55), (41, 45), (41, 57), (43, 47), (43, 59), (49, 51), (49, 57), (53, 55), (53, 61),
  (33, 45), (33, 47), (33, 51), (33, 55), (33, 57), (33, 59), (33, 61), (35, 63), (37, 63), (39, 63), (41, 63), (43, 63),
  (49, 63), (53, 63), (33, 63)]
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
end Restriction7
namespace Restriction8
def dom : Nat := 0xcc00cc0000000000cc00cc00000000
def goal : Nat := 0xc800c00000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def moves : List (Nat × Nat) := [(0x22222222222222222222222222222222, 1), (0xf0f0f0f0f0f0f0f0, 60), (0xff00ff00ff00ff00, 56)]
theorem lower : Lower dom roots goal 4 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction7.lower
end Restriction8
namespace Restriction9
def dom : Nat := 0xcccccccc00000000cccccccc00000000
def goal : Nat := 0xc8c8c0c000000000c8c8c00000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(271166648751681983027843099020562006016, 38, 46)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction9
namespace Restriction10
def dom : Nat := 0xcccccccccccccccc0000000000000000
def goal : Nat := 0xc8c8c0c0c8c8c0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction10
namespace Restriction11
def dom : Nat := 0xf0f0f0f0f0f0f0f00000000000000000
def goal : Nat := 0xe0c0e0c0e0c0e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction9.lower
end Restriction11
namespace Restriction12
def dom : Nat := 0xff00ff0000000000ff00ff00000000
def goal : Nat := 0xc800c00000000000c8000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(1059244721686257746202512105549070336, 49, 51)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction8.lower)
end Restriction12
namespace Restriction13
def dom : Nat := 0xff00ff00ff00ff0000000000000000
def goal : Nat := 0xc800c000c800000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction13
namespace Restriction14
def dom : Nat := 0xffff0000ffff0000000000000000
def goal : Nat := 0xe0c00000e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340282366841710300967557013907638845440]
def moves : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xff000000ff000000ff000000ff00, 8), (0xffffffff00000000, 32)]
theorem lower : Lower dom roots goal 5 :=
  lower_iso moves (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Restriction12.lower
end Restriction14
namespace Restriction15
def dom : Nat := 0xff00ff00000000000000000000000000
def goal : Nat := 0xea00e000000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 340277174703306882242637262502835978240]
def xs : List Nat := roots.map (· &&& dom)
def pairs : List (Nat × Nat) := [
  (105, 109), (105, 121), (106, 110), (107, 111), (107, 123), (108, 109), (108, 110), (120, 121), (122, 123), (122, 126), (124, 125), (124, 126),
  (104, 109), (104, 110), (104, 111), (104, 121), (104, 123), (104, 125), (104, 126), (105, 127), (106, 127), (107, 127), (108, 127), (120, 127),
  (122, 127), (124, 127), (104, 127)]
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
def dom : Nat := 0xffffffff000000000000000000000000
def goal : Nat := 0xeac8e0c0000000000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240]
def essential : List (Nat × Nat × Nat) := [(338958310939602478766428906920565800960, 101, 109)]
theorem lower : Lower dom roots goal 5 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction15.lower)
end Restriction16
namespace Restriction17
def dom : Nat := 0xffffffffffffffff0000000000000000
def goal : Nat := 0xeac8e0c0e8c8e0000000000000000000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440]
def pairs : List (Nat × Nat) := [
  (67, 83), (69, 77), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (73, 77), (74, 78), (75, 79), (75, 91),
  (76, 77), (76, 78), (81, 83), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (89, 91), (89, 93), (89, 121), (90, 91),
  (90, 94), (92, 93), (92, 94), (98, 102), (99, 103), (99, 115), (100, 102), (101, 103), (101, 109), (105, 109), (105, 121), (106, 110),
  (107, 111), (107, 123), (108, 109), (108, 110), (113, 115), (113, 121), (114, 115), (114, 118), (116, 118), (117, 119), (117, 125), (120, 121),
  (122, 123), (122, 126), (124, 125), (124, 126), (64, 77), (64, 78), (64, 79), (64, 83), (64, 86), (64, 87), (64, 91), (64, 93),
  (64, 94), (64, 102), (64, 103), (64, 109), (64, 110), (64, 111), (64, 115), (64, 118), (64, 119), (64, 121), (64, 123), (64, 125),
  (64, 126), (67, 127), (69, 127), (70, 127), (71, 127), (73, 127), (74, 127), (75, 127), (76, 127), (81, 127), (82, 127), (84, 127),
  (85, 127), (89, 127), (90, 127), (92, 127), (98, 127), (99, 127), (100, 127), (101, 127), (105, 127), (106, 127), (107, 127), (108, 127),
  (113, 127), (114, 127), (116, 127), (117, 127), (120, 127), (122, 127), (124, 127), (64, 127)]
def dictW : Nat → Nat
  | 0 => 0xcccccccc000000000000000000000000aaaaaaaa00000000000000000000000033ff33ff0000000000000000000000003333ffff000000000000000000000000333333330000000000000000000000000fff0fff0000000000000000000000000f0fffff0000000000000000000000000f0f0f0f0000000000000000
  | 1 => 0xffffffff000000000000000000000000fffff0f0000000000000000000000000ffffcccc000000000000000000000000ffff0000000000000000000000000000fff0fff0000000000000000000000000ffccffcc000000000000000000000000ff00ff00000000000000000000000000f0f0f0f00000000000000000
  | 2 => 0xff00ff0fff0fff000000000000000000ff00ff00ff00ff000000000000000000f0f0f000f0f0f0000000000000000000cccccc00cccccc000000000000000000aaaaaa00aaaaaa00000000000000000033ffff0033ffff00000000000000000000ffff3333ffff00000000000000000000ffff0000ffff0000000000000000
  | 3 => 0xc0c0c0c0c0c0c0c00000000000000000aaa0aaa0aaa0aaa00000000000000000a0aaaaa0a0aaaaa00000000000000000a0a0a0a0a0a0a0a00000000000000000303030303030303000000000000000000ffffff00ffffff000000000000000000ffff0000ffff00000000000000000000ff0fff00ff0fff0000000000000000
  | 4 => 0xf0f0f0f0f0fffff00000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0000000000000000000000000f0f00000f0f000000000000000000000f0c0f0c0f0c0f0c00000000000000000f000f000f000f0000000000000000000ccc0ccc0ccc0ccc00000000000000000c0ccccc0c0ccccc0000000000000000
  | 5 => 0xfff00000fff000000000000000000000ff00ff00ff00ff000000000000000000f3f0f3f0f3f0f3f00000000000000000f0fffff0f0fffff00000000000000000f0f3f3f0f0f3f3f00000000000000000f0f0fff0f0f0fff00000000000000000f0f0f0f3f3f3f3f00000000000000000f0f0f0f0fff0fff0000000000000000
  | 6 => 0x30f030f030f030f000000000000000003030f0f03030f0f00000000000000000303030303030303000000000000000002a2a2a2a2a2a2a2a000000000000000022aa22aa22aa22aa00000000000000002222aaaa2222aaaa0000000000000000222222222222222200000000000000000fff0fff0fff0fff0000000000000000
  | 7 => 0x3333333333ff33ff0000000000000000333333333333ffff0000000000000000333333333333333300000000000000003333333300000000000000000000000033333030333330300000000000000000333300003333000000000000000000003300ff003300ff00000000000000000033003300330033000000000000000000
  | 8 => 0x3c3c3c3c3c3c3c3c000000000000000033ff33ff33ff33ff0000000000000000333f333f333f333f00000000000000003333ffff3333ffff00000000000000003333cccc3333cccc000000000000000033333f3f33333f3f0000000000000000333333ff333333ff0000000000000000333333333f3f3f3f0000000000000000
  | 9 => 0x555555555555ffff00000000000000005555555555555555000000000000000050f050f050f050f000000000000000005050f0f05050f0f000000000000000004c4c4c4c4c4c4c4c000000000000000044cc44cc44cc44cc00000000000000004444cccc4444cccc00000000000000003f3f3f3f3f3f3f3f0000000000000000
  | 10 => 0x555f555f555f555f00000000000000005555ffff5555ffff00000000000000005555777755557777000000000000000055555f5f55555f5f0000000000000000555555ff555555ff000000000000000055555555777777770000000000000000555555555f5f5f5f00000000000000005555555555ff55ff0000000000000000
  | 11 => 0x808080808080808000000000000000007f7f7f7f7f7f7f7f000000000000000077777777777777770000000000000000707070707070707000000000000000005f5f5f5f5f5f5f5f00000000000000005757575757575757000000000000000055ff55ff55ff55ff000000000000000055775577557755770000000000000000
  | 12 => 0x8888888888008800000000000000000088888888808080800000000000000000888888880000000000000000000000008888880088888800000000000000000088888080888880800000000000000000888800008888000000000000000000008880888088808880000000000000000088008800880088000000000000000000
  | 13 => 0xa080a080a080a0800000000000000000a000a000a000a00000000000000000008f8f8f8f8f8f8f8f00000000000000008a8a8a8a8a8a8a8a000000000000000088aa88aa88aa88aa00000000000000008888aaaa8888aaaa00000000000000008888888888888888000000000000000088888888888800000000000000000000
  | 14 => 0xa0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a000000000000000000000a0a0a0a0a000a0000000000000000000a0a0a0a0808080800000000000000000a0a0a0a0000000000000000000000000a0a0a000a0a0a0000000000000000000a0a08080a0a080800000000000000000a0a00000a0a000000000000000000000
  | 15 => 0xa8a8a8a8888888880000000000000000a8a8a0a0a8a8a0a00000000000000000a8a88888a8a888880000000000000000a8a0a8a0a8a0a8a00000000000000000a888a888a888a8880000000000000000a2a2a2a2a2a2a2a20000000000000000a0aaa0aaa0aaa0aa0000000000000000a0a0aaaaa0a0aaaa0000000000000000
  | 16 => 0xaa888888aa8888880000000000000000aa880000aa8800000000000000000000aa0aaa0aaa0aaa0a0000000000000000aa00aa00aa00aa000000000000000000aa00a000aa00a0000000000000000000aa000000aa0000000000000000000000a8a8a8a8a8a8a8a80000000000000000a8a8a8a8a0a0a0a00000000000000000
  | 17 => 0xaa88aa88a888a8880000000000000000aa88aa88888888880000000000000000aa88aa88000000000000000000000000aa88aa80aa88aa800000000000000000aa88aa00aa88aa000000000000000000aa88a888aa88a8880000000000000000aa88a080aa88a0800000000000000000aa88a000aa88a0000000000000000000
  | 18 => 0xaaaa8888888888880000000000000000aaaa2222aaaa22220000000000000000aaaa0000aaaa00000000000000000000aaa8a0a0aaa8a0a00000000000000000aaa0aaa0aaa0aaa00000000000000000aaa0aaa0a0a0a0a00000000000000000aaa0a0a0aaa0a0a00000000000000000aa88aa88aa88aa880000000000000000
  | 19 => 0xaaaaaa00000000000000000000000000aaaaa0a0aaaaa0a00000000000000000aaaaa0a0a8a8a0a00000000000000000aaaaa0a0a0a0a0a00000000000000000aaaaa0a0000000000000000000000000aaaaa080aaaaa0800000000000000000aaaaa000aaaaa0000000000000000000aaaa8888aaaa88880000000000000000
  | 20 => 0xaaaaaaaa222222220000000000000000aaaaaaaa0a0a0a0a0000000000000000aaaaaaaa00aa00aa0000000000000000aaaaaaaa0000aaaa0000000000000000aaaaaaaa000000000000000000000000aaaaaa00aaaaaa000000000000000000aaaaaa00aaaaa0000000000000000000aaaaaa00aa88aa000000000000000000
  | 21 => 0xaaaaaaaaa8a8a8a80000000000000000aaaaaaaaa0a0a0a00000000000000000aaaaaaaaa0a000000000000000000000aaaaaaaaa000a0000000000000000000aaaaaaaa888888880000000000000000aaaaaaaa888800000000000000000000aaaaaaaa880088000000000000000000aaaaaaaa808080800000000000000000
  | 22 => 0xb3b3b3b3b3b3b3b30000000000000000afafafaf0f0f0f0f0000000000000000afaf0f0fafaf0f0f0000000000000000af0faf0faf0faf0f0000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaa00000000000000000000aaaaaaaaaa00aa000000000000000000aaaaaaaaaa0000000000000000000000
  | 23 => 0xc0c0c0c0c000c0000000000000000000c0c0c0c0000000000000000000000000c0c0c000c0c0c0000000000000000000c0c00000c0c000000000000000000000c000c000c000c0000000000000000000bbbbbbbb333333330000000000000000bbbb3333bbbb33330000000000000000bb33bb33bb33bb330000000000000000
  | 24 => 0xc8c0c8c0c8c0c8c00000000000000000c3c3c3c3c3c3c3c30000000000000000c0f0c0f0c0f0c0f00000000000000000c0ccc0ccc0ccc0cc0000000000000000c0c0f0f0c0c0f0f00000000000000000c0c0ccccc0c0cccc0000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c000000000000000000000
  | 25 => 0xccc0c0c0ccc0c0c00000000000000000cc00cc00cc00cc000000000000000000cc00c000cc00c0000000000000000000cc000000cc0000000000000000000000c8c8c8c8c8c8c8c80000000000000000c8c8c8c8c0c0c0c00000000000000000c8c8c8c0c8c8c8c00000000000000000c8c8c0c0c8c8c0c00000000000000000
  | 26 => 0xcccccccc000000000000000000000000cccccc00cccccc000000000000000000ccccc0c0ccccc0c00000000000000000ccccc0c0c0c0c0c00000000000000000ccccc0c0000000000000000000000000cccc0000cccc00000000000000000000ccc0ccc0ccc0ccc00000000000000000ccc0ccc0c0c0c0c00000000000000000
  | 27 => 0xccccccccc000c0000000000000000000cccccccc888800000000000000000000cccccccc880088000000000000000000cccccccc808080800000000000000000cccccccc333333330000000000000000cccccccc0c0c0c0c0000000000000000cccccccc00cc00cc0000000000000000cccccccc0000cccc0000000000000000
  | 28 => 0xccff00ffccff00ff0000000000000000ccccffffccccffff0000000000000000cccccccccccccccc0000000000000000cccccccccccc00000000000000000000cccccccccc00cc000000000000000000cccccccccc0000000000000000000000ccccccccc0c0c0c00000000000000000ccccccccc0c000000000000000000000
  | 29 => 0xcfcfcfcfcfcfcfcf0000000000000000cfcfcfcf0f0f0f0f0000000000000000cfcfcfcf000000000000000000000000cfcf0f0fcfcf0f0f0000000000000000cfcf0000cfcf00000000000000000000cf0fcf0fcf0fcf0f0000000000000000ccffccffccffccff0000000000000000ccffccff00ff00ff0000000000000000
  | 30 => 0xeac8eac8eac8eac80000000000000000eac0eac0eac0eac00000000000000000e0e0e0e0e0e0e0e00000000000000000e0e0e0e0c0c0c0c00000000000000000e0e0e0c0e0e0e0c00000000000000000e0e0c0c0e0e0c0c00000000000000000e0c0e0c0e0c0e0c00000000000000000d5d5d5d5d5d5d5d50000000000000000
  | 31 => 0xececa0a0ececa0a00000000000000000eccceccceccceccc0000000000000000eca0eca0eca0eca00000000000000000eaeaeaeaeaeaeaea0000000000000000eaeaeaeac0c0c0c00000000000000000eaeaeac0eaeaeac00000000000000000eaeae0e0eaeae0e00000000000000000eaeac0c0eaeac0c00000000000000000
  | 32 => 0xeecc0000eecc00000000000000000000eeaaeeaaeeaaeeaa0000000000000000eeaaeeaacc00cc000000000000000000eeaacc00eeaacc000000000000000000ee00ee00ee00ee000000000000000000ee00ec00ee00ec000000000000000000ecececececececec0000000000000000ececececa0a0a0a00000000000000000
  | 33 => 0xeeeeaaaacccc00000000000000000000eeee0000cccc00000000000000000000eecceecceecceecc0000000000000000eecceecce000e0000000000000000000eecceeccaa00aa000000000000000000eecceecc000000000000000000000000eecce000eecce0000000000000000000eeccaa00eeccaa000000000000000000
  | 34 => 0xeeeeeeeecccccccc0000000000000000eeeeeecceeeeeecc0000000000000000eeeeeecc000000000000000000000000eeeeececeeeeecec0000000000000000eeeeecec000000000000000000000000eeeecccceeeecccc0000000000000000eeeeccccaaaa00000000000000000000eeeecccc000000000000000000000000
  | 35 => 0xf0c0f0c0c0c0c0c00000000000000000f0c0f0c0000000000000000000000000f0c0c0c0f0c0c0c00000000000000000f0c00000f0c000000000000000000000f000fffff000ffff0000000000000000f000f000f000f0000000000000000000f0000000f00000000000000000000000eeeeeeeeeeeeeeee0000000000000000
  | 36 => 0xf0f0f0f000f000f00000000000000000f0f0f0f00000f0f00000000000000000f0f0f0f0000000000000000000000000f0f0f000f0f0f0000000000000000000f0f0c0c0f0f0c0c00000000000000000f0f0c0c0c0c0c0c00000000000000000f0f00000f0f000000000000000000000f0c0f0c0f0c0f0c00000000000000000
  | 37 => 0xf0f0f0f0c0c0c0c00000000000000000f0f0f0f0c0c000000000000000000000f0f0f0f0c000c0000000000000000000f0f0f0f0a0a000000000000000000000f0f0f0f0a000a0000000000000000000f0f0f0f0808080800000000000000000f0f0f0f0303030300000000000000000f0f0f0f00f0f0f0f0000000000000000
  | 38 => 0xf300f300f300f3000000000000000000f0fff0fff0fff0ff0000000000000000f0f0fffff0f0ffff0000000000000000f0f0ffff0000ffff0000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f000000000000000000000f0f0f0f0f000f0000000000000000000f0f0f0f0f00000000000000000000000
  | 39 => 0xf8f8f0f0f8f8f0f00000000000000000f8f88888f8f888880000000000000000f888f888f888f8880000000000000000f3f3f3f3f3f3f3f30000000000000000f3f3f3f3333333330000000000000000f3f3f3f3000000000000000000000000f3f33333f3f333330000000000000000f333f333f333f3330000000000000000
  | 40 => 0xfaf0aa00faf0aa000000000000000000fac8f000fac8f0000000000000000000faaafaaaf000f0000000000000000000faaaf000faaaf0000000000000000000fa00fa00f000f0000000000000000000fa00f000fa00f0000000000000000000f8f8f8f8f8f8f8f80000000000000000f8f8f8f8888888880000000000000000
  | 41 => 0xfafaaaaaf0f000000000000000000000fafa0000fafa00000000000000000000faf8faf8faf8faf80000000000000000faf8faf8000000000000000000000000faf80000faf800000000000000000000faf0faf0faf0faf00000000000000000faf0faf0aa00aa000000000000000000faf0faf0000000000000000000000000
  | 42 => 0xfafafafaf0f0f0f00000000000000000fafafaf0fafafaf00000000000000000fafafaf0000000000000000000000000fafaf0f0fafaf0f00000000000000000fafaf0f0c8c800000000000000000000fafaf0f0aaaa00000000000000000000fafaf0f0000000000000000000000000fafaaaaafafaaaaa0000000000000000
  | 43 => 0xfcf0fcf0fcf0fcf00000000000000000fcf0fcf0cc00cc000000000000000000fcf0cc00fcf0cc000000000000000000fcccfcccfcccfccc0000000000000000fcccfcccf000f0000000000000000000fcccf000fcccf0000000000000000000fc00fc00fc00fc000000000000000000fafafafafafafafa0000000000000000
  | 44 => 0xfcfcfcfccccccccc0000000000000000fcfcfcfc000000000000000000000000fcfcfc00fcfcfc000000000000000000fcfcf0f0fcfcf0f00000000000000000fcfcf0f0cccc00000000000000000000fcfcccccfcfccccc0000000000000000fcfcccccf0f000000000000000000000fcfc0000fcfc00000000000000000000
  | 45 => 0xff00f000f000f0000000000000000000ff00cc00ff00cc000000000000000000ff000000ff0000000000000000000000feccf000feccf0000000000000000000fcfcfcfcfcfcfcfc0000000000000000fcfcfcfcfcfc00000000000000000000fcfcfcfcfc00fc000000000000000000fcfcfcfcf0f0f0f00000000000000000
  | 46 => 0xff00ff00fc00fc000000000000000000ff00ff00f000f0000000000000000000ff00ff00f00000000000000000000000ff00ff00cc00cc000000000000000000ff00ff00cc0000000000000000000000ff00ff00000000000000000000000000ff00f000ff00f0000000000000000000ff00f000fc00f0000000000000000000
  | 47 => 0xff0fff0fff0fff0f0000000000000000ff0fff0f0f0f0f0f0000000000000000ff0f0f0fff0f0f0f0000000000000000ff0cff0cff0cff0c0000000000000000ff00ffffff00ffff0000000000000000ff00ffff000000000000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff0000000000000000000000
  | 48 => 0xff88ff88ff88ff880000000000000000ff88ff88ff00ff000000000000000000ff88ff88888888880000000000000000ff88ff00ff88ff000000000000000000ff888888ff8888880000000000000000ff33ff33ff33ff330000000000000000ff33ff33333333330000000000000000ff333333ff3333330000000000000000
  | 49 => 0xffc0c0c0ffc0c0c00000000000000000ffaaffa0ffaaffa00000000000000000ffaaff00ffaaff000000000000000000ffaaff00aaaa00000000000000000000ffaaaaaaff0000000000000000000000ffa0ffa0ffa0ffa00000000000000000ffa0ffa0a0a0a0a00000000000000000ffa0a0a0ffa0a0a00000000000000000
  | 50 => 0xffcc0000ffcc00000000000000000000ffcc0000fccc00000000000000000000ffcc0000cccc00000000000000000000ffc0ffc0ffc0ffc00000000000000000ffc0ffc0ff00ff000000000000000000ffc0ffc0c0c0c0c00000000000000000ffc0ffc0000000000000000000000000ffc0ff00ffc0ff000000000000000000
  | 51 => 0xffccf0c0ffccf0c00000000000000000ffccf0c0ffcc00000000000000000000ffccf0c0ff00f0000000000000000000ffccf000ffccf0000000000000000000ffccf000fcccf0000000000000000000ffccccccffcccccc0000000000000000ffccccccff0000000000000000000000ffcccccc000000000000000000000000
  | 52 => 0xffccffc0000000000000000000000000ffccff00ffccff000000000000000000ffccff00fcccf0000000000000000000ffccff00f0c0f0000000000000000000ffccff00cccc00000000000000000000ffccfcccffccfccc0000000000000000ffccfcccff00f0000000000000000000ffccfccc000000000000000000000000
  | 53 => 0xffccffccf0c0f0c00000000000000000ffccffccf0c000000000000000000000ffccffccf000f0000000000000000000ffccffcccccccccc0000000000000000ffccffcccccc00000000000000000000ffccffcc000000000000000000000000ffccffc0ffccffc00000000000000000ffccffc0ff00ff000000000000000000
  | 54 => 0xfff00000fff000000000000000000000ffccffccffccffcc0000000000000000ffccffccffccff000000000000000000ffccffccffcc00000000000000000000ffccffccffc0ff000000000000000000ffccffccff00ff000000000000000000ffccffccfcccfccc0000000000000000ffccffccfcccf0000000000000000000
  | 55 => 0xfff0fff0ccc000000000000000000000fff0fff0000000000000000000000000fff0ff00fff0ff000000000000000000fff0ff00f0f000000000000000000000fff0f0f0fff0f0f00000000000000000fff0f0f0ff0000000000000000000000fff0f0f0000000000000000000000000fff0ccc0fff0ccc00000000000000000
  | 56 => 0xfffcf0f0ffcc00000000000000000000fffcf0f0000000000000000000000000fff0fff0fff0fff00000000000000000fff0fff0fff000000000000000000000fff0fff0f0f0f0f00000000000000000fff0fff0f0f000000000000000000000fff0fff0f000f0000000000000000000fff0fff0ccc0ccc00000000000000000
  | 57 => 0xffff0000f0f000000000000000000000ffff0000f00000000000000000000000ffff0000cccc00000000000000000000ffff0000cc0000000000000000000000ffff0000000000000000000000000000fffcfff0cccc00000000000000000000fffcffccf0f000000000000000000000fffcf0f0fffcf0f00000000000000000
  | 58 => 0xffff3030ffff30300000000000000000ffff0f0fffff0f0f0000000000000000ffff0f0f0f0f0f0f0000000000000000ffff00ffffff00ff0000000000000000ffff00ff000000000000000000000000ffff0000ffff00000000000000000000ffff0000ff0000000000000000000000ffff0000fcfc00000000000000000000
  | 59 => 0xffffa0a0ffffa0a00000000000000000ffffa0a0ffff00000000000000000000ffffa0a0a0a0a0a00000000000000000ffffa000ffffa0000000000000000000ffff8888ffff88880000000000000000ffff8888888888880000000000000000ffff3333ffff33330000000000000000ffff3333333333330000000000000000
  | 60 => 0xffffc0c0ffffc0c00000000000000000ffffc0c0ffff00000000000000000000ffffc0c0c0c0c0c00000000000000000ffffc0c0000000000000000000000000ffffc000ffffc0000000000000000000ffffaa88ffffaa880000000000000000ffffaa00ffffaa000000000000000000ffffaa00aa00aa000000000000000000
  | 61 => 0xffffccccf0f0c0c00000000000000000ffffccccf000c0000000000000000000ffffcccccccccccc0000000000000000ffffcccccccc00000000000000000000ffffcccccc00cc000000000000000000ffffcccc000000000000000000000000ffffcc00ffffcc000000000000000000ffffcc00cc00cc000000000000000000
  | 62 => 0xfffff0c0ffff00000000000000000000fffff0c0000000000000000000000000fffff000fffff0000000000000000000fffff000fcccf0000000000000000000fffff000f000f0000000000000000000fffff000ccccc0000000000000000000ffffccccffffcccc0000000000000000ffffccccff00cc000000000000000000
  | 63 => 0xfffff0f0fcccf0000000000000000000fffff0f0f0f0f0f00000000000000000fffff0f0f000f0000000000000000000fffff0f0ccccc0c00000000000000000fffff0f0cccc00000000000000000000fffff0f0cc00c0000000000000000000fffff0f0000000000000000000000000fffff0c0fffff0c00000000000000000
  | 64 => 0xfffffcf0cc00cc000000000000000000fffffcccf000f0000000000000000000fffff0f0fffff0f00000000000000000fffff0f0fffff0000000000000000000fffff0f0ffffc0000000000000000000fffff0f0ffff00000000000000000000fffff0f0ff00f0000000000000000000fffff0f0fcfcf0f00000000000000000
  | 65 => 0xffffffff00ff00ff0000000000000000ffffffff0000ffff0000000000000000ffffffff000000000000000000000000ffffff00ffffff000000000000000000ffffff00fffff0000000000000000000ffffff00ffccff000000000000000000ffffff00f0f0f0000000000000000000ffffff00cccccc000000000000000000
  | 66 => 0xffffffff888888880000000000000000ffffffff888888000000000000000000ffffffff888800000000000000000000ffffffff880088000000000000000000ffffffff333333330000000000000000ffffffff303030300000000000000000ffffffff0f0f0f0f0000000000000000ffffffff0c0c0c0c0000000000000000
  | 67 => 0xffffffffaaaaa0a00000000000000000ffffffffaaaa00000000000000000000ffffffffaa88aa880000000000000000ffffffffaa00aa000000000000000000ffffffffa0a0a0a00000000000000000ffffffffa0a0a0000000000000000000ffffffffa0a000000000000000000000ffffffffa000a0000000000000000000
  | 68 => 0xffffffffcccc00000000000000000000ffffffffcc00cc000000000000000000ffffffffcc00c0000000000000000000ffffffffcc0000000000000000000000ffffffffc0c0c0c00000000000000000ffffffffc0c000000000000000000000ffffffffc000c0000000000000000000ffffffffaaaaaa000000000000000000
  | 69 => 0xfffffffff0f000000000000000000000fffffffff0c0f0c00000000000000000fffffffff0c000000000000000000000fffffffff000f0000000000000000000fffffffff00000000000000000000000ffffffffcccccccc0000000000000000ffffffffcccccc000000000000000000ffffffffccccc0c00000000000000000
  | 70 => 0xffffffffff00ff000000000000000000ffffffffff00f0000000000000000000ffffffffff0000000000000000000000fffffffffcfcfcfc0000000000000000fffffffffcfc00000000000000000000fffffffffc00fc000000000000000000fffffffff0f0f0f00000000000000000fffffffff0f0f0000000000000000000
  | 71 => 0xffffffffffff00000000000000000000ffffffffffcc00000000000000000000
  | _ => 0
def dictA : Nat → Nat
  | 0 => 0x8000bb25fffff00000067e710280007efffffff0000001ffcfff800067fffffff0000001f1ffff800066e3fffff0000001f1cf01
  | 1 => 0x44da000000000001818efd000032b60000000000007c4de38000bf3ffffff00000067ff1ff8000bbfffffff00000067e7fff
  | 2 => 0xf9fc000000000007fe3ffe0000e5fa000000000007f1bffd0000e1e0000000000007f03f000000991c0000000000060e30fe
  | 3 => 0x8000fffffffff0000007ffffff0000ff1c000000000007fff0fe0000feda000000000007ffcefd0000fe00000000000007ffc000
  | 4 => 0x95a12b60000006337b00c4de38dff1bfffffff073fff80e7fff80ffbbfffffff000fffe7e7fff80ff01fffffff000fff8003fff
  | 5 => 0x8f0f7efffffff07f01f9ffcfff8f0f1e1ffffff07f01f80fc0ff0c8c191c00000070c1c00e30fe026304da0000000c3838018efd
  | 6 => 0x91102221fffff08306007041008fff1ffffffff07ffff80fffff0ff01fe00000007ffe000fff008f7f1efffffff07f3ff80fcfff
  | 7 => 0x226344c20000030c3839818e01095a32b60000006337b07c4de3015a22b60000000337b0704de3015222a2000000033630704d01
  | 8 => 0x327364e20000038c3e39f18f01307060e0000003803e01f00f00226344da0000030c3839818efd226344da0000030c3839818efd
  | 9 => 0xb37367fffffff38f3e39f1ffffb37366e3fffff38f3e39f1cf01337300000000038f3e38000000330066000000038f0001f1c000
  | 10 => 0xb3ff67e7fffff38ffff9f1ff03b37f66fffffff38f3ff9f1cfffb373ffe7fffff38f3e3fffff03b3737efffffff38f3e39ffcfff
  | 11 => 0x3f007e00000003ff0001ffc0003c7c78fc000003f03fc1fe0ffebf7f7ee7fffff3ff3ff9ffcf03b3ff67fffffff38ffff9f1ffff
  | 12 => 0x91a32360000006307b07c41e3095a32b60000006337b07c4de3091832240000006307807c4102bf7f7efffffff3ff3ff9ffcfff
  | 13 => 0x4c8c991c00000c70c1c60e30fe4c8c991c00000c70c1c60e30fe4c8c990400000c70c1c60e3002095a32a60000006337b07c4d03
  | 14 => 0x5d8cbb0400000cf3c1c67e70025d00ba0000000cf300067e400050f0a1e000000c80fe06703f005090a12000000c80c606703100
  | 15 => 0xdd9cbf3ffffffcf3c7c67ff1ffdd9cbbfffffffcf3c7c67e7fffdd9cbb25fffffcf3c7c67e71025d9c000000000cf3c7c0000000
  | 16 => 0x5d63bada00000cf3383e7e4efdddffbbe7fffffcf3fffe7e7f03dd9fbb3ffffffcf3c7fe7e71ffdd9cffe7fffffcf3c7c7ffff03
  | 17 => 0x6eefddc600000f7cf9ff8fbe03df9fbf3ffffffcffc7fe7ff1ffdf9fbf27fffffcffc7fe7ff103ddffbbfffffffcf3fffe7e7fff
  | 18 => 0x226344ca0000030c3839818e1d2223445a0000030c08398182fd226344da0000030c3839818efdffffffe7ffffffffffffffff03
  | 19 => 0xf6a5cdffffffff9cc84f83bffff6a5cd49ffffff9cc84f83b21c4c8c991c00000c70c1c60e30fe448c891c00000c10c1c60230fe
  | 20 => 0xf6afcd5fffffff9cc9ff83b2fff6a5ff6dffffff9cc84ffff31ef6a5efebffffff9cc84ff3ff1df6a5df5fffffff9cc84f8ff2ff
  | 21 => 0xf7a7cf4bffffff9fc87f83f21df6ffcdffffffff9cffff83bffff6bdcd6dffffff9ccfcf83b31ef6f7cdebffffff9cfe7f83bf1d
  | 22 => 0xf7f7efebffffff9ffe7ff3ff1df7b5ef69ffffff9fce4ff3f31cffafdf5fffffffffc9ff8ff2ffffaddf4dffffffffc9cf8ff21e
  | 23 => 0x100000000000000000e0ffffffefffffffffffffffff1fffbdff6dffffffffcfcffff31e4c8c990c00000c70c1c60e301e
  | 24 => 0x100000000000000000e00000000000000000000000000000400090000000003000000ce000400080000000003000000c00
  | 25 => 0x420080000000003030000c00004200100000000030300000e00042000000000000303000000000400080000000003000000c00
  | 26 => 0x94a12960000006331b00c4ce3005a00b60000000037b0000de300420092000000003030000ce100420000000000003030000000
  | 27 => 0x100000000000000000e000000000000000000000000000b37366f3fffff38f3e39f1cfe1015222b2000000033630704de1
  | 28 => 0x8080000000000600180000000080010000000006000000c0000080010100000006000000c00e0080010000000006000000c0000
  | 29 => 0x80810140000006001800c00e2080810000000006001800c000008080000000000600180000000080800100000006001800000e0
  | 30 => 0x420092000000003030000ce1091832340000006307807c41e2090a12160000006301b00c40e3085a10b60000006037b00c0de3
  | 31 => 0x84a00920000006031b0000ce1080810140000006001800c00e2084210920000006030300c0ce1084810940000006031800c0ce2
  | 32 => 0x200000000000000070000000002000000000000000700000084a10960000006031b00c0ce3084a10140000006031b00c00e2
  | 33 => 0x422092000000003030700ce100002000000000000000700000015222a2000000033630704d01005020a0000000003600700d00
  | 34 => 0x5020a0000000003600700d0000422092000000003030700ce1000020100000000000007000e000002000000000000000700000
  | 35 => 0x520092000000003630000ce100520092000000003630000ce100520000000000003630000000005020b0000000003600700de0
  | 36 => 0x85830b40000006037807c0de2085810140000006037800c00e2080830140000006001807c00e2005220b2000000003630700de1
  | 37 => 0x9420092000000633030000ce1091832240000006307807c4102090032000000006300007c4000080830140000006001807c00e2
  | 38 => 0x9080000000000630180000000090032100000006300007c40e0090032000000006300007c4000094232920000006330307c4ce1
  | 39 => 0x9500000000000633600000000090832140000006301807c40e2090810140000006301800c00e2090810140000006301800c00e2
  | 40 => 0x95a00000000006337b0000000095032a00000006336007c4d00095032000000006336007c4000095020a0000000633600700d00
  | 41 => 0x95a32240000006337b07c4102095a22a20000006337b0704d01095a12160000006337b00c40e3095a00b60000006337b0000de3
  | 42 => 0x95a00920000006337b0000ce1095a00000000006337b0000000095a00800000006337b0000c00095a00100000006337b00000e0
  | 43 => 0x95a10960000006337b00c0ce3095a10140000006337b00c00e2095a10000000006337b00c0000095a00000000006337b0000000
  | 44 => 0x95a32b60000006337b07c4de3095a32000000006337b07c4000095a20a00000006337b0700d00095a20000000006337b0700000
  | 45 => 0xdd9cbb35fffffcf3c7c67e71e2bb7b66e3fffff3ef3fb9f1cf01bb7376e3fffff3ef3e39fdcf01b37366e3fffff38f3e39f1cf01
  | 46 => 0xdddebb25fffffcf3f7f67e7102dd9cbb25fffffcf3c7c67e7102dddcbba5fffffcf3f7c67e7d02
  | 47 => 0x0
  | 48 => 0x8c011c00000000c1c00030fe006300da000000003838000efd000000180000000000000000fc00000000000000000000000000
  | 49 => 0x400098000000003000000cfc91102239fffff08306007041fc0c0c181c0000007001c00e00fe0203041a0000000c00380180fd
  | 50 => 0x42009a000000003030000cfd004200180000000030300000fc00400098000000003000000cfc000000180000000000000000fc
  | 51 => 0x200040180000030000018000fc206040c0000003003801800e002000400000000300000180000020004000000003000001800000
  | 52 => 0x220000000000030c0000000000220044000000030c0001818000206040d8000003003801800efc206000180000030038000000fc
  | 53 => 0x226300000000030c3838000000226044c00000030c3801818e00220044180000030c00018180fc220000180000030c00000000fc
  | 54 => 0xa263bb25fffff30c383e7e7102226344c20000030c3839818e012263041a0000030c38380180fd226300da0000030c3838000efd
  | 55 => 0x226300000000030c3838000000226300000000030c3838000000226300800000030c3838000c00226300100000030c38380000e0
  | 56 => 0x226340c00000030c3839800e00226340000000030c3839800000226300180000030c38380000fc226300000000030c3838000000
  | 57 => 0xaf0f5e1ffffff37f01f98fc0ffa2ff45fffffff30cfff981bfff226344da0000030c3839818efd226344000000030c3839818000
  | 58 => 0x330066000000038f0001f1c000b37366e3fffff38f3e39f1cf01af6f5edffffff37f39f98fceffaf6f1e1ffffff37f39f80fc0ff
  | 59 => 0xb37366fbfffff38f3e39f1cffdb37366e3fffff38f3e39f1cf01337300000000038f3e38000000b37366e3fffff38f3e39f1cf01
  | 60 => 0x80010180000006000000c00fc080010180000006000000c00fc000000180000000000000000fcf6a5cd59ffffff9cc84f83b2fc
  | 61 => 0x5220ba000000003630700dfd005020b8000000003600700dfc0808101c0000006001800c00fe080800180000006001800000fc
  | 62 => 0x95a00180000006337b00000fc095032b80000006336007c4dfc0908321c0000006301807c40fe090032180000006300007c40fc
  | 63 => 0x2a0854140000036c01818d80e2226344da0000030c3839818efd286850d40000036039818c0ee2095a32be0000006337b07c4dff
  | 64 => 0x207060e0000003003e01f00f00206060c0000003003801f00e002a6b54de0000036c39b98d8eff2a6b10140000036c39b80c00e2
  | 65 => 0x220064000000030c0001f18000297a72f6000003633fb1fc4fe3297a40c0000003633fb1800e00296072c0000003633801fc4e00
  | 66 => 0x227320a00000030c3e38700d00227300000000030c3e38000000220064000000030c0001f18000225064a00000030c3601f18d00
  | 67 => 0x2b5a44000000036f37b18180002b0044000000036f0001818000227364fa0000030c3e39f18ffd227300000000030c3e38000000
  | 68 => 0x2b6b00000000036f39b80000002b6376da0000036f3839fdcefd2b6332000000036f38387c40002b6300000000036f3838000000
  | 69 => 0x2b7b44da0000036f3fb9818efd2b7376fa0000036f3e39fdcffd2b7300000000036f3e380000002b6b76de0000036f39b9fdceff
  | 70 => 0xc0ff81fffffffc00fffe003fff4080810000000c00c0060030004000800000000c0000060000002b7b76fe0000036f3fb9fdcfff
  | 71 => 0x4080001800000c00c0000000fc4080000000000c00c0000000004000801800000c0000060000fc4000800000000c000006000000
  | 72 => 0x4c00981800000c7000060e00fc4c00001800000c7000000000fc4c00980000000c7000060e00004080811800000c00c0060030fc
  | 73 => 0x4c8c181c00000c70c1c00e00fe4c8c011c00000c70c1c00030fe4c8c000000000c70c1c00000004c80990000000c70c0060e3000
  | 74 => 0x4c8c000000000c70c1c00000004c8c001000000c70c1c00000e04c8c990400000c70c1c60e3002cc8c66e3fffffc70c1c1f1cf01
  | 75 => 0x4c8c001800000c70c1c00000fc4c8c000000000c70c1c00000004c8c000000000c70c1c00000004c8c100000000c70c1c00c0000
  | 76 => 0x4c8c991c00000c70c1c60e30fe4c8c980000000c70c1c60e00004c8c810000000c70c1c60030004c8c800000000c70c1c6000000
  | 77 => 0x5090a12000000c80c606703100cf8f9f1ffffffc7fc1fe0ff0ffccff99fffffffc70fffe0e3fffccff01fffffffc70fff8003fff
  | 78 => 0xdd9cbb25fffffcf3c7c67e71025d9c000000000cf3c7c0000000dd9cbb25fffffcf3c7c67e7102dd9cbb25fffffcf3c7c67e7102
  | 79 => 0x4c8c991c00000c70c1c60e30fe4c42989200000c7030360e0ce140c2819200000c00f036003ce1dd9cbb3dfffffcf3c7c67e71fe
  | 80 => 0x40d0810000000c00f6060030004080a10000000c00c0067030004cce999e00000c70f1f60e3cff4cce009200000c70f1f0000ce1
  | 81 => 0x4c50b8a000000c7036067e0d004080a10000000c00c00670300049da810000000c63f7b60030004980b30000000c63c0067c7000
  | 82 => 0x4c00b80000000c7000067e00004cdcb9bc00000c70f7c67e3dfe4cdc20a000000c70f7c0700d004cdc000000000c70f7c0000000
  | 83 => 0x4d5a980000000c7337b60e00004d00ba0000000c7300067e40004cdeb9be00000c70f7f67e3dff4cde000000000c70f7f0000000
  | 84 => 0x4d8c000000000c73c1c00000004d8c320000000c73c1c07c40004d8c000000000c73c1c00000004d5abab600000c7337b67e4de3
  | 85 => 0x4dde991c00000c73f7f60e30fe4ddcbbbc00000c73f7c67e7dfe4ddc000000000c73f7c00000004d8cbb1c00000c73c1c67e70fe
  | 86 => 0x62e3810000000f0cf83e0030006280c50000000f0cc00781b00060e0c1c000000f00f807803e004ddebbbe00000c73f7f67e7dff
  | 87 => 0x6cecd9dc00000f70f9c78e3efe6cec40c000000f70f9c1800e006c60d8c000000f7038078e0e0062e3c5da00000f0cf83f81befd
  | 88 => 0x6e8c440000000f7cc1c18180006e63dcda00000f7c383f8f8efd6e63980000000f7c383e0e00006e00dc0000000f7c00078f8000
  | 89 => 0x6eef44da00000f7cf9f9818efd6eef000000000f7cf9f80000006ee0ddc000000f7cf8078fbe006e8cdd1c00000f7cc1c78fb0fe
  | 90 => 0x6eefddde00000f7cf9ff8fbeff6eefdc0000000f7cf9ff8f80006eefc1c000000f7cf9ff803e006eef991c00000f7cf9fe0e30fe
  | 91 => 0x7080810000000f80c0060030007060e0c000000f803807f00e007000e00000000f800007f000006280e50000000f0cc007f1b000
  | 92 => 0x70f0400000000f80fe0180000070f0000000000f80fe000000007080e10000000f80c007f030007080c10000000f80c007803000
  | 93 => 0x70f0c1c000000f80fe07803e0070f0810000000f80fe0600300070f0800000000f80fe0600000070f040c000000f80fe01800e00
  | 94 => 0xf0ffe1ffffffff80fffff03fff70ff000000000f80fff800000070f0e1e000000f80fe07f03f0070f0e00000000f80fe07f00000
  | 95 => 0xf3f3e7e3ffffff8ffe3ff1ff01f3f366e3ffffff8ffe39f1cf01f373e6e3ffffff8f3e3ff1cf0172f3e5e200000f8cfe3ff1bf01
  | 96 => 0x7042e09200000f803037f00ce1fdfcfbe5fffffff3ffc7fe7f02fdfcbb25fffffff3ffc67e7102fd9cfb25fffffff3c7c7fe7102
  | 97 => 0x70f2e1f200000f80fe37f03fe170f2e1e000000f80fe37f03f0070f2009200000f80fe30000ce170f0e1e000000f80fe07f03f00
  | 98 => 0x795ae00000000fe337b7f0000078f8f1f400000fe0ff87fc3fe278f8101400000fe0ff800c00e27808f01400000fe00187fc00e2
  | 99 => 0x7000e01800000f800007f000fc79f8f3f400000fe3ff87fc7fe279f0f3e000000fe3fe07fc7f0079f0320000000fe3fe007c4000
  | 100 => 0x70f0e1e000000f80fe07f03f0070f0001800000f80fe000000fc70f0000000000f80fe0000000070f0e1e000000f80fe07f03f00
  | 101 => 0x7200e40000000f8c0007f180007200c40000000f8c00078180007200440000000f8c000181800070f0e1f800000f80fe07f03ffc
  | 102 => 0x7280c50000000f8cc00781b0007263e4da00000f8c383ff18efd7263e00000000f8c383ff000007263000000000f8c3838000000
  | 103 => 0x7280e51800000f8cc007f1b0fc7280e40000000f8cc007f180007280e10000000f8cc007f030007280e50000000f8cc007f1b000
  | 104 => 0x72f0440000000f8cfe0181800072e3e5da00000f8cf83ff1befd72e3e10000000f8cf83ff0300072e3000000000f8cf838000000
  | 105 => 0x72f0000000000f8cfe0000000072f0e5e000000f8cfe07f1bf0072f0c50000000f8cfe0781b00072f0810000000f8cfe06003000
  | 106 => 0x72f3440000000f8cfe3981800072f3000000000f8cfe3800000072f0e5f800000f8cfe07f1bffc72f0e1e000000f8cfe07f03f00
  | 107 => 0x72f3811800000f8cfe3e0030fc72f3800000000f8cfe3e00000072f3810000000f8cfe3e00300072f344da00000f8cfe39818efd
  | 108 => 0x72f3e1e000000f8cfe3ff03f0072f3e1e000000f8cfe3ff03f0072f3c5da00000f8cfe3f81befd72f3c50000000f8cfe3f81b000
  | 109 => 0x7c00f80000000ff00007fe000072f3e5fa00000f8cfe3ff1bffd72f3e5e000000f8cfe3ff1bf0072f3e40000000f8cfe3ff18000
  | 110 => 0x7c8cf91c00000ff0c1c7fe30fe7c8ce00000000ff0c1c7f000007c8c000000000ff0c1c00000007c60f8d800000ff03807fe0efc
  | 111 => 0x7cfc400000000ff0ffc18000007cfc000000000ff0ffc00000007cf0f9e000000ff0fe07fe3f007cf0980000000ff0fe060e0000
  | 112 => 0x7cfc991c00000ff0ffc60e30fe7cfc980000000ff0ffc60e00007cfc810000000ff0ffc60030007cfc40d800000ff0ffc1800efc
  | 113 => 0x7e8ce40000000ffcc1c7f180007e8c000000000ffcc1c00000007cfcf9fc00000ff0ffc7fe3ffe7cfcf80000000ff0ffc7fe0000
  | 114 => 0x7f00000000000fff00000000007efc440000000ffcffc18180007ef3980000000ffcfe3e0e00007e8cfd1c00000ffcc1c7ffb0fe
  | 115 => 0x7f00980000000fff00060e00007f00800000000fff00060000007f00440000000fff00018180007f00400000000fff0001800000
  | 116 => 0x7f0f000000000fff01f80000007f00fe0000000fff0007ffc0007f00e00000000fff0007f000007f00dc0000000fff00078f8000
  | 117 => 0x7f8cff0400000fffc1c7fff002ff73fee3ffffffff3e3fffcf01ff7366e3ffffffff3e39f1cf01ff0ffe1fffffffff01ffffc0ff
  | 118 => 0x7f42fe9200000fff3037ffcce17f42009200000fff3030000ce1ff9cff25ffffffffc7c7fff102ff9cbb25ffffffffc7c67e7102
  | 119 => 0x7f08fe1400000fff0187ffc0e27f08fe0000000fff0187ffc0007f08101400000fff01800c00e27f00fe0000000fff0007ffc000
  | 120 => 0x7f00fe0000000fff0007ffc0007f52feb200000fff3637ffcde17f50fea000000fff3607ffcd007f5020a000000fff3600700d00
  | 121 => 0x7f00fe1800000fff0007ffc0fc7f00fe0000000fff0007ffc0007f00001800000fff00000000fc7f00000000000fff0000000000
  | 122 => 0x7f6340c000000fff3839800e007f63000000000fff38380000007f60fec000000fff3807ffce007f6040c000000fff3801800e00
  | 123 => 0x7f63981800000fff383e0e00fc7f63800000000fff383e0000007f6344da00000fff3839818efd7f63440000000fff3839818000
  | 124 => 0x7f80810000000fffc0060030007f80440000000fffc0018180007f63feda00000fff383fffcefd7f63e0c000000fff383ff00e00
  | 125 => 0x7f80fe0000000fffc007ffc0007f80000000000fffc0000000007f80ff0000000fffc007fff0007f80c50000000fffc00781b000
  | 126 => 0x7f8c440000000fffc1c18180007f8c400000000fffc1c18000007f8c000000000fffc1c00000007f80ff1800000fffc007fff0fc
  | 127 => 0x7f8cc50000000fffc1c781b0007f8c991c00000fffc1c60e30fe7f8c810000000fffc1c60030007f8c441800000fffc1c18180fc
  | 128 => 0x7f8cfe0000000fffc1c7ffc0007f8cfe0000000fffc1c7ffc0007f8ce10000000fffc1c7f030007f8cdd1c00000fffc1c78fb0fe
  | 129 => 0x7fec40c000000ffff9c1800e007fe3810000000ffff83e0030007f8cff1c00000fffc1c7fff0fe7f8cff0000000fffc1c7fff000
  | 130 => 0x7ff0ff0000000ffffe07fff0007ff0e5e000000ffffe07f1bf007ff0990000000ffffe060e30007ff044c000000ffffe01818e00
  | 131 => 0xffff1e1ffffffffffff80fc0ffffff01fffffffffffff8003fff7fff000000000ffffff80000007ff0ffe000000ffffe07ffff00
  | 132 => 0xffffbb25fffffffffffe7e71027fff990400000ffffffe0e3002ffff66e3fffffffffff9f1cf017fff44c200000ffffff9818e01
  | 133 => 0x7fff009200000ffffff8000ce17fff008000000ffffff8000c007fff000000000ffffff80000007fff008000000ffffff8000c00
  | 134 => 0x7fff101400000ffffff80c00e27fff100000000ffffff80c00007fff100000000ffffff80c00007fff000000000ffffff8000000
  | 135 => 0x7fff321400000ffffff87c40e27fff320000000ffffff87c40007fff20b200000ffffff8700de17fff20a000000ffffff8700d00
  | 136 => 0x7fff001800000ffffff80000fc7fff000000000ffffff80000007fff000000000ffffff80000007fff32a000000ffffff87c4d00
  | 137 => 0x7fff440000000ffffff98180007fff40c000000ffffff9800e007fff400000000ffffff98000007fff400000000ffffff9800000
  | 138 => 0x7fff800000000ffffffe0000007fff44da00000ffffff9818efd7fff44c000000ffffff9818e007fff441800000ffffff98180fc
  | 139 => 0x7fff980000000ffffffe0e00007fff811800000ffffffe0030fc7fff800000000ffffffe0000007fff810000000ffffffe003000
  | 140 => 0x7fffdc0000000fffffff8f80007fffc1c000000fffffff803e007fff991c00000ffffffe0e30fe7fff990000000ffffffe0e3000
  | 141 => 0x7fffe1e000000ffffffff03f007fffe10000000ffffffff030007fffe00000000ffffffff000007fffddde00000fffffff8fbeff
  | 142 => 0x7ffffe0000000fffffffffc0007fffe40000000ffffffff18000
  | _ => 0
def dictB : Nat → Nat
  | 0 => 0x8100000022811020000000000078000000097c849000000000004f000000090ff270000000000048000000090c801
  | 1 => 0x17e000000597ee6d00000000000ed0000002bcdd6300000000000b900000022fd14b00000000000870000002283726
  | 2 => 0x1f70000007bf3f6e00000000001ff0000007bfff6f00000000001c70000007b83f2600000000001b700000072f376e
  | 3 => 0x1ff0000007bfff6f00000000001ff0000007bfff6f00000000001fe0000007bfee6d00000000001f80000007bfc849
  | 4 => 0x16c2d02553b004d5e30000000003e07000dbd80037b60000000003e87000dbda2837b60000000003e07000dbd80037b6
  | 5 => 0x1c67803d00f897c8d9000000001c63803d00f807c0d9000000001be37038dbd80737fe000000001f63e03d98f807e6fd
  | 6 => 0x200000820400400000000000001fe3f03ddbf807f7ff000000001f83f03ddb2007f76f000000001c63803d00f807c0d9
  | 7 => 0x44048105202090c80100000000744681a724b0d4c8c10000000066c4d18777b0d0dda300000000640481872420d0c801
  | 8 => 0x640481872420d0c80100000000600401822400d00800000000005c67813d20f897c8d9000000004764e105b8f890eeb5
  | 9 => 0x6404f1872420d0ff2700000000640481872420d0c8010000000064000187242040000000000000640481872420d0c801
  | 10 => 0x648491876720d0d903000000006464818724f8d0c89100000000640c91872422f8d90300000000640781872420d7c849
  | 11 => 0x7c0781bf2420d7c84900000000786701ba24d8d708d800000000640481872420d0c8010000000067e4f187fff8d0ffb7
  | 12 => 0xb4ca94e747b26cd1c300000000a2c854c257926815a200000000a08814c24702681102000000007c6781bf24f8d7c8d9
  | 13 => 0x98eb147843da2f11da0000000083e87440dbda2837b60000000080881440430228110200000000e48c95c76722f8d903
  | 14 => 0xa08814c2470268110200000000a00804c2040268000000000000a38874c2df0268372600000000a08814c24702681102
  | 15 => 0xa08b94c247026fd14b00000000a08874c2470268372600000000a08814c2470268110200000000a08004c24700400000
  | 16 => 0xa36864c29cda6826b400000000a08814c2470268110200000000a0e814c247da68119200000000a08c94c24702f8d903
  | 17 => 0xc48c95456322b8d90300000000bceb94ff47fa6fd1db00000000a48894c7472268d10300000000a3e874c2dfda6837b6
  | 18 => 0x14d35ab1da86d93ea1d000000011d73aa3d88fd07e2dd000000010b716a1898dd0326bc00000000e48c95c76722f8d903
  | 19 => 0x109317a18884d03373e0000000109312a18884d03221c0000000119732a3888dd0722dc000000010bf17a18dbdd0337be
  | 20 => 0x109712a1888dd03229c0000000109393a18884f2b331e000000010935aa18884d93ea1d000000010933aa18884d07e25d
  | 21 => 0x10d31aa1d886d03e21d000000010bf17a18dbdd0337be0000000109b13a18cb4d03331e0000000109312a18884d03221c
  | 22 => 0x16d35ab9fac6dd3ea1d0000000129312a9a8c4d43221c000000011d73aa3d88fd07e2dd0000000109312a18884d03221c
  | 23 => 0xfffffffe1242402010900404e000000001edbdbfdfef6ffbfb1f00000001a9b93edacf4f6b331e0000000189b93e58cb4f2b331e
  | 24 => 0xfffffffe5646c12530b094cce1fffffffe54068125202094c841fffffffe524641203090940ce0fffffffe420441003000900c20
  | 25 => 0xfffffffe5644412530b0900ca0fffffffe5642412530b00404e0fffffffe5640012530b0000080fffffffe5606c125302094cc61
  | 26 => 0xfffffffe5646c12530b094cce1fffffffe56c6d12573b094dde3fffffffe5646c12530b094cce1fffffffe5646812530b094c8c1
  | 27 => 0xfffffffe92ca546053922c15e2fffffffe828854405302281522fffffffe7646c1a734b0d4cce1fffffffe7646c1a734b0d4cce1
  | 28 => 0xfffffffe92c004605390000080fffffffe928a546053022c1562fffffffe924a446010922c04e0fffffffe900a046000022c0040
  | 29 => 0xfffffffe92ca546053922c15e2fffffffe92ca046053922c00c0fffffffe92c8546053922815a2fffffffe92c2446053900404e0
  | 30 => 0xfffffffed6ced56573b2bcdde3fffffffeb2ca54e257926c15e2fffffffe96cad46553b22cd5e3fffffffe92ca546053922c15e2
  | 31 => 0xfffffffed6c6c56573b094cce1fffffffed6ced56573b2bcdde3fffffffed64ec56530b2bccce1fffffffed2ce55607392bc1de2
  | 32 => 0xfffffffee28c55c27702f81d22fffffffee00c05c22402f80800fffffffed6ced56573b2bcdde3fffffffed6ca556573b22c15e2
  | 33 => 0xfffffffef64ec5e734b2fccce1fffffffef40e85e72422fcc841fffffffee68cd5c77722f8dd23fffffffee28c55c27702f81d22
  | 34 => 0xfffffffef68ed5e77722fcdd63fffffffef6ced5e777b2fcdde3fffffffef6ced5e777b2fcdde3fffffffef68ed5e77722fcdd63
  | 35 => 0xfffffffef6ced5e777b2fcdde3fffffffef6c6c5e777b0d4cce1fffffffef6c005e777b0400080fffffffef6ced5e777b2fcdde3
  | 36 => 0xfffffffef2ce55e27792fc1de2fffffffef2ca55e277926c15e2fffffffef2ce55e27792fc1de2fffffffef6ced5e777b2fcdde3
  | 37 => 0xfffffffef646c5e734b0d4cce1fffffffef48e95e76722fcd943fffffffef40e85e72422fcc841fffffffef6ced5e777b2fcdde3
  | 38 => 0xfffffffef6c005e777b0400080fffffffef6ced5e777b2fcdde3fffffffef68ed5e77722fcdd63fffffffef64ec5e734b2fccce1
  | 39 => 0xfffffffef68005e77720400000fffffffef6ced5e777b2fcdde3fffffffef6ced5e777b2fcdde3fffffffef6ca55e777b26c15e2
  | 40 => 0xfffffffef6c005e777b0400080fffffffef68ed5e77722fcdd63fffffffef68ed5e77722fcdd63fffffffef68ed5e77722fcdd63
  | 41 => 0xfffffffef6c815e777b2681182fffffffef6c485e777b0d0c881fffffffef6c285e777b044c0c1fffffffef6c055e777b04015a2
  | 42 => 0xfffffffef6c6c5e777b0d4cce1fffffffef6c685e777b0d4c8c1fffffffef6c445e777b0d00ca0fffffffef6c245e777b04404e0
  | 43 => 0xfffffffef6ced5e777b2fcdde3fffffffef6ca55e777b26c15e2fffffffef6ca05e777b26c00c0fffffffef6c855e777b26815a2
  | 44 => 0xfffffffef6ced5e777b2fcdde3fffffffef6ce85e777b2fcc8c1fffffffef6cc55e777b2f81da2fffffffef6cc05e777b2f80880
  | 45 => 0xfffffffeb2ca54e257926c15e2fffffffef6c485e777b0d0c881fffffffef40e85e72422fcc841fffffffee68cd5c77722f8dd23
  | 46 => 0xffffffff03106a009805002624fffffffef6c815e777b2681182fffffffef48e95e76722fcd943fffffffee28c55c27702f81d22
  | 47 => 0xffffffff1b706a3898dd0026b4ffffffff1b600a3898d8000090ffffffff1b136a38980507266cffffffff18130a380005070048
  | 48 => 0xffffffff1bf37a38dbdd0737feffffffff1b736a3898dd0726fcffffffff1b736a3898dd0726fcffffffff1b730a3898dd0700d8
  | 49 => 0xffffffff5b776b38b8dd972efcffffffff3b736aba9cdd4726fcffffffff1b736a3898dd0726fcffffffff1f73ea3d98fd07e6fd
  | 50 => 0xffffffff5f77eb3db8fd97eefdffffffff5f736b3db8fd0726fcffffffff5f77eb3db8fd97eefdffffffff5f77eb3db8fd97eefd
  | 51 => 0xffffffff5b776b38b8dd972efcffffffff43146b00b805902e24ffffffff43146b00b805902e24ffffffff40140b002005900800
  | 52 => 0xffffffff5f600b3db8f8000090ffffffff5c178b3d202597c849ffffffff5b776b38b8dd972efcffffffff5b736b38b8dd0726fc
  | 53 => 0xffffffff5f600b3db8f8000090ffffffff5f17eb3db82597ee6dffffffff5f77eb3db8fd97eefdffffffff5f736b3db8fd0726fc
  | 54 => 0xffffffff5f681b3db8fa281192ffffffff5f648b3db8f890c891ffffffff5f638b3db8f807c0d9ffffffff5f606b3db8f80026b4
  | 55 => 0xffffffff5f706b3db8fd0026b4ffffffff5f668b3db8f894c8d1ffffffff5f644b3db8f8900cb0ffffffff5f624b3db8f80404f0
  | 56 => 0xffffffff5f746b3db8fd902eb4ffffffff5f740b3db8fd900890ffffffff5f736b3db8fd0726fcffffffff5f730b3db8fd0700d8
  | 57 => 0xffffffff5c778b3d20fd97c8d9ffffffff5ff7fb3dfbfd97ffffffffffff5f77eb3db8fd97eefdffffffff5f778b3db8fd97c8d9
  | 58 => 0xffffffff7c178bbf2425d7c849ffffffff6714eb87bc25d0ee25ffffffff5f77eb3db8fd97eefdffffffff5f638b3db8f807c0d9
  | 59 => 0xffffffff7f77ebbfbcfdd7eefdffffffff7f648bbfbcf8d0c891ffffffff7f600bbfbcf8400090ffffffff7c178bbf2425d7c849
  | 60 => 0xffffffff9bfb7e78dbdf2f37feffffffff9b7b6e7898df2f26fcffffffff9bfb7e78dbdf2f37feffffffff1b736a3898dd0726fc
  | 61 => 0xfffffffffffffffffffffffffffffffffffbff7ffaffdfff3ffeffffffff9bfb7e78dbdf2f37feffffffff9bf36e78dbdd0726fc
  | 62 => 0xfffffffffff36ffffffd4726fcffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fefffbcffffeefd
  | 63 => 0xffffffffdedfdf7d73b7bfddebffffffffdfffff7dfbffbfffffffffffffd3de7f60fb97bc3fe6ffffffffffffffffffffffffff
  | 64 => 0xffffffffe39c7fc2ff07f83f26ffffffffe39c7fc2ff07f83f26ffffffffdfffff7dfbffbfffffffffffffdfea5f7dfbfa2c15f2
  | 65 => 0xfffffffffc1f8fff2427ffc849fffffffff7deffe7ffb7fcffe7fffffffff7d46fe7ffb5d02ea4fffffffff71eefe7bc27fcee65
  | 66 => 0xffffffffffec5ffffffaf81db2ffffffffffe00ffffff8400090ffffffffff9fffffff27ffff6ffffffffffe9fdfff7727ffdd6b
  | 67 => 0xfffffffffed78fff77b5d7c8c9fffffffffc178fff2425d7c849fffffffffffffffffffffffffffffffffffff87fffffff6837b6
  | 68 => 0xffffffffffe00ffffff8400090ffffffffff7fefffbcffffeefdffffffffff6e8fffbcfafcc8d1ffffffffff600fffbcf8400090
  | 69 => 0xfffffffffff7effffffdd7eefdffffffffffffffffffffffffffffffffffffe00ffffff8400090ffffffffffffffffffffffffff
  | 70 => 0xffffffff83f87e40dbdf2837b6ffffffff83987e40db07283726ffffffff80180e400007280000ffffffffffffffffffffffffff
  | 71 => 0xffffffff9bf36e78dbdd0726fcffffffff9be00e78dbd8000090ffffffff9b7b6e7898df2f26fcffffffff981b0e7800072f0048
  | 72 => 0xffffffff9b7b6e7898df2f26fcffffffff9b736e7898dd0726fcffffffff981b0e7800072f0048ffffffff9bfb7e78dbdf2f37fe
  | 73 => 0xffffffff9be30e78dbd80700d8ffffffff9be07e78dbd80037b6ffffffff9be00e78dbd8000090ffffffff9b9b7e78db072f376e
  | 74 => 0xffffffff9be85e78dbda2815b2ffffffff9be24e78dbd80404f0ffffffff9be81e78dbda281192ffffffff9be48e78dbd890c891
  | 75 => 0xffffffff9bf36e78dbdd0726fcffffffff9bf30e78dbdd0700d8ffffffff9bf06e78dbdd0026b4ffffffff9bea0e78dbda2c00d0
  | 76 => 0xffffffff9bfb7e78dbdf2f37feffffffff9bfb0e78dbdf2f00d8ffffffff9bf87e78dbdf2837b6ffffffff9bf80e78dbdf280090
  | 77 => 0xffffffffa3987ec2df07683726ffffffff9ffbfe7ddbff2ff7ffffffffff9bfb7e78dbdf2f37feffffffff9be07e78dbd80037b6
  | 78 => 0xffffffffbbe81efadfda681192ffffffffbbe00efadfd8400090ffffffffb89b1efa47076f114affffffffa3987ec2df07683726
  | 79 => 0xffffffffdfffff7dfbffbfffffffffffffde5fcf7d30b7bfcce9ffffffffd7deff65fbb7bcffe7ffffffffbbfb7efadfdf6f37fe
  | 80 => 0xffffffffe3987fc2ff07683726ffffffffe39c7fc2ff07f83f26ffffffffdfffff7dfbffbfffffffffffffdfe6cf7dfbf894ccf1
  | 81 => 0xfffffffffa9f5ffa7707ff1d6affffffffff9fffffff27ffff6ffffffffff7d87fe7ffb76837a6fffffffff79effe7ff27fcff67
  | 82 => 0xfffffffffc1f8fff2427ffc849fffffffffbff7ffaffdfff3ffefffffffffbec5ffaffdaf81db2fffffffffbe00ffaffd8400090
  | 83 => 0xfffffffffedb0fff77b76f00c8fffffffffc1f8fff2427ffc849ffffffffffffffffffffffffffffffffffffe00ffffff8400090
  | 84 => 0xfffffffffff78ffffffdd7c8d9ffffffffffee8ffffffafcc8d1ffffffffffe00ffffff8400090fffffffffedfdfff77b7ffddeb
  | 85 => 0xfffffffffffb7fffffff6f37feffffffffffffffffffffffffffffffffffffe00ffffff8400090ffffffffffffffffffffffffff
  | 86 => 0xffffffffdff87f7dfbff2837b6ffffffffdf9fff7dfb27bfff6fffffffffc39c7f40fb07b83f26ffffffffffffffffffffffffff
  | 87 => 0xffffffffdbff7f78fbdfbf3ffeffffffffdbf46f78fbdd902eb4ffffffffdb1f6f78b807bf2e6cffffffffdfffff7dfbffbfffff
  | 88 => 0xffffffffdff78f7dfbfd97c8d9ffffffffdf7fef7db8ffbfeefdffffffffdf7b0f7db8ff2f00d8ffffffffdc1f8f7d2027bfc849
  | 89 => 0xffffffffdff7ef7dfbfd97eefdffffffffdfe00f7dfbf8000090ffffffffdf9fff7dfb27bfff6fffffffffdfffff7dfbffbfffff
  | 90 => 0xffffffffdfffff7dfbffbfffffffffffffdfff8f7dfbffbfc8d9ffffffffdffc7f7dfbffb83fb6ffffffffdffb7f7dfbff2f37fe
  | 91 => 0xffffffffe3987fc2ff07683726ffffffffe31c6fc2bc07f82e24ffffffffe01c0fc22407f80800ffffffffff9fffffff27ffff6f
  | 92 => 0xffffffffe3940fc2ff05d00800ffffffffe3800fc2ff00400000ffffffffe39c7fc2ff07f83f26ffffffffe39c7fc2ff07f83f26
  | 93 => 0xffffffffe39c7fc2ff07f83f26ffffffffe3987fc2ff07683726ffffffffe3980fc2ff07680000ffffffffe3946fc2ff05d02e24
  | 94 => 0xffffffffe3fc7fc2ffdff83fb6ffffffffe3e00fc2ffd8400090ffffffffe39c7fc2ff07f83f26ffffffffe39c0fc2ff07f80800
  | 95 => 0xffffffffe79cffc7ff27f8ff27ffffffffe7848fc7ff20d0c801ffffffffe41c8fc72427f8c801ffffffffe79cffc7ff27f8ff27
  | 96 => 0xfffffffff65ecfe734b7fccce1ffffffffe39c7fc2ff07f83f26ffffffffe3881fc2ff02681102ffffffffe09c1fc26707f81902
  | 97 => 0xfffffffff7deffe7ffb7fcffe7fffffffff7dc7fe7ffb7f83fa6fffffffff7c6cfe7ffb0d4cce1fffffffff79effe7ff27fcff67
  | 98 => 0xfffffffff6dc0fe777b7f80880fffffffff3de7fe2ff97fc3fe6fffffffff3ca5fe2ff926c15e2fffffffff2de5fe27797fc1de2
  | 99 => 0xfffffffffb7f6ffabcdfff2efcfffffffff7deffe7ffb7fcffe7fffffffff79effe7ff27fcff67fffffffff78e8fe7ff22fcc841
  | 100 => 0xfffffffffbfc7ffaffdff83fb6fffffffffbf36ffaffdd4726fcfffffffffbe00ffaffd8400090fffffffffb9f7ffaff07ff3f6e
  | 101 => 0xfffffffffc1f8fff2427ffc849fffffffffc1f8fff2427ffc849fffffffffc178fff2425d7c849fffffffffbff7ffaffdfff3ffe
  | 102 => 0xffffffffff9fffffff27ffff6fffffffffff7fefffbcffffeefdffffffffff7c0fffbcfff80890ffffffffff600fffbcf8400090
  | 103 => 0xffffffffffffffffffffffffffffffffffffff8fffffffffc8d9fffffffffffc7ffffffff83fb6ffffffffff9fffffff27ffff6f
  | 104 => 0xffffffffff978fffff25d7c849fffffffffffffffffffffffffffffffffffffc7ffffffff83fb6ffffffffffe00ffffff8400090
  | 105 => 0xffffffffffe00ffffff8400090ffffffffff9fffffff27ffff6fffffffffff9fffffff27ffff6fffffffffff9b7fffff276f376e
  | 106 => 0xfffffffffff78ffffffdd7c8d9ffffffffffe00ffffff8400090fffffffffffffffffffffffffffffffffffffc7ffffffff83fb6
  | 107 => 0xfffffffffffb7fffffff6f37fefffffffffffb0fffffff6f00d8fffffffffff87fffffff6837b6fffffffffff7effffffdd7eefd
  | 108 => 0xffffffffffff7fffffffff3ffefffffffffffc7ffffffff83fb6ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 109 => 0xfffffffff81f0ffa2407ff0848ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fffffffffc8d9
  | 110 => 0xfffffffffbff7ffaffdfff3ffefffffffffbfc0ffaffdff80890fffffffffbe00ffaffd8400090fffffffffb7f6ffabcdfff2efc
  | 111 => 0xfffffffffbf70ffaffddd708d8fffffffffbe00ffaffd8400090fffffffffb9f7ffaff07ff3f6efffffffffb9b0ffaff076f0048
  | 112 => 0xfffffffffbfb7ffaffdf6f37fefffffffffbfb0ffaffdf6f00d8fffffffffbf87ffaffdf6837b6fffffffffbf76ffaffddd72efc
  | 113 => 0xffffffffffff8fffffffffc8d9ffffffffffe00ffffff8400090fffffffffbff7ffaffdfff3ffefffffffffbff0ffaffdfff08d8
  | 114 => 0xfffffffffc000fff2420400000fffffffffff78ffffffdd7c8d9fffffffffffb0fffffff6f00d8ffffffffffffffffffffffffff
  | 115 => 0xfffffffffc1b0fff24276f0048fffffffffc180fff2427680000fffffffffc178fff2425d7c849fffffffffc140fff2425d00800
  | 116 => 0xfffffffffc600fff24f8400090fffffffffc1f8fff2427ffc849fffffffffc1c0fff2427f80800fffffffffc1f8fff2427ffc849
  | 117 => 0xfffffffffc9f9fff6727ffd94bfffffffffc1f8fff2427ffc849fffffffffc048fff2420d0c801fffffffffc7f8fff24ffffc8d9
  | 118 => 0xfffffffffe5fcfff34b7ffcce9fffffffffe46cfff34b0d4cce1fffffffffc9f9fff6727ffd94bfffffffffc881fff6722681102
  | 119 => 0xfffffffffedfdfff77b7ffddebfffffffffedf8fff77b7ffc8c9fffffffffeca5fff77b26c15e2fffffffffe9fdfff7727ffdd6b
  | 120 => 0xffffffffff1fefffbc27ffee6dfffffffffedfdfff77b7ffddebfffffffffe9fdfff7727ffdd6bfffffffffe8c5fff7722f81d22
  | 121 => 0xffffffffff7fefffbcffffeefdffffffffff7f8fffbcffffc8d9ffffffffff736fffbcfd4726fcffffffffff600fffbcf8400090
  | 122 => 0xffffffffff746fffbcfdd02eb4ffffffffff600fffbcf8400090ffffffffff1fefffbc27ffee6dffffffffff146fffbc25d02e24
  | 123 => 0xffffffffff7b6fffbcff6f26fcffffffffff786fffbcff6826b4ffffffffff77efffbcfdd7eefdffffffffff778fffbcfdd7c8d9
  | 124 => 0xffffffffff987fffff27683726ffffffffff97efffff25d7ee6dffffffffff7fefffbcffffeefdffffffffff7c6fffbcfff82eb4
  | 125 => 0xffffffffffff8fffffffffc8d9ffffffffffe00ffffff8400090ffffffffff9fffffff27ffff6fffffffffff9fffffff27ffff6f
  | 126 => 0xfffffffffff78ffffffdd7c8d9fffffffffff46ffffffdd02eb4ffffffffffe00ffffff8400090ffffffffffffffffffffffffff
  | 127 => 0xfffffffffffffffffffffffffffffffffffffb7fffffff6f37fefffffffffff87fffffff6837b6fffffffffff7effffffdd7eefd
  | 128 => 0xffffffffffffefffffffffeefdffffffffffff8fffffffffc8d9fffffffffffc7ffffffff83fb6ffffffffffffffffffffffffff
  | 129 => 0xfffffffffff46ffffffdd02eb4fffffffffff87fffffff6837b6ffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 130 => 0xffffffffff9fffffff27ffff6fffffffffff9fffffff27ffff6fffffffffff9b7fffff276f376effffffffff97efffff25d7ee6d
  | 131 => 0xffffffffffe38ffffff847c0d9ffffffffffe07ffffff84037b6ffffffffffe00ffffff8400090ffffffffff9fffffff27ffff6f
  | 132 => 0xffffffffffe81ffffffa681192ffffffffffe81ffffffa681192ffffffffffe48ffffff8d0c891ffffffffffe48ffffff8d0c891
  | 133 => 0xffffffffffe6cffffff8d4ccf1ffffffffffe6cffffff8d4ccf1ffffffffffe68ffffff8d4c8d1ffffffffffe44ffffff8d00cb0
  | 134 => 0xffffffffffea5ffffffa6c15f2ffffffffffea5ffffffa6c15f2ffffffffffea0ffffffa6c00d0ffffffffffe85ffffffa6815b2
  | 135 => 0xffffffffffeedffffffafcddf3ffffffffffee8ffffffafcc8d1ffffffffffeedffffffafcddf3ffffffffffec5ffffffaf81db2
  | 136 => 0xfffffffffff36ffffffd4726fcfffffffffff30ffffffd4700d8fffffffffff06ffffffd4026b4ffffffffffeedffffffafcddf3
  | 137 => 0xfffffffffff78ffffffdd7c8d9fffffffffff46ffffffdd02eb4fffffffffff46ffffffdd02eb4fffffffffff40ffffffdd00890
  | 138 => 0xfffffffffff80fffffff680090fffffffffff7effffffdd7eefdfffffffffff7effffffdd7eefdfffffffffff7effffffdd7eefd
  | 139 => 0xfffffffffffb0fffffff6f00d8fffffffffffb7fffffff6f37fefffffffffffb0fffffff6f00d8fffffffffff87fffffff6837b6
  | 140 => 0xffffffffffff8fffffffffc8d9fffffffffffc7ffffffff83fb6fffffffffffb7fffffff6f37fefffffffffffb7fffffff6f37fe
  | 141 => 0xfffffffffffc7ffffffff83fb6fffffffffffc7ffffffff83fb6fffffffffffc0ffffffff80890ffffffffffffffffffffffffff
  | 142 => 0xffffffffffff8fffffffffc8d9ffffffffffff8fffffffffc8d9
  | _ => 0
def packedStates : Nat → Nat → Nat
  | 3, 0 => 0x8bd793e4e548c1543948448bd5440ce54899d24ccf748359b304b34749ac4c4fc4735b24ccfc47f9793f0e44809763f0e548a5334349548994e4cd0d4
  | 4, 0 => 0x8ddd26b1333f160d7491a32084574976494fc3956225e5333949e5749a4494e52cd5cd4cce32cc845749724c4fc3955d26b131304b35885d24cce52415cd6c933304b35801794b8e52cd5cb5e5333f0e45835d25e53f4355ff5e533394b35899d24ccc12416397f9793f0e555d932394b32556275e5334349558be055e4fc39560d6e11a348b357d5ad4cce52cd5fe5e4e4304b35899d26d9333f15d27091a394b357b9794ccd22cd62c74954394845749924c4e52cd5cb4cd03390b3580976394c12cd5e55e533390b358359c4cce522160d5b133394b35
  | 4, 1 => 0x791794ccfc34960d551243948458356d594c12cd626749334349558bd795511839560d5b55a304b35835464cce52cd60d66d33394b358b1f54cce52415d26c53337cb35749b04cce52cd60d7d5334346958b1d24cce523d627699333949e589d79550e51dd62767133394b358bd79394c12795ea5e5333f0d25749434c8e52cd5d25c93132cb358a9d26c9333f162974933434b3583595468c12cd60d74979550fe58c179550e52cd6304cce52548458bd79550e521160d7493d30484574991468fc3956275e5333949d5749bf468e52cd5eb5e533348b35
  | 4, 2 => 0x899d25613343560d67d21338b3574933430e52cd60d5bcd2304b35835d2468f61a560d4cd09394b358b19c4cce52cd60d69954394775835793c4d225560d5e4ff304955749be468fc3955cb5e4f5390b358358f468d22cd60d5e4f83487755e5534cce52cd5794cd0e38cb355c94e4c4e52cd62c749334346958c6025e4fc3955f25e53335cb3583533434d62555fb69933394b358a533394952115cd5e5333f0d75
  | 5, 0 => 0x8ddd24cce52cc8e68a9d27151a35cb3672d794cce4304b367497649521394b368bdd26c933394b3686dde5e533394b36749cd6c933394b36835d25e5333e8e56735794cd2e394b36836025e533394906749744cd31394b36835794ccff39495683579348c1254776835f57151a3949968a9794cce42cc956835d24cd0d358b36885d26d933394b3672d795a933394b36835d25e5203949a6835d2511333948468a9f55e53335cb368357955132394b36835b85e533348b36749915e56b304b3689a055e521394b36835794ccf8348b36835d268533394b36835f55e56b304b36835d25e533450636835975e533394946749c25e533394b368a5d24cce52cc846
  | 5, 1 => 0x89d794cce53489e6835c75e533394b368b1f55e4e5304b36749cf5d925394b36835bb468e5348b368357952d33394906835e35e56b304b36749724c4e5304b368c5d25e552394b36835d25e5203949e68c5d25e5253949068b1d25e55c304b368356f4cce5348b36835975d933394b36835a655133394b3689a035e533394b36899d25e5333949e6835a64cce52cc9e6835d26c96b304b368359c5c533394b368cdd25e56b304b367add25e533394b36835d25511a394846835d26511a3f0e56835d25e51a320b36836026d933338b36835d25e4c12cc7b6749794cd17390b360020d5e5332cc435791d25e56b304b36835d25e541304846835e65e56b304b36
  | 5, 2 => 0x7e5794ccd2304b368ddf15c933348b368a9d26993335cb368b1d25e56b304b3674976494e5304b3673d794cce5390b368c1794cce52cc95672d794cd18390b360022f5e5333949e5835cd5e533394a068e5d250d33394b368bd794cce5254846835d26491a394b36899d25e533354b36835d25e53d304b36835d27111a394b3672db54cce5390b36749c95e533394b36749ad5d933394b36835d26996b304b368c5f55e525394b368de0d74933434696749aa5c533394b36835f54cd0d394b36749cf5e531394b368360c551333948468c5d26d925338b36749795d932394b36835f54cce5210696749795d133390b360020d74979318b35836027151a394b36
  | 5, 3 => 0x8e5dd5e533394b36001d25d932394b35889e75e533394b36831b95b533394b36831985b533394b367f9794cce5390b36835d26516b2ecb36835d25e56b3043468e5d270d1a394b36735795d13335cb360022674933434b35835d27151a394996749c15d933394b36835d2468e5304906002267493339490588dd264d33394b368ddd26b133304b36835d26416b304b367d5be4cd1a394b36749a75e533354b36835d2468c12106967f9d25e531394b36835d25e5333f895689e0d5e5333949e68a9d26d533390b368ddcd4cce52cc846899d24cce5254846835d25e4f1348b36749724c91a394b368b1f55e533394996835d25e520354b36835d25e4ff304b36
  | 5, 4 => 0x7b5d25e53338cb36835d25e5333548c6835d25e5543946e68a9d25e53342cb36835f45e533394b3683533394d625484685dd26c933394b36835d25e5333208460020d4cce52cc195835d25e565304b368bdd26cd33394b368ddd24cce52ac84689dfe5e533394b36869d25e533394a267e5d25e5333949060022f5e554394b358b2025e533394b36749764cce537cb367ed794cce5348b36835d25e55a304b36835794cd083949560020d748e52cc2e57b1794cce5348b36001d26b533394b3574991468e5304b36835d269533394b36835e75e56b2f0b36835cd5c533394b368a1d25e53334cb368b1974cd1a394b36835d25e5334586467e5a64cce5348b36
  | 5, 5 => 0x8e5cb6d933338b36835ef5e533348b36835d25d920394b36835f15e5333488b6749725a533394b36805d25c933394b36001d25e53336cb35835d267533394b368a9d26c933304b3689d794cce5254776001cd6c933394b358b1d24cd0d394b368360c5b56b304b368bd794cce52cc9e67497955d32394b36835d25e4c1210816835f1699333488b672db45e533394b3688dd25e56b2f8b368b9d25e51e394b368e5cb5e5333949068b1d24cce52106968c5d269925394b36835d25d933394a16819d25e533394b36749764cd32394b367e5d26d933338b36749764cce538cb36749ad4cd1a394b368de055c921394b3672d794cce4338b36749bf5e533394b36
  | 5, 6 => 0x835d24ccce304906835d25c5333948a6836055e5213949068b20d74933394906835d26b11a304b367f1d25e53335cb36749aa468e5304b368ddd25c9333949e68bdd25e56b304b368e5cb7151a394b3686e025e533394b360020d749792cc475835975c533394b3689dd25e533434b36735794cd32394b36735794cce538cb367e9d25e533394b36835d264d6b304b367497953133394906749a05c533394b3689dd25e533394906899d24cce52cc9068b1d25e5333949968357951d33394956749c14cd1a394b368a9d24cce32cc84688e025e533394b36811724cd31394b367a9794ccd2304b368aa0c5b53335cb36835f17151a348b36749915e5333f0e56
  | 5, 7 => 0x8353346907394b36835e365133394b368a9d25c53335cb36835e75e5333f0d268ddd25c933354b36835a64cce53489e6835d25d933394a2683579550e53487768a5794cce52cc956835d24cd04394846835e35e5333f0e568c9d25e56b304b36835d25e4f3394a26749794cd133949e689dd27151a394b368359c4cce5348b367497955533394a2689dd25e5333948b6836056d921338b36899d26d933418b368b1f56d933394b36749ac4cd31394b36835f16c933348b367a9a64cce5348b3689dd2699333948b6791d25e5333f0e568357955124394b3683533490e5254846835955e533304b36835e65e5333f0e56835794ccd23049e689dd26d933338b36
  | 5, 8 => 0x836056c921394b36791794ccd2304b36835cd5e5333949d6835794cce52f09e6835cd5e533394a26835794cce52780c68e60d5e554394776835d26d9333389e6836025e56b304b368c5975e525394b367a9d27151a394b36835f85e51c394b36835d25d9333948f68359e5e533394b36749ac5e533390b368b1d26b133394b36749ae5e533394b3689dd26c933394b368b1f15e533348b36749af5e525394b368dded5e533348b36881d25e5333949f6835f15d933348b368bd794cd213949e6835d2468f6394b36749c35e532394b36735794cd2f35cb36835d269133394b36895d25e533354b368c60c5b525394b3689dd269933304b36835d267d33338b36
  | 5, 9 => 0x835d26a533334b367a9794ccd2338b36835d25e5643f0c16835d263d1a394b36809795d933394b36749cd5e53338cb36899d25e56b304b36835965d933394b36835d24f533394846851d261d33394b36835424cce5348b36835d25e501304956815aa5e521394b36875d25e5333948d6749b24cce52ccab6835d25e4f83947768bdd25e520394b36835d26a133354b36835d25e533354906735794ccd7304b367edcd5e533394b368360c74933434696835d2641333f0e56835d25e533324a268357955121394846835d24cce52400967b1cd5e533394b36749b24cce52ccae68b2045e533394b36889d25e56b304b36749764cce5390b36835d25e4c8254776
  | 5, 10 => 0x89a025e533394b367e5975e533394b36835a64cce5254776749aa5e5333949e689dd25e564304b36835d27011a394b368360c63d33394b3683579484e53049e6749794cd15394a26835f25e533394b360020d7d533394905749cf6c933394b36835d25e4f1394956885d25e56b304b36749be4851a394b3689d714cce5348b368c6025e4e5304b36836055e54f394b36835954cd1a394b36002275e5333949e589d794cce5254846835d26c9333949e6749ca5e533394b3683597468e5304b36835d25c520394b368b2055e521394b367497256131394b36835d26393339483689dd26d533394b36835d25e4c12548168e5f35e533394b36735794cce5390b36
  | 5, 11 => 0x7f5d25e533394b368a9d25e53335ca26749aa5e533354b368dd794cd0e394b368356d468d2304b3688a055e533394b368c1d24cce52cc846835d25e556394726899d24cce5210696835d26d933414b36835d25d933394906835d25e56b304a268360c5e554394776835f75e520394b36899d26d93335cb36835d264d333f0e5685e025e533394b367d9d25e520394b368b1d25e5333949e6835d25e55c3f0c16835d25e53f394846835d25bce5304b3685dd261933394b36835d26c933354b36835d25e5414cd0d6835d24cce52ec9068c5794c8e52cc956836025e520394b36835cd5c133394b36859d25e533394a26002025d933394b35835f54cd1a394906
  | 5, 12 => 0x89a0d74933434b368b1d26c533394b368356d56933394b368be055e550394b3689a0d749333949067b9d25e533394b36749ab5e533394b36809795d133394b368358f5e533348b368b1d25e554394b368b1d24cce5254846835f54cce52cc906735794ccd7338b36835f05e533348b368e5764cce52cc956719975e533394b36835d25e533394896835d24cd0d38cb3689d7955133394b368e5cb5e56b304b368b1d25e533354b368c5d24c4e52cc84689d794cce52cc9e6835e25e533394866001fb5e533394b358be0d5e5333949e6835cd5e5333949e6835d25e533434626749be468e5304b368359f5e521394b36001d25e528394b3583e025e533394b36
  | 5, 13 => 0x89e005e533394b36835d25e5333d86968ddd25c96b304b36889d25e5333f0e567497955d31394b36839d26c933394b3681dd25e533394b36001cd5e53338cb358c5d25e525394a26865df5e533394b36749794cd1738cb367d5aa4cd1a394b368b1d24cd1a394906835d25e54d3946f68be0d5e554394b36835cd7151a394b36749764cd31394b368b1d26b533394b36835d25e4c128c8168359c65d33394b368c5d26b533394b3674976494e5384b36835cd5e533354b3689dd25e56b304b36835d24cd1a434696835d26e11a394b368356d59533394b36835d24cd023949e60022c74933394905835d25e4c12cc4767c5be5e533348b368360c4cd0d394956
  | 5, 14 => 0x835794cd0d3489560020d699333949e58e5cb5e520394b3688dd26c933394b36835e55e533348b36835f55e55c304b368be055e4e5304b368ddd261533394b36835d24cd0d3389568e5e55e533394b360020d67133394b358b5d25e520394b368bdd25e5333949068359a4cd1a348b36899d26d933304b3672d794cce3348b36835e764133394b36735794cd31394b3688de65e533394b368ddd268d33394b368e5794cce52b8956835d25e4c12cc7e68a9fb5e533394b367e5d25e520394b36835714ccd2304b36899f15e533348b368bd794cce52547768c5f15e525348b368aa055e52135cb36899d24cce5338906835975e5333949e68e5794cce52cc9c6
  | 5, 15 => 0x749724c521394b3689dd25e520394b368bdd27151a394b36825d25e525394b3689e0569933394b3689dfb5e533394b368ddd264933394b36835fe5e4d2304b36835d269964304b36835d25e533394346885d265133394b368be055e525394b36835d25c533394906835d25e554404e56809794cce52ccab68e5fe5e4e5304b36821d25e53335cb368a9d25e53335c9e686dd26c933394b36835d25e4f12106968359c4cd1a394b3687dd25e5333949b6885d25e5333f0e568b1d24cce52cc9068c6045e531394b368bdd26d933338b36809794cce52ccae6835975e533354b36
  | 6, 0 => 0x835d25e56b304b328de0d74979504c12cc697835d25e533394b3291e0d749794ed33394b378ddd25e533394b32ade0d801cd5e533394b3700227815794cce52cda0d749794cce52cc767835d25e56a4cce52cde0d7497948d1a394b37835d25e533394e12cde0d815d26c933394b370020d749794f0b30d5a0d749794cce1348b37835d25e533434841a5e0d749c5468e535cb378e5cb5e533394b3059c00835d25e564304b36749aa5e533394b31a5e27749794cce5304b370022f5e533394b3255a27749794ccd2304b3700227749794cce5139a0d7497948ce52cc777001d25c533394b303d800835792cc3d098106835d25d933394e12cde11749cb5e533394b37835d24cd1a394b3241e0d81579484e52cc0f78e5d25e5574cce52cde0d749794cce5308b37
  | 6, 1 => 0x8c60d749794cce5289e0d749795acc12cc487001d26a9794ccb30f5a0d735794cd1a394b378360c74933394b30e1e0d749794ccc12cc627835d26a5794ccd52cde27835794cce52cc957835d25c533394b328de0d749794cce52546e78a9cd5e533494e52cde39749795d133394b37835d268d794cce52cdc00749aa4cd1a394b36835d25e533394b3185e0d735794cce52cc777835d25e533484e5241e0d749a64cce52cc697835d25e533394b32b5c00835793ace52cc266835d25e5544cce5211e0d749945e5333f0e57835794cce5358b3255e0d749794cce52408d7835d25e533400e52cde0d749795a533394b378ddd25c96b4cce52cde0d805d25e533394b37835d26dd33468e52cdc00835794cce52cc2f6835d25e5333949e211c00835794cce5240106
  | 6, 2 => 0x835d26d933484ce2cdc007e5d24cce52cc16683602715794cce52cde0d749794cce52543178aa0d749a64cce52cde0d749795acc12ecb37835d25e533394b3201e37749724cce5304b3789dd25e533494e52cde0d781d25e533394b37835d25e533394b31f9e05749aa5e533394b377e5d26d9794cce52cde0d6ed794cce5348b370020d749a64ccb30f58008ddd25c9333944e60020d6d933338b3041a0d749cb5e533394907835d2615794cce52cde2c749794cce52cc697835d25e520394b3099e0d749764cce52cc697001794cce52cc1003da0d749794cce52cc727835d25e533390c12cde0d749794cce52c4697836055e521394c12cde0d7497956d33394b37836045e5334c4e52cde0d749794cce52886470020d81579484e5139a26749794cce52cc267
  | 6, 3 => 0x8c60c74979494e52cdc00835c5468e52cc106835d25e533354b3211e0d749794cce52780f78360c74933434e52cdc00835794d133394b36835f55e55c4cce52cde0d749cb6d933338b378360b749764cce52cde0d8157949521394b37835d261d33394b3181dea749794cce5304b37835d261133394b31a5c007a9d25e5333944e6835f1749c5468e52cde0d749794ccd6304b370022c749794ccb30f5800835d24cc4e0f4166835d25e533394d82cde0d749a25c533394b37835ef749794cce52cde0d749794ccfc394bc78360c74933394841a5e37835d25e5333949e7879d25e5724cce52cdc00835f14ccd22cc1660020d749764ccb30f5a2e835d25e520394b378c60d7c5794ccd22cde28835d25e533354b370020d749374cce52cda27749794cce52cc167
  | 6, 4 => 0x835d27155c468e52cde0d8316d4cce52cc7770020d74979570c12cda0d749794cce5340b37835d25e5334a8e52cde0d749794cce52883d7835d25e533394ab1dde0d749794cce52400f78c5d25e533394e42cde0d735794cce52cc697835d2649794cce52cddd26e5795b533394b37835d25e533394b3125dd2661795b533394b37001d25e4ed394b30998008e5cb4cce52cc166835d25e533394b2211e0d749c54851a394b37835d2711794cce52cde0d735795d133394b378bdd25e5334c8e52cde0d749794d8e5304b37835d25e5334b4e52cdc00835d25e533394af60020d74979394a2099a0d74979504e52cc5f78e5cb6d9794cce52cddd25e533494e52ccae78b205749794cce52cde0d81579484e52cc167835794cceb394b3099e37749cf5e533394b37
  | 6, 5 => 0x835d25e5333949e20de0d7c5d26c933394b37835d25e533304841a5e0d749995e533394b370020d5e533394b3049a0d7f9794cce5348b377e5d25e533394b30f5dea749794cce52cc1678c5d25d933394d72cde37749724cce5348b370020d735794ccb30f5800835d25e44e0f4266835d25e533394b30d1e0d749a659133394b37835d25e533394c32cde0d749a64cce535cb37749794cd10394b3255e267a5d25e533394b370020d74979404c12cda0d749794cce52ccaa7835d25e533394c1279c00835f15e4d22cc266835d25e5454cce52cde2f749bd5e533394b37835d272dc5468e52cde0d749794cce52cc587749795c9334c8e52cde0d749795ad60304b37001f974979394b3099a0d749794ccfb394b37749794cd25394b32adc00835d25e533320b36
  | 6, 6 => 0x22774933394b3059800899d26d933338b36835d262933394b31b9e0d749794cce52cc5e78be0d815794cce52cde0d749795711a304b37835f55e56b4cce52cddf9749794cce5338b378b1d25e533394d72cde0d815cd5e533394b37835d25e533394b32a1e0d7d5794cce52cc0f7835975e533394b31dde0d749794cce5388b370020d6c933394b3041a0d749794cce5288537749794cd32394b328de27749b65e533394b37835d25e533394c1241e0d5e533490e52cc957749794cce538cb328de0d749b54cce5390b37835d26d933338b303dc0072d794cce5390b368e60d5e533394b3091c00835d2394b30981668ddfe749794cce52cde37835d25e533354b37835d25e533394b3299e27835d269933394b370022f749794cce52cd80089df15e533348b36
  | 6, 7 => 0x1794ccb30f41003da0d749794cce52781678bdd25e533468e52cde0d7497957133304b370020d749b64ccce139a0d815b65e521394b378b20d749b64cce52cde3972d794cce52cc3d70022a749794cce42cda2f749794cce52cc777835d25e533394b304dc00835f54cce52cc846835d25e533494e5279e26749794cce52cca37835d25e533394b30f9e0d825d25e533394b37835dc5e533394b31dddd25e5333b4e52cc267835d25e533394ae1a5e0d7d579468e5304b37839d25e533394d72cde0d749794cce5288267835d25e533354b303de0d749b24cd21394b370023972d79394b3099a37835d24cce5254847001d25e520394b303da0d74979404c12cc777835f15e533348ce2cde39749c35e533394b37001d25e533394b3029800835d25e4c12cc816
  | 6, 8 => 0x835d25d933394b32b9e3972d794cce5338b37835794cce5348951dde0d749794cd0f394b37749915e533394c12cdc00835d25e4f1394b36749cf5e533494e52cde0d7497954933394b37835e7749794ccfc395e0d749794cd04394b37835d25e533494e5241e0d749794cd01304b37001aa5e533394b3041a0d7c5794ccd22cc2678e5d25e533394b32b9c0074dd24cce52cc16684dd272d794cce52cdc00835d250d33394b36835d25e53347ce52cde0d7d5794cce5304b37835d25e5333bcb31a5e23835d25e5333f0e570022772d794cce52cd800835f55e5333944e6835d25e520394b328de0d749794cce52cc8e70020d81521394b3059a0d749794cce52cc717749cb5e5334c4e52cde0d749c5468e52cc0f70020d749795acc12cda0d749b64ccce304b37
  | 6, 9 => 0x835d25e533304b3205c008360c5b5332cc3d6835d25e5334ace52cde2c7c5d25e533394b37835d25e533394cf2cde0d749c5468e5304b378ddd25c933394b3255e0d749795ad59304b370020d749c5468e5139a377b5d25e533394b37835d25e56b304b31dde0d74979505333948478b1d25e533394b32b1e0d749794cce52ccac70022774979394b3099a39749794cce52ccab7835f1749764cce52cde0d789d25e533394907835d25e533394b31f5c00835a64cce52cc1060020d83133394b3209800835d24cce52cc176835d25e5333949524dc008c9d25e533394b36835d25e56b304b3041dd26a9794cd21394b370020d749374ccb30f5a0d749795b56b304b37835d25e533354c12cdc00835d25e5333544e6835d25e56b598c12cde0d8316d4cce52cc697
  | 6, 10 => 0x835d25e53342ce52cde0d749764cd21394b3700210749794cce52cda0d749794cd0d348b37835f55e533494e52cde0d749794cce52789b70022c5e533394b3041800835333944e058106835975e533394b31a5e31749795d925394b378bdd25e533394b32b5e0d749794cce52cc7b7835d25c533394b31dde0d5e533348c12cc9578a9d25e53335cb3041e0d7d5794cd1a394997835d25f5794cce52cde27749794cce52cc3d7835d25e533394b42cdc007a9d24cce52cc1668a9d25e56d4ccd72cde3972d794cce52cc267835d26d933494ce2cde2a8360c5b533394b37835d25e533394d2241c00835764cce52cc106835d25e533394d42cde0d7499f5e533394b3789dd25e5334b8e52cde0d749795ad1a304b3700212749794cce52cda0d749794cce52cc977
  | 6, 11 => 0x835d25e533394a227de0d749b65e5333949e70020d749774cce52cda0d749b64ccd2338b378b1d25e55c4cce52cdc008ddd25c8e52cc266835d25e5333c4e52cde0d81579484e52cc3d700231809794cce52cda39835794cce52547770020d65d794ccb30f59e4749794cce5304b378bdd25e533394b31a5e0d74979480e52cc6f7835d25e54f4cce52cde0d749794ccd52cc1670020d65d33468e52cd800836055e4e52cc2c6835e65e533394c12cde27749794cce5338b378a9d25e533468d72cde17749794cce52cc657835d25e533394b32bde0d749b25ad33394b37835d25e533494d52cde2c749794cd21394b37835d261d33394841a5e2a749794ccd72cc77788dd25e533394d72cdc00835d270d1a394b36835d25c91a394c12cde33749795ad33394b37
  | 6, 12 => 0x749be5e533394b31ddc00835794cd213949e6835d26c933394c12cde378a9d24cce52cc847835794cd2139495211c008bdd25e5332cc3d689dd25e533394b3099c00835d26c9333944e6835d25e533394b3169e0d749794cce4338b37836055e521394ce2cde0d815975e533394b37835d25e53339498211e37749724cce52cc3d70020d749333949e059800749794cce52880f6835d25e52f468e52cde0d749795acfc394c17749be5e533394b3041e0d749a64cce53488b7835d25e554394951ddc007e5794cce5348b36835d8749794cce52cde1b749794cce535cb3700215749794cce52cd800835d95e5332cc3a6835d25e52f394b31dde2c749cb5e533394b37835d25e533394b3085e0d7f1d25e533394b37835d271525468e52cdc008a9cd5e53335cb36
  | 6, 13 => 0x836025e533394b31dde0d7c5795c933348b37835d269933394b303dc007c5794ccd22cc0f6835d25e533394b30cde0d78d794cce5304b37835e15e53339495211e0d749c5468e5348b37835d25e5333b0e52cde0d749794cce528ca278360c5b533394d72cde0d749794cd2f394b37835d26d1794cce52cde0d749794cce52cc147835d25e56b304b317de0d749795acc12cc697899d25e533394e32cde0d749cf5d933394b37835d25e533394d222dc00889d25e533394b360020d5e4e513826041a31835d25e533394907836055e562484e52cdc008ddd26b133394b368e60d749794cce5241c007a9d25e4e52cc2668da0d749714cce52cde0d735794cce52ccab7835f1715794ccd22cde0d749885e533394b370020d748b30f426059a0d749794cce5210627
  | 6, 14 => 0x20d7496f4cce52cda0d7497957ce5304b37835d25e4d2304b31dde0d749794cce52fcb378b1d25e56b4cce52cde0d7c5794ccd22cca37835d26b1794ccc12cdc008c5d25d925394b36835d25e533398c12cde37749724cce52cc267835d26d933394b3025e31835d26d933338b37835d25e533394960f5e39835d26d933338b37749aa5e533394c12cde2a749794ccd72cc697835d25e520394b30b5c00749aa5e5333944e67a9d25e533394ce2cdc0074933394b30580f68e5cb715794cce52cde0d749794f533394b378a9d25e5744ccd72cde0d749794cce5254907835e75e533348c12cde0d735794cce52cc84700230749794cce52cda0d749714cce52cc697836025e533468e52cdc00749794cc4e0f40f6835d26996b4cce52cde0d74933394e32cc847
  | 6, 15 => 0x835d25e533394b31e1e0d749815e533394b370020d74933354b30598008360569933394b36835f5749c5468e52cde2c835f55e533394b37835d26353339495211c00835794cd07394b36835d25e533394b31f1e2a835d25c533394b37835d269933394c12cdc00835d26ed1a394b36835d269933348c12cde2c74979468e5304b37835d26d9794ccd52cde0d74979468e5304b370020d749a64cce5139800835d25e5332cc42600226749794cce52cda0d74979468d2304b370020d749714ccb30f5800835f54cce52cc166835d25e559394c12cde0d749805e533394b37835f3749794cce52cde0d65d794cce535cb37835d25e5333fce52cde0d831794cce52cc2470020d749793949e099a31835f55e533394b37835d25e533394b3075e26835d24cce52cc847
  | 6, 16 => 0x835d25e533394b31e9e2c749ce5e533394b378c5d25e525394b31dde0d749794cce53389e78aa05749794ccd72cde2c749794cce5304b370020d7497f394b30899d26f9794cce52cc6978e60d749c5468e52cdc00849d25e5332cc3d6835d25e533348c12cde398c5794cce52cc9570022c749794cce5139a0d749b24cce5348b37899d25e533394b3041c008c5d25e531394b36835cd5e5334bce52cde2f749794cce535cb37835d25d933394c12cde0d7497955933394a27749cd5e533394d72cde3174979494e52cc1070020d749764cce5139a0d749794cce5314b370020d7497939490099a0d74933468e52106978c5d25e56d494e52cddea749794cce52cc267749795c933394e42cdc008b1d24cce52cc846835d26d933338b3255e0d749794cce52783d7
  | 6, 17 => 0x835d25e5333f0e52ede27749795c933394b37835d264133394c12cde0d749424cce52cc957835d25e533394b31a1c00749be5e5332cc3d6835d25e533394b3171c00835d26d8ce2cc266835d27151a394b3255e0d74979480e52cc777835d269933494e52cde0d809794cce52cc697001d26f933468e52cda15749794cce52cc69700221749794cce52cd800835d25f0e52cc266835d25e533394bd2cde0d7c5a65e533348b37001d25e4e52cc2603da0d749794cd143949e78b20d749c5468e52cde0d74979480e52cc1070020d5e554484e52cda0d749864cce52cc6970020d5e5332cc3d0419d25e533394e42cca378c5d25e525468e52cde26749794cce52cc77789dd2715794cce52cde267497957d33394b37835d25e5333f0e5121e0d749334690d394b37
  | 6, 18 => 0x836055e572484e52cdc0081579484e52cc0f6835d25e533354b30f5e0e749794cd25394b370020d735794cce5139a0d749794ccf6394b37835d25e53339490099e0d831bb5b533394b370022a749b24cce52cda27749794cce52cca37835d25e55a4cce52cde0d7497959d33304b37835d25c533394d72cde0d749944cce52ecb37835d25e533394b30c9e0d749794cce53043470020d809794ccb30f5a0d74979504e5304b37835f55e533394b30f5e2c749794cd25394b378c5d25e525394e12cdc00835d25e4d52cc266835d25e533468e5265dd26a9794cce5348b37835d25e56b35cc12cde0d749794cce52cc4c78be0d81579484e52cde0d749794cce52ac8478e5d26b1794cce52cde0d749794cce531cb370020d7d579394b3099800835794cceb394b36
  | 6, 19 => 0x835d26d933338b3099e0d7496d468e5304b37002275e533394b3255a0d749b24cce52cc9578c5d25e525394b31a5e0d831794cce5254777836055e521394b328de0d749794cd2c394b37835d5749794cce52cde2c749794cce5348b377a9d2715794cce52cde0d749c5468e52cc3d70020d394b309816041a0d79d794cce52f0b37835d25e533354ce2cdc008360c4cce52cc1a60022f5e533394b3041800835d24cce8394b36835d25f9794cce52cde0d749794cce52e8b37835d25d933394d22cde2c749794cd31394b37001ea5e533394d22cd800835d2714e52cc306835d25e533394b31e5e0d5e533484e52cc9e7835d25e5654cce52cde358360c5b533394b37835d25e533394b31b1e31749794cd31394b37835cd5e533394c12cdc00835f56d933394b36
  | 6, 20 => 0x20d5e56b304b3041a0d5e533394d2254847835d25e533394dd2cdc00899d25e5332cc3d6001d25e53a4ccb30f5800835d25e5332cc3b6835cd5e533394b3059e0d7497958533394b378360c5b56b4cce52cdc00835d25e5333945368360c5b533394b303dc008c5d25e5252cc3d60020d7c5a64ccd22cda0d749794cce5210817835d26d933394bb2cddd25e5764cce535cb37835d25e520394b31a5c005e5333944e0400f68ddd272d33394b3211e0d749794cce52cc2b789dd2699794cce52cde0d749794cce5380b37835d25e533394b315de0d7d5b64cd1a394b37835f55e533394b3099e2a749794cd32394b37001d24ccb30f41603da2f749794cce52cc847835d24cce533895211e2a749794cce538cb37835e8749794cce52cde26749794cce52cc697
  | 6, 21 => 0x835d2625794cce52cde0d749794cce52cc6470020d8316d4cce5139a11749794cce52cca370022a5e53335cb3041a0d749b24cce52cc3d7835d25e5334a4e52cde26749794cd2d394b37835d25e56b304b3211e0d749794cce52887778a9d25e53335cb32ade23749794cd25394b37835c865d794cce52cde0d749794cd30394b37835d25e568394c12cde26815d25e533394b3788dd25e533394be2cde0d749b65d933394b37835d25e533394b3081c00835d25e5202cc3d6835d25e533394b82cde0d749795ad21304b37749aa5e533394b3255c00835d24cd0d338b360020d655794cce52cda2c7d5d25e533394b370020d749b2394b3099a0d77d794cce52547778c60d749a64cce52cde11749795c933394b370020d5e533394d2279800835d24cce5338906
  | 6, 22 => 0x1d25e5333949003da0d7c5794ccd22cc777001d26a979394b3099a0d749794811c394b377e5d25e533468e52cde0d749794cce52cc5270020d749794fce52cda2a749794ccd72cc84786dd25e533494e52cdc00749794cce52cc046835d25e533344b31a5e0d749764cce52cc95789e055e533394d22cddf9749794cce52cc777835d263d794cce52cde0d749794cd11394b37835d25e533394b1255e0d74979590e5304b37001d25e4b30f42603da0d74979590d2304b370020d7493339ce52cda2a749794cd2135cb37835f0749794cce52cde0d749cb5e56b304b37835d25e4f1394b3211e0d815d25e520394b370022c74933394b3059a0d8316d4cce5304b37835d25e5724cce5279c00749794cce52780f6835975e533394b303de37749cd5e533394b37
  | 6, 23 => 0x835d25e533394b313ddd26f9794cd21394b377497954533394b3255e0d8316d4cd25394b37899d25e533394d72cdc00851d25e533394b36835d25e533394a3241c00835d24cce52cc3968de0d749795acc12cde0d749b24cce52cc267835d2631794cce52cde0d749795acc12cc817835d25e533420e52cde0d749934cce5304b37835795b933394d22cdc006f9794cce52cc1060020d749a6394b3099a0d65d794cce5304b37835e9749b64ccce2cdc00835975e5333944e68e60d5e53339495211e0d7e1d25e520394b37835d26b133468e52cde0d749794cce52dcb37001d25e533394b3009a0d7c5794cd1a348b37835d25e5624ccc12cddf1749be5e533394b37835d25e533394a3279e2f749795ad33394b378d5d25e533394b328de2c749794cce52cc957
  | 6, 24 => 0x835d25e5334b8e52cde0d749764cce52cc3d7001d25e533394b3005a0d749795acc12cc0f70022f815794cce52cda2a749794cd2f35cb37001f55e533394b303da0d74979480e535cb37835d25e533394a21c9e3972d794cd1a394b370022c74979394b3099800835cd4cce52cc1660020d748e513826059a0d74933394d62cc847835d25e533394b32a5e38835975e533394b378bdd25e533394c12cde37835d25c533394b3700224749794cce52cd8008bdd25e5333944e60023973d794cce52cda0d749794cce52e4b37001d25d933394d72cda3972d794cce52cc777835d25e533394ca2cdc00749b64ccce2cc0f6835d25e533414e52cdc00835d25d8e52cc266835d269933394b30f5e0d749794cce52cc50700227749a64cce52cd8008add25e533394b36
  | 6, 25 => 0x1d27151a394b303d9f9749794cce52cc6978e5795c933394b3255e3174979494e52ccae78c9d25e56b4cce52cde0d815bd5e521394b3789e0d815794cce52cdc008b1d26d933394b36835f55e533394b328de0d76d794cce52cc6270020d7c5794ccb31119d26a9794cce52cc267835d25e533394b3135c00835d75e5332cc3d6835975e533494e52cde2f835794cce52cc95700229749794cce52cd800835d26d9332cc466836025e533394b3211e0d749b64ccce2cca37835d25c533394b303de17749794cce535cb37835d25e533354cd2cde2c749794cce52cc3d700227749794cce52cda0d749795c933354b37835d25e5333bcd22cdc00749794ccd52cc0f6835d25e533394a21a5e26835d26d933394b37835d2701794cce52cde0d749794cce52cc927
  | 6, 26 => 0x835d25e533394b329de0d749714cce5304b370021174979394b3095a267c5d25e533394b370020d749714cce5139a0d749794cce52cc53789dd25e533468e52cde0d749794cce52406f78bdd25e533394b3059e0f749794cce535cb370020d7d5c5468e52cda0d749794cce12cc6970020d5e533394b3045a0d7497952533394b378c5f174979494e52cdc008e5fe5e533394b3600133394b30581003da27749794cce52cc777001d25e525394b3001a0d749794cce52cc9c78bdd25e533494e52cde0d749794cce52cca57835d269933394b3099dd2735794cd25394b378aa0d749794cce5289e0d7c5794ccd22cc6970020d749795acc1139800835d25e56b2cc486835d25e533354b328dc00835d25e5332883d6835d25e533394b31d1c00749794ccd72cc036
  | 6, 27 => 0x836055e521394b31dde0d7497951d33394b378e5cb5e533394b31a5dd272d794cce538cb37835d25e533394b3145e0d74979490e5304b37835d25e53f394b31a5e317497949521394b3700227735794cce52cd8005e9794cce52cc1068357955133394d22cdc00835d25e4e52142668b1d26d933468e52cde0d749794ccf2394b378a9d25e53335cc12cdc00899794cce52cc106835d25e5394cce52cde2c749794cce52cc2670022a749794ccd7139a0d7497957933394b37835794cce5348b3279c00735794cce535cb36002315e525394b3041a0d74933394ce2cc907835d25e533394dc2cdc00835d25e5333c0e56835d27151a394b328dc00835cd5e4e52cc266001f9749794ccb30f5a0d749794cce52cc3f7835d25e533394c82cde0d749794cce5278547
  | 6, 28 => 0x835d25e520478e52cde0d749795acc12cc167835d25e533394b30a9e0d809795ad33394b37835d25e533394b62cde0d8319a5b533394b378ddd25c933394b31dde0d735794cce5338b37835794cd07394b3211e0d7497948520394b37835d25e533394b30a1e0d5e56d4ccd2304b37835d25e56b494c12cdc00749794cce52cc056835d25e533394b3199e30749794cd24394b37835d25e56b304be2cde0d749794cce52cc7578c60d8316d4cce52cde0d749835e533394b37836055e521468e52cde0d749794cce52cc6b78c5d25e525394b3211e0d749794cce52cc4570020d749332cc3d05980083579480e52cc1068ddd25c933394b3041e0d7499a4cd1a394b3789df15e533394d22cde0d749794cce52b89578de0d74933394b30e1e26749794cd21394b37
  | 6, 29 => 0x8a9d25e53335cb3059e31835975e533394b377a9d25e533394b31dddd25e5334c4e52cca378360c749764cce52cde39835975e533394b37835d25e525490e52cde0d7d5c54cd1a394b37835d272d79480e52cde2a749794cce5390b378de0d74933394841a5c0084dd25e5332cc3c6835d25e533354b3109e0d749794cce535ca27835d25e533434e5255e0d749794c521394b37835da749794cce52cddd25e5744cce535cb370020d74979550e51dd9d26f9794cce5304b3700179394b30981003d800749be5e5333944e6835d25c533494e52cde14749794cce52cc697899d272d794cce52cdc008e5cb5e5332cc3d684dd25e5724cce52cde0d795d25e533394b378bdd25e533394e02cde0d749af5e533394b37835d25e4e5304b3205e26749b64cce5338b37
  | 6, 30 => 0x8a9d25e53335cd22cde0d7c57959133348b370020d749794cce5151a0d7c5794ccd7348b37835d24dd33394b30f5e0d749794ccc82cc957835d25e533394b52cdc00835d25e4b30f42668bdd26d9794cce52cde378c5d24cce52cc847835d26c5764cce52cdc00835ed5e533348b36835d25e53339485099e0d749794cce52cc1578e60d5e5544cce52cde37835d24cd0d394b378c5d273d79494e52cde0d809794cce5304b37749794cd0a394b3211e27749794cce52cc697835d25e533488e52cdc00836025e5333944e6835d262d794cce52cddea749794cd1a394b3784dd25e533394b328dc00835d25e533434696835cd5e533394b3099e0d749794ccfd394b37835d25e533394b3245e0d74933490e52cc847835d2651795acc12cde0d749795acd2304b37
  | 6, 31 => 0x835d269933394b328de0d749794cce52548170020d741794cce52cd800749333944e0580f6835d25e520394b303de0d749794cce52401078ddd25c933394b31a5e0d749794cd1a3949e7835d25e5333e0e52cde26835d26d933338b37001d25d933394b303da0d749795acc12f0b370020d74933394b3061800861d25e533394b36835d25e533394b32c1e0d749794cce5278777899d25e56b4cce52cde0d8316d4cce52cc3d7835d25e533394931a5dd25e5764cd25394b37836055e521394b31a5e0d7497950133394b37001d25e533394b3039a27835f15e533348b37001d269933394b303d80089dd25e5332cc3d6889d25e533394c12cdc008ddd25d933394b36835d25e533404e5255e0d7f9d25e4e5304b370022f74933394b30598008360c5b4e52cc266
  | 6, 32 => 0x835d25e533394b3155e2c749794cce52cca37861d25e533394b31dde0d749794cce52101c77a9d25e533394b31a5c008ddd25c9332cc3d689dd25e533394e42cde26749794cce5304b370020d749795acfc305a0d5e5334c8e52cc95700226749794cce5139a0d749b65c533394b370022c7d5794cce52cd800835d25e5333f8b368bdd25e5754cce52cde3174979494e5304b37835df5e533394b31c1c008c5d25e5253944e60020d7496b304b3059800749724cd31394b368aa0d81579484e52cddd26f9794cce5348b37835d25e533394901dde0d831cd5e533394b378e60d749795acc12cde0d749794cce5278637836025e533394b3059c00836055e5212cc3d60020d65d79394b3099a0d7491a394c12cc8470022674933394b3211a0d749b85e533394b37
  | 6, 33 => 0x835f55e533394b31dde0d815794ccd2304b37835d25e5333f8b31ddc008b1d27151a394b36001ea749794ccb30f5a0d7497958133304b370020d669794ccd22cda0d749794cce52cc48700219749794cce52cda2f749794cce52cc3d7835d26d933338b31dde0d749b657d33338b378de05749724cce52cde0d735c55e533394b3700237735794cce52cd8008a9d24ccd72cc1660020d69933394b3255a1d835d25e533394907835d25e520394c12cde0d8316d4cce52cc267001d25e533394b302d800835d25e5203944e68ddd25e53345ce52cde0d749b64ccce2cc107835d25e56b304b3255e0d74979394c1254777835d26f1794cce52cde27749794cce52ccaa70022f74979394b3099a0d7497951133394b370020d5e53346ce52cda0d749794cce52cc277
  | 6, 34 => 0x231749794c8e52cda2f7497958933394b370020d749794cc960f58008be055e521394b36835d27151a394b3041e0d65d794cce52cc267835d25e5333949e1a5e3174979494e52cc167835f15e533348b3211e0d749794cd1a354b37899d25e533494e52cde29749794cce5358b37835d25e533394b321de21749794cce5304b37835d25e5333d0e52cdc0083533394b30581068bdd25e533394ce2cde0d749794cce52cc377835d25e533354b31dddf9749794cce52cc847001cd5e533394b303d800749794cce52cc0d68ddd25e5574cce52cdc00749793944e0980f689dd25e5644cce52cde2a749794ccd72cc957835d25e533394b31b5e27749794cce535cb370020d5e5331383d041a0d749794c4e5304b370020d749424cce52cda0d749794cce5300b37
  | 6, 35 => 0x8aa0d749794cce5279c008c5d26c933394b36749be5e533394b3255e17749794cd25394b370022a7497935cb3099800835d25e4e52cc2d60020d749794cc9e0f58008b1d25c933394b368c5d25e525394d22cddd25e533394d72ccae78bdd25e533394b3099e0d749794cce52cc6f78ddcb5e533394d22cde0d809b65e533394b37835d25e533394480d1e0d749794cce52406970022a809794cce52cda0d749795511a394b37835d24cd1a39495211e0d749794cce5368b370020d74979394b308da0d749795ad333f0c170020d74971394b3099a0d81579484e535cb37835d27151a394b31dde0d7497949520394b370020d8313339495211a0d749794ccd52cc6378e5d25e5764cce52cde19749794cce52cc777001d25d933494e52cda0d749794cce52c8777
  | 6, 36 => 0x8e5d25c933468e52cdc0083579394b3098106835d25e53335cd62cde0d7497958d33394b378de0d7c5794ccd22cde0d749794cce52cc547749794cce535cb32ade0d749794cd16394a270020d749794cc900f5a0d74979480e5348b378b1d25e533394df2cde0d749794cce537cb378b1d271533468e52cde0d79dd25e56b304b37835d25e533394b3079e0d749795ad33394a27835d25e533394a203de0d749794f11a394b370020d74933468e5241a23835d25e56b304b378360569933394d22cde0d749794ccea394b37835d25e56b338c12cde0d749794f0e52cc77700233749794cce52cda3972d794cce52cc847835d24cd31394b3211e0d749794cce52cc42783608749794cce52cde26749794cce5348b370020d80933394b3059a0d749714cce52cc3d7
  | 6, 37 => 0x835d25e533354d32cde0d749794cd27394b37871d272d794cce52cde0d5e533394d22cc987835d26c933394b31dde0d749794ccd52cc697835d25e533394de2cdc00735794cd25394b36835f15e533348b303de0d5e5714cce5348b378c5d25e5334c8e52cdc00749794ccb30f40f68c5d25e533394e32cde0d749794cce52cc4b7001d26f979394b3099a1b749794cce52cc7378be055e533484e52cde0d749794cd012cc5f7002275e533394b3041a0d815d25e533394907835d25e5384cce52cde0d749b24cce52cc10783dd25e533494e52cde0d7d5794cce52cc697835d25e55d4cce52cde2a749794ccd7338b37835d25e532468e52cde0d5b533468e5348b370021074979394b3099a0d749794cce5364b37835d26d933338b31a5e0d749794ccee394b37
  | 6, 38 => 0x749aa5e533394b3041e2a835d25e533354b3700239749764cce52cda0d749794cce535c9e7835d25e533348d12cde0d8316d4cce52cca37836055e533394b3031df9749794cce5304b370022674933394b3059a377c5d25c933394b37001f9749794cce5139a0d815d26d933338b37835d25e533394b31a9e0d749c5468e52cc697835d25e53339490161c008c5d2494e52cc1668aa0d7d5794cce52cde2a749794ccd72cc267835d25e533394b30b5e26749cc5e533394b370020d80979394b3099800835d25e541304b360020d7d5794ccb30f5a27749794cce52cc8478c5d26d979494e52cddd26f9794cce52cc3d77497952133394b3211e0d74933468e52cc937835d25e533394c1289e0d749794cce3348b370020c5b533394b303da0d8317955133394b37
  | 6, 39 => 0x836025e533394ce2cde0d749794cce535c9078e62a5e533394b3255c008b1d25e533394b368ddd25c933484e52cddd25e5744cd25394b370020d749c5468b30f5a26749794cce52cc957835d25e53339490219e27749795cd33394b37836055e521394b3211e2c835d24cce52cc8478bdd2715794cce52cdc008b1d25d933394b36749aa5e533394b31ddc00835d25d933394b3687e0d749794cce5279c0065d794cce52cc0f68c5d25e525394b3255c008dd724cce52cc10600237749744cce52cda0d749794cce52cc6778c60d74979480e52cde0d815794cce52f0b370020d5e533448d22cda39835d25e520394b37835f15e533348c12cde3972d795ad33394b37835d25e51a3f0e5305c00835f15e5333484e6835d25e533394c42cde0d809794cce52cc3d7
  | 6, 40 => 0x7e5d25e533394b3059e0d72d794ccd2304b37835f15e533494d22cde2a831d25e53335cb37835d25e53e4cce52cde0d749764cce52cc7778b1d25e533394b3041e3972d794cce5304b37835d25e533394b3105c00835d25e4ef2cc1f60023972d794cce5139a0d749794cd26394b37001d2394b30981603da0d65d794cce52cca37835d25d933394b3041e0d74979535333949078bdd25e5724cce52cde20835d25e533394a27835d25e4e5304b31b9c008a9d25e53338cb360020d4ccb30f416041a0d749a64cce52cc777835d25e520394b3255e0d74979468c12cc697835d25e533394b31fde0d749794ccfc348c170020d5e533438e52cda0d831d25e56b304b37835d26511a394c12cde2a835d27151a394b37835d25e533494e5289dd273d794cce535cb37
  | 6, 41 => 0x835d25e533394a3205e0d7498e5e5333949e7899d25e533394b30f5dd25e53a4cce52cc3d70020d749794cce50d18008e5cd5e533394b368de0d81579484e52cde0d775d25e533394b37835d25e533394b3101e0d749794cce52cc3678c5d25e525394b30f5e0d7c5a64cce5348b37835d24cce5338841a5c00835714cce5348b36835f55e533394d72cde0d749ba5e533394b370020d7494a468e52cda0d749974cd1a394b378e5d25e53345ce52cde0d779794cce52cc777835f15e533348b3059c00835d25e5333945868bdd25e533394b328de27749795ad33394b37835d25e533474e52cddea749794cce52cc847835d26d93335cce2cdc00899d25e4e52cc266899d25e533394b32a5e2c749794cce52cc777835d26c933394b31a5e0d809794cce52cc267
  | 6, 42 => 0x23174979494e5338b378a9d25e5334c4e52cde0d749b6468e5304b3700226749b64cce52cda2a749c55e53335cb37835794cd21394951ddc00835cd5e533394b360020d749b24ccb30f5800835d25e4c12cc1b6835d25e5725acc12cde37749794cce52ccae78a9d2735794ccd72cdc00749795acc12cc0f6835d25e533394981dde0d749794cce52cc4a7835d25e53335cd52cde0d829cd5e533394b37835d25e533394b30a5e0d749794ccfc394be7835794cce5390b3255e0d749794cce52cc637
  | 7, 0 => 0x20d749795d133394b37000005e533394b30400f60020d74979494e52cc267835e7749794cce5304b380020d749794cd23394b3788e0d749794cce5304b38835d2715794cd21394b38835f1749795c933394b38835d25e533394ce304b388be0d749794cd21394b38001f1749794cce52cc0f70020d749794cce53384e7835d25e533394b30980f8001d25e533394b303c0670020d715794cce52cc1070020d749794f1332cc3d70020d74933394d22cc1670020d7497955d33394b370020d74933394ce2cc8478c60d749794cce5348b380020d749794cce5384b37835d9749794cce52cc3d8835d25e533394c12cc3d8835d25e533394b3254168835f1749c55e533394b38835d25e533468e52cc7780020d749794cce51383d7835d26d9794cce5348b3800226749794cce5338b378de0d749794cce52cc2680020d7c5794cce5348b37835d25e533494e52cc958
  | 7, 1 => 0x231835d24cce52cc1670022a835d25e533394b3700239835d24cce52cc167835d25e533484e52cca3800000835d25e5332cc3d60020d74979394d22cc267835d25e533494e5338b380020d749794cce52ccb170020d749794cce52cc3a7835d25e533394b31a41088c60d749b65e533394b388e60d749b65e533394b38835d25e56d4cce52cc698002398a9d25e533394b370020d5e533394b328c107835d25e533394b30f416885e0d749794cce52cc698001d25e533394b32100f7835d25e533394c12cc2680020d749794cce52cc6070020d749794cce5138267835d25e533494e52cc3d8835d272dc55e533394b3800237749cb5e533394b37835f1749794cce52cca38835d25e5724cd21394b38001d25e533484e52cc0f70020d749794cce52cc5f70020d74979394b30981670020d72d794cce5348b370020d7497950533394b370020d5e5724cce52cc107
  | 7, 2 => 0x835975e533394b360020d749794cd1a2cc3d7835d2715794cce52cc0f800237749794cce52cc0f7835d25e533394b30981688aa0d749794cce52cc7780020d749794cce52cc6270020d5e533484e52cc9570020d749794ccb31dc3d7835d25e533394d2338b380020d749794cce52cc987835d25e533494e52cc2680020d831d24cce52cc8470020d74933394b32541670020d749795c533394b378aa0d749794cce52cc1088aa0d749795b533394b388c60d749794cce52cc9580020d749794ccb30f4107835d26d9794cce52cc9580020d749795b5332cc3d7835d25e533468e52cc698835d25e533394d22cc3d80020d7496d4cd1a394b3784e0d749794cce52cc3d800227749794cce5348b378360c749795ad33394b388360c749794cce52cc0f8835d25e533394b31dc5f8000008360c5b533394b360020d749794cce52cc827835d2635794cce52cc958
  | 7, 3 => 0x835d25e5414cce52cc6980020d74933394b30f41670020d749794cce5358b370020d7497959133394b378c60d749794cce52cc3d88e60d749794cce52cc3d8835d2715794cce5304b380020d749c55e5333944e700000835d2394b309816600231749794cce535cb37835d25e533394d22cc268000008bdd25e533394b360020d749794cce52cc5b70022a835cd5e533394b370021c835d25e533394b3700231835d25e4e52cc2670020d749794cce52cc1b700239835d25e4e52cc267835d25e5725ad33394b38001d25e56b4cce52cc0f70020d749b65e4e52cc2670020d749794cce52cc2270020d749795a133394b3783605749794cd1a394b380020d749795e133394b3783605749794cce52cc7780020d5ed794cce52cc1070020d5e5354cce52cc1078360c749794cce5304b388aa0d749794cd1a394b380020d749794cce5390b370020d831d25e5333944e7
  | 7, 4 => 0x20d749794cce52ccae78e60d749794cce52cc268835d26d9794cce52cc268835d2715794cd25394b38835d25e533394c12cca3800000835d25c533394b36835d25e533394ce2cc9588aa0d749794cce52cc698835d25e533468e535cb380020d749794ccb31a43d7835d25e533394d72cc7788aa0d749795d133394b3800000835d25e56b304b360020d749794cce52cc387835d25e533394b32543d80020d74933394ce2cc167835d25e533394d72cc108835d25e533394b31a4608835d25e533394b31dc5b80020d749c35e533394b37835d25e5724cce5304b388c60d749794cce5338b38835d25e56d4cce535cb38001d25e533394c12cc0f78e60d749794cce5338b380020d749795c9333944e700000749794cce51380f68360c749794cd25394b38835d25e533394b31a45f800227835d25e533394b37835d25e56b4cce52cca380020d74979394b3254267
  | 7, 5 => 0x835d25e5724cce5348b38001d25e533394d22cc0f7835d25e533394b328c168835d25e533394ce2cc3d800000749be5e533394b360020d749795ad33304b370020d749794cd21394b37835d25e533448e52cc9588aa0d815d25e533394b38835d25e533394c12ecb380020d749794cd0d394b370020d74979394ce2cc2670020d815d25e5332cc3d700000835794cce52cc1060020d74979394b30981c7835d2715794cce5348b38835d26f5794cd21394b38835d25e533394b31a4628835d25e533394b3254268835d25e54a4cce52cc8480020d749794cce52ccab7001d25e533394b30580f70022a835d25e5332cc3d70020d749794cce52106970020d74979394b30f4267835d25e533394c12cc4880020d749793bce52cc2670020d749794cce52cc0670020d749794ccb30f43a783605749794cce52cc6980020d74933394b3098167000008a9d25e53335cb36
  | 7, 6 => 0x20d749794cce52cc2470020d749794cd2f394b378d60d749795b533394b38002378c5d25e533394b378e60d749c55e533394b380020d749794ccd72cc3d7001d25e533394b303c0c7835d26ed795b533394b38835d25e5334851a394b38835d25e533394b30f4268835d25e5333bce52cc2680020d749794cce5354b370020d749794cd24394b3700235835d25e533394b37835d25e533484e52cc778835d25e533394d22cca38835d25e533394b32101080020d749794cd01394b370020d5e533468e52cc1070020d749bb5e533394b3700000836025e533394b36835d25e533394d72cc6980020d5e533394b31dc107835d25e56b58133394b388c60d831d25e533394b380020d749b64cce5338b37835f1749794cd1a394b380020d7497957133394b37835db749794cce52cc698835f1749794cce52cc77800211835d25e533394b370020d5e56d4cce52cc107
  | 7, 7 => 0x835d25e5724cce52cc9580020d74979468e5304b3700000899d25e533394b36001d25e533394b32540f7835d26d9794cce52cca38835f1749794cce52cc698000008c5d25e525394b360020d74979394c12cc7770020d749794cce52cc5d78de0d749794cce52cc1080020d749795ad33394b370020d831d25e4e52cc267835d2699794cce5348b380020d749794ccb30f43870020d749724cce52cc1670000074933394b30580f6835d2715794cce52cc95800231749794cce52cc0f700239749794cce52cc0f70020d749364cce52cc167001d26d9794cce52cc0f70020d5e533394d22cc95783605749794cce535cb380020d749794cce52cc1a70020d749794cce9394b37835d25e533404e52cc778835d272d794cd1a394b380020d749794cce52cc8170020d749cf5e533394b37835d272d794cce52cc778835d25e533394ce2cc268835d25e55c4cd1a394b38
  | 7, 8 => 0x835d25e56d4cce5304b38835d272d794cce52cc6980020d749795b5333944e70020d749795c8e52cc2670022a835794cce52cc1070000074979394b30980f600239835794cce52cc957835d2715794cce52cc3d800000835794ccb30f41068aa0d749794cce52ccab8835d25e56b4cd1a394b38835d25e533468e52cc0f8835d25e56b56533394b380020d749794cce5304b37835d25e56b4cce52cc7780020d749794ccd2304b370020d7c5d25e5332cc3d7835d25e533394b31dc0f8835d25e533484e52cc6980020d749c55e4e52cc2670020d7f9d25e533394b37001d25e533394b303c08700000835d25e520394b36835d25e56b4cce52cc108835d25e533394b30400f8835d25e56d5ad33394b380020d5e533394b31a4107835d25e56d4cce52cc0f80020d74933394b328c167835d25e56b59933394b388360c749794cce52cc3d88de0d749794cce52cc778
  | 7, 9 => 0x835d25e533494e52cc1080020d7b5d25e533394b37835d25e56d4cd25394b388de0d749794cce52cc6980020d749a64cce5348b370020d749794cd20394b37835d25e533394b328c3d80020d749794cce525477783605749794cce52cc848001d25e533394ce2cc0f70020d749ac5e533394b370020d749794ccb30f43c70020d749cb5e5332cc3d70020d749794cce6394b378c60d749795d933394b38835d25e533468e5304b380020d74979394b328c2670020d749794cd1a3944e78aa0d749794cce52cc84800231749794cd25394b37835d25e533394c12cc7780020d749794ccb32103d70020d751d24cce52cc167835d25e5724cce52cc3d8835e9749794cce5338b38001d25e533394b30f40f78360c749794cce52cc2688aa0d749794cd21394b380020d74933468e52cc847835d25e533394c12cc1080020d749794cd212cc3d70020d749794cce5138107
  | 7, 10 => 0x1d25e533394b303c097835d25e533394d72cc8480020d749795ad332cc3d7835d25e533394b328c2680020d749794ccb30f40f700000835d25e533394a268de0d815d25e533394b38835d25e533484e535cb388720d749794cce52cc848835d25e533394b31dc168835d25e5544cce52cc9580020d5e533394d72cc107835d25e5334951a394b380022f749794cd21394b37835d25e533394b31a45d800237835d25e5332cc3d7835d2629794cce52cc7788aa0d749794cd2f394b38835d25e5724cce52cc268835d25e56b4cce52cc698835d25e533494e52cc7780020d749794cce5348b37001d25e533394b30980f700213835d25e533394b37835d25e533394b31a40f8835d25e533394b3058108835f1749794cce535cb380020d749794cce52cc467835d25e533394ce2cca380020d749825e5332cc3d787a0d749794cce52cc9580020d749794cd31394b37
  | 7, 11 => 0x835d25e53c4cce52cc3d8835f5749794cd1a394b388c60d749795b533394b38835d26d9794cce52cc108835d25e533494e52cc69883605749794cce5304b380020d815d25e5333944e70022c835d25e533394b370020d74979394b30981f70020d7499a5e533394b3700000835d24cce52cc1660020d749d15e533394b378aa0d749794cce5304b3800231835d25e533394b370022a835d25e5333944e70020d765d25e5332cc3d70020d749794ccc12cc3d70020c749794cce52cc0f700000835d25e5331383d600231835d25d933394b3700000835f15e533348b360020d7497959d33394b37002398c5d25e533394b370020d749794cce52f0b37000007e5d25e533394b3683605749794cce52cc0f8835d25e533468e5348b380020d749794cce52cc0c7835d25e533394c12cc5f8835d25e533394c12cc698835d25e533394d22cc7780020d749794cce52cc037
  | 7, 12 => 0x8aa0d749794cce52cc1680020f835d24cce52cc167835d2715794cce52cca3800237749794cce52cca378b20d749794cd1a394b38835d25e533394d22cc6980020d749794ccb30f4167835d25e533434e52cc8480020d749794cce5330b370020d5e533394b32101070020d74933468e52cc1670020d749794cd252cc3d78c60d749794cd1a394b388e60d749794cd1a394b38835d25e56b4cce535cb380020d749794cce52cc0870020d74933394b31dc1670020d749794cce52cc4470020d5e533484e52cc1078c60d749794cce52cc7788e60d749794cce52cc778835f1749794cce52cc848835d26d9794cce52cc778835d2669795b533394b38001d2715794cce52cc0f70020d74933394b3058107835d25e533394b31a41680020d7496d4cce52cc167000008e5cb5e533394b360020e835d25e533394b378c60d749794cce52cc1088360c749794cce52cca38
  | 7, 13 => 0x223835d25e533394b37835d25e533394b30f4108835d25e56d4cce52cc3d800237835794cce52cc1070020d74979394b31dc2670020d749794cce5338b370020d749794cce52cc1c78de0d7c5d25e533394b380020d74979394b30981070020d749795b4e52cc2678aa0d749794cce5348b380020d749794cce52cc6e789a0d749794cce5338b380020d74979394b3098257835d272d794cce52cc8480020d749794cce52cc3d78c60d749794cce5384b380020d749794ccef394b370020d749794ccd22cc3d70000089dd25e533394b36835e1749794cce52cc84800213835d25e5332cc3d7835d25e533394d7304b380020d749794cce535c4e783605749794cce52cc1680020d749794cd19394b37835d25e533468e52cc95800000835d25e4e52cc26683605749794cd25394b380020d72d794cce52cc1070020d831794cce52cc957835d25e533484e52cc848
  | 7, 14 => 0x239835d25e5332cc3d7835d25e533394b32100f80020d749b65e5332cc3d70020d749794cce52cc357835d25e56b4cd21394b38835d25e533394ce2cc7780020d749b64cd1a394b37835d25e55f4cce5338b38835d25e533484e52cc0f80020d749794cce52cc267835d25e533394d72cc1680021b835d25e533394b3700234835d25e533394b37000008ddd25c933394b360020d5e56b4cce52cc1070020d74933394b31a4167835d25e533394ce2cc108835d25e533468e52cc3d80020d5e533394b30400f78c60d749794cce52cc698835d25e533394b31dc6e88e60d749794cce52cc698835d25e533394b31dc3d80020d749794cce52cc307835d26d9794cce52cc6980020d749794cce52cc3170020d749794cce52cca270020d7497958933394b378de0d749794cd21394b3800000836055e521394b36835f1749794cce52cc0f80020d74979468e52cc267
  | 7, 15 => 0x20d749795ace5304b370020d749794cce52cc7070020d74979394b31a4267835d25e533394c12cc8480020d759d25e4e52cc2670020d815794cd21394b378aa0d749794cce52cc958835d25e533468e52cc268835d25e533484e5304b3889e0d749794cce5348b380020d749794cd213944e70020d749794ccb32543d70020d815d24cce52cc167835d25e533394b31dc26886e0d749794cce52cc7780020d749794cce52cc097835d25e5644cce5348b380020d5e533394c12cc10783605749b65e533394b38835d25e533394d7348b38835d272d795ad33394b3800000835794cce5138106835d25e533394b30981080022a835d24cce52cc167000007a9d25e533394b36835d25e56d4cce52cc26800000835d24ccb30f41660020d749794cd12394b37835f1749794cce5304b38835d25e56b4cce52cc8480020d7c5d25e5333944e700231835d25e5332cc3d7
  | 7, 16 => 0x239749795c933394b3700237835d25e5333944e78360c749794cce52cc7780020d74933394d72cc167835d25e533494e52cc8480020d815d25e4e52cc267835d25e533484e52cc1680022f835d25e533394b37835d25e533394b31dc70800000835d25e5333949060020d749cd5e533394b37835d26d9794cce535cb38835d25e56b4cce52cc0f8001d25e533394b303c07700237835d24cce52cc847835d25e533394ce2cc698835d25e53349521394b380022a749794cce535cb370020d5e533394b30581070022a835d25e4e52cc26700000835d25e4b30f42660020d5e533494e52cc1070020d5e533398e52cc107835f1749794cce52cc16800000835d25e5333949e68de0d749795ad33394b38835d25e533394b31a43d80020d749794cce5254847835d25e56b4cce52cc818835d272d794cce5304b38835f1749794cd25394b380020d749cb5e5333944e7
  | 7, 17 => 0x835d25e5724cce52cc1080020d749794cce52cc5970020d74979394b3098227001d25e533394b30400f7835df749794cce52cc7780020d749795b933394b37001d25e56d4cce52cc0f70020d749794cce52cc93700000835f55e533394b36835d25e533394d22cc84883605749794cce5338b38835d2715794cce52cc77800239749794cce52cca37835d25e56b4cce5304b380020d749794ccb30f431700000835d26d933338b36835d25e533394c12cc0f80020d749795ad333944e70020d749794cce51380f7835d25e533394b31a4268835d272d794cce52cc168835d2715794cce52cc1088aa0d749794cce5338b38835d25e533394d72cc95800000749794cce52cc0f6835d6749794cce52cc2680020d749794ccce2cc3d783605749794cce52cc3d80020d5e533394d22cc1070020d749794d933394b370020d5e56d4cce5348b378de0d749794cce5304b38
  | 7, 18 => 0x8de0d749794cce5348b380020d749794cce52ecb37835d26d9794cd21394b38835d25e533468e52cca38835d25e56b4cce52cc1688360c749794cce52cc6980000083533394b3058106835d25e533394b30580f800231835794cce52cc1070020d7d5794cd1a394b37835d25e56b4cd25394b38835d25e533394d72cc3d8835d25e533394b31dc7380020d6d9794cce52cc1070020d7c5d24cce52cc16700000835d27151a394b36835d25e533394b328c1088c60d7c5d25e533394b380020d749794cce52cc007835d25e56d4cce52cca380020d749794cce53044e70020d749794cce52cc4870020d74979394d72cc267001d25e533468e52cc0f70020d749794ccb30f4357835d25e5724cce52cc7788aa0d749794cce52cc268001d25e533394b31dc0f78c60d749794cce52ccae80020d749794ccb30f426700000835d25e533354b360020d7497f5e4e52cc267
  | 7, 19 => 0x1d25e533394b31a40f70020d749c54cd1a394b370020d7497955133394b3700000835d26c933394b360020d7c5d25e4e52cc267835d25e533394d72cc2680020d749794cce52cc9e7835d25e533394c12cc1680020d749975e533394b370020d749794cce51381670021e835d25e533394b370020d749cb4cce52cc167835d2715794cce52cc6988aa0d831d25e533394b38835d25e533494e5304b380020d749795d933394b37835d25e56b4cce5348b38835d25fd794cce52cc2680020d749794cd253944e7835d25e533394c12f8b380020d831d25e5332cc3d7835d25e533394d22cc0f8835d272db65e533394b380020d74933394b32101670020d5e533394b32541070020d749794d533394b370020e835794cce52cc1078c60d749794cce52cc8488e60d749794cce52cc848835d25e533394d7338b380020d74933484e52cc1678c60d749794cd21394b38
  | 7, 20 => 0x749aa5e533394b360020d749794cce538cb37835d26d9794cce52cc0f8835d25e533484e52cc3d8835d25e533494e52cc1680022a749794cce52cc0f7835f1749794cce5338b3800211835d25e4e52cc2670020d74979394b32102670020d749b75e533394b370020d749795c9332cc3d700000749794ccb30f40f60020d749333a4e52cc1670020d749794cce52cc2c70020d749794cce52cc1f70020d5e533394b30f41070020d749794f133394b370020d749724cd1a394b370020d74979484e52cc2670020d815794cce5348b370020d7497958133394b378c60d749cf5e533394b38835d2651794cce5304b38835d25e533394d2304b388aa0d749c55e533394b380020d749794cce52cc907002378a9d25e533394b370020d749794cce53484e70000083579394b30981060020d749c55e5332cc3d78aa0d749cd5e533394b38835d25e5724cce52cc698
  | 7, 21 => 0x239835d25e5333944e7835d25e533394b31a4658835d26d9794cce5304b3800000835d25d933394b3683605749794cce52cca380020d749b65e5333944e7835d25e533394d22cc168835d25e5624cd21394b38835d25e56b4cce52cc95800226835d25e533394b37835d25e533394b32540f8835f1749794cce52cc2680020d749794cce5344b37835d25e533394c12f0b38835d25e533494e5348b38835d272d794cce52cc3d800000835d269933394b368360c749794cce535cb38835d25e533484e5338b380020d749794cce52cc0770020d749794ccb328c3d70020d7497952933394b3783605749795c933394b380020d7496b4cce52cc16700205749794cce52cc0f7835d25e533394b32103d80020d74933394b30580f70020d749cb5e4e52cc2678de0d749794cce52cc9580020d5e533394ce2cc1078e60d749795ad33394b380020d749794cd32394b37
  | 7, 22 => 0x20d749794cd1a394b37835d26d9794cd25394b38835d25e533394b30f40f80020d7497956533394b370022a749794cd25394b370020d749794ccc12cc6970020d7497957d33394b37835d272d794cce52cc2680020d749795ace52cc2670020d74979394b30980f7835d25e533394c12cc9580020d749795b533394b378de0d749794cce52cc3d88460d749794cce52cc268835d25e533394b321026800217835d25e533394b370020d749794ccfc394c17835d2609794cce52cc3d8835d2715794cce535cb38835d25e533484e52cc26800237835d25e4e52cc2670020d74933394c12cc167000008b1d25e533394b3600000835d24cce51381660020d749794cce52ccb278c60d749794cce5304b38835d272d794cce5338b388e60d749794cce5304b380020d74979394b309824700231835d25e5333944e70020d749794cce52cc5670020d5e533394b3098107
  | 7, 23 => 0x835d25e533468e52cc1080020d74979394c12cc267835d25e56b4cce5338b3800000835cd5e533394b3600000835d25e4e5138266835d25e533394ce2cc0f8835d25e533394b31dc108835d25e56d4cce52cc7780020d749794cd17394b378c60d749794cce52cc1688e60d749794cce52cc1680020f835d25e533394b370020d74933494e52cc167835d261d794cce52cc6980022c749794cd1a394b37
  | 8, 0 => 0x835d25e533394b328de0d749795c933394b37001d25e533394b303da0d749c55e533394b378360c749794cce52cde0d749794cce52cc267835d25e533394ce2cde0d749794cce52cc3d70020d74979394b3099a0d749794cce52cc9570020d74933394b3059a31835d25e533394b378e60d749794cce52cde0d749b65e533394b37835d25e533394d22cde0d749794cce52cc167835d25e533494e52cde0d749794cce5304b370020d749794cce5139a0d749795ad33394b37835d25e533394b303de37835d25e533394b37835d272d794cce52cde0d749794cce52cc847835d25e533484e52cdc00835794cce52cc106835f1749794cce52cde0d749794cce535cb3783605749794cce52cde2a835d25e533394b370020d749794ccb30f5a0d749794cce52cc697
  | 8, 1 => 0x20d749794cd1a394b37835d25e533394b31dde0d749794cce52cc107835d25e56d4cce52cdc00835d25e533394b36
  | 9, 0 => 0x835d25e533394b36
  | _, _ => 0
def stateHash : Nat → Nat → Nat
  | 3, 0 => 0xbb982abeb44ba269890c95b083e477557ed856906d473513679e44da3d742fef32ccbc38319264ca30c41a53
  | 4, 0 => 0xaed9a45cabd81853ab8f21f9aad670f7aa2cca96a7eda985a551078ba42497e9a3a3c68da328a7b0a177645e9ca322ea9c351a0b98e7f16b98cf896a930ceff48a8509e482547fc580c1883080aa82517dba6428799e0492799ba3177798696971368175710f04a07085fdef6efe4a816ae492e5640a84f45ecad7bb5e2eef7c5cf7bc1e5ab9ed855641e0fd54574d204f653ee1461d827645e6997145c45c3742720ec4401b6bfe3a019d1437d726582b2277962354babc2298d4a3221546831c324b52179aa06d16fbde2116e6c5c016bf22b515f15713125a37a2122e19a511b3a5380de335120dc9b4190cd032d30b49e35c098ed911039e0611008b6179
  | 4, 1 => 0xfe9d4674fe9929acfcb3a962f7934c0cf17610a1ee4f4ea2edc91d17ed9c5bdde9521cace8204e6de625a940deb96102dcd5bcedd515daefd3d4092ecf9240eecec1ca19c95f9f8dc69999e9c4692345c2b7df7bbd8355a6b8465b35b4116e3b
  | 5, 0 => 0x20836ea3202c47bf1fc396d71f1982e51f103c5c1ec83f4f1ea388b41e63c0951de7d4ce1dccce551dca1bbb1d56c8091cdf8d651c5f0df81be4dfed1ba10a971a12258b19d9397819d7cccc188ba299184c1a1f182b6a371811029e17e88bb617a4cc9116ab0a3f15de2e86155e4de9146fb1f8130b817111f0ebe811dcc701117139cb10b947ff10544d7c10200c260efbab580ea653b60e6186d80e4d836e0e11c5ce0dec40670d88e3df0d6c8fc60caef9f30c2dcde70b1bbe630ac37f430ab098e7095f289609157a3708f52d55088bb5a106d3103d05678f08039abe87037f3d38035e5eff02acccec021cd4c0021a9f64019af09b00aee2ed0051fafd
  | 5, 1 => 0x3e2ecc113dfa44f53dc07e983b6d324e3b5bc8e53b3d986c3b1e19693b00519a3a9b71303a385eab3938a95038dbbf4f387422d4374105373735880e35bd639f3574e3423573c21535335f46350f1ba034f5222b34d0e149345bcba033b24d7c33281dcb31c88959318a6762315dbc7431284a2330bcb82c305ea223302bee353028a86a2f97b7f92f58d7942ed951632ebf08212e0452ad2df9e3ac2df067b92dc38a2e2d84d2a82d71bddc2d4960262d2be91e2ca3f9592be9298d2b51da8a2b3566ac2a626bf129af9ba628e9f6b3286ce6c62815bdcd27f65bc527a61da327979b8a26f7d1472688e5932607d9162357195522ef4795228d5a6420bc9dd0
  | 5, 2 => 0x58f263d158a767a2588374d4585d51b45767f31957341fe15683bcb5563cad3756378b4c5592eba154b81f6954629a46542ecf015407305353c731985355c653527c823f527715b8508318ab5060094a503399f9501395f84f3a08b94f0990034ef8f3ba4ea9d2e34e2222e64e1447c14da96ce44d8e9e924d7ed4bd4d4ba1034bef8c5f4b13340c4b12e96d4b0ef5904a416263496bd5e64956d488493ab6cd4884b86648481a1146f50a8746e8bc53464f421e46362c274563590e456348da454b88154542af54451ed2de44a6a19d4490458e442f506f439855a8436d141d4361ba0942de09e7425bafdf415821fd411d6e3640676a713eeeed8c3ee48c60
  | 5, 3 => 0x79ed34c079409ce977fd23a57780677476b35ab375504116754c3f237537d91575313a41748fc03a746e265a73e177ca733b564372fd96f270737c5c6f753f9f6eebde096ebb31cf6dfaef496c40ece56be250b06b109d9069a301ef698d8adf68da625a68d61f1768c2f75f689b7a8a681c6c5f67a764a766945d206661e8cb66420e346563b117653c2571653b44916526913c64e6ba8a64232385642186e56317ed8e6303f76262c00fce61b63ead60ed972c5fa640355f68078e5ed27c6c5ecb99065e309d825e0d88005dc175365da31ef35d792e335d6aa9945cdcccfb5c6df4125c39a1c45bf30bd15bcd4d1b5ad1a6e95a9dafe25a159c4159655c2d
  | 5, 4 => 0x981c55a897fc2e2a977a771b96d237a89695f7c7966e22cc95bd217c94b976ad944a8bda941d30fc93c87e1792407a3d921e43bf91654652901bf8888f1255aa8e9ba8d28e9b8d3d8e60e1928c8e955f8c00b49d8b6e15438b3e5fbb8b17c3258b0ae8328b04ff698a7a37678a35497389db14c589abb0808817251c87b0eb748799e8888756cb808754b65e873a4331860a73ce854f3cc1853ac1d9848dd79c846645b483a3757082dcb4f68281b7fd82691659820a97f180770146804505098037029e8000e20a7ea486867e071b3c7d9e18877d6974dc7ccaeeb37c959bd77c790b5a7c6c04cc7c00af387bedb51a7b2f82fa7a7ee1077a7658867a200d60
  | 5, 5 => 0xbcd28dc1bcaf7576bb42ffe0bb3d47d1b9934a67b94b4881b91aa468b77278dcb6f76611b6e5f1dfb685b443b6409495b59a2c43b55e4dd8b4e68127b3fb3b28b3e54d70b3d5aa41b32e5572b23c234eb1d66e01b18fc6c7b0d81071b0bea4a9b08936d6b0413090afff2903afea00f8afe66fa5aed9022cae8863a6add19419ac2f582eab3cb2c3aa5fbe14a8b12c12a7d8eeb3a5cd6a19a5b90651a509f427a49cfb40a3e040eba3953b52a3907fbea34e9767a0f9a832a003d4699fc89e569f16c10d9efee9019ee7e4709ec8c0e09e4e96d89e2cd0db9d3376c79d1a5eec9d11fe089c9b6d1f9c9af63a9b871c4b9b38412b99d0d8e598db102b98d559c7
  | 5, 6 => 0xe08668addff6d9e9dfcc82d6df764e26ddcdf32ddd7b2557dd45708ddcc4bb5ddc90a69bdbef8541db5b708edab3b267da8e10bcda51a820da4cd576da144657d8b09478d8652bf4d76bcec4d5ec968dd56ee536d4d4608cd4a4c618d41d2440d38d6d19d0e3407bd0db6352d051e177d051b7f5cf274c51cea70a05ce657034ce2235eccdd8b55ccd39eadecc890e5acc1f14aacbb01ff3cba43ea1cb6e472ecb568635cace141ecaa69749c9d8e177c9b91ca0c98b5154c8e280fec814937ac790595ec76db1a3c7180d7ac6ad9f46c5c02940c526ab54c50c6705c3be2b5bc364251bc2ad16cac212f24ac1ade1a4bea2d064be18e9f7be08a66bbce2ca7c
  | 5, 7 => 0xffc4c49affa0df84ff6e45aaff3d110afddbecccfda00fcffd7a3b24fd6b5070fca5c126fbd708c0fb96bc67fb189bf2fb143d77fac9595ffaaa7170fa926da7f8f9de0df8b7f3f2f83196e6f8143041f7f6eaa3f7a77315f6c445d8f6955e1af5f8f077f55cb219f4c3c25bf43a3b47f402f018f3959353f2315a8af16492e9f108d26ef09a4b66ef790545eeccfb7aee7faa88ee2fefa5edba91dcedb64f19ec9de841ec35444bead75ec6ea9b1040e988902de96ec923e9698d1ee95c5986e8da398ee8810e41e8736c7ce761199fe5d98cd3e588569fe48db4efe40f562be2250b9fe1d11cf3e1a86779e0983bae
  | 6, 0 => 0x9191cd40911dc9c08f45c5708d0fe2808c5956e08a26f8f087621c108156e5f07e15d9507d64ba407cb047707905e29078ed0c80761a3cf0743d0f8073f55640722d284070f1a54070706a206b373ec0691cbe6066954fe0656b4f205a0eefa056cd55d052adfe60518c42f04f70cae04f22bea04f1abf0048625710458fe4c044729d3041ca34e0403fc8103e6e12703d39b5f03d09a1703bcbc41038b30db0339e5ff032df7510327e35d0320cc3c02eca7fe02d4d01102c503ad02a14e4902a0d3800286909b02814ba40264e90a0226ab110211d5be01d20854019c4e8d016b7ac20160482b015cd6c500e099b200c32ba6007cef580077674400054adb
  | 6, 1 => 0x1737d91f17295bb51717f93f170fd7ab16710ffc165cf70715e68cbf15c7c15515bc5b9d159d8635155b6f1b14ce21a414626300143b40ee141216fc1381fb2a137185b71350105d130998bf12dba96312a3e25d1259443712220bae11e473b211de6afc11a4e43e1197ede4110970471097cc64104412ce102c3fb71010587a0fe19c5c0fc2fe740f3d67180f255a290ecff53a0ec8c9fe0e8c2fe40e1447a00e047fb70e03e57a0dcd4f9a0da527730da1e3310d9105a40d822b070d8166ea0d17c8240d08f77d0cff72bc0cfe75040cf31f980b24dd310ab03b970a5613690a2f0ae50a23421909fdef8809fa9abe099039e8097b1a7c096b0ed2093876ce
  | 6, 2 => 0x23cf1349239f7caa2375eb73234d0dbb22ba1c9422b791c9228353be22799114226ee538225de7bf2256228f223637a8221aaee521f2027f219e92e12140ddde20f07c6520ea595c20a2b296209e228f2090d7db208b0b89207212a820212f3d1fd954e61fb34b3d1fa9136b1eb6bffc1ea925bf1e4770fe1e1f96351e1801b81e141f1d1db0362a1d483cce1d24ba1a1d0db0111ce689f81c5f885e1c40ce4f1be402cd1be311dc1bacb2661b072ced1af733371af5c3841ab8937c1a933f5f1a8403da19f32fed19d2a3d219af7c5119ab937d197edae6195ff1e7191cf45c190c5bf918c7bcde1872241c1838e720182250d317a95ef8176301da17482295
  | 6, 3 => 0x2e71b8c52e3c474b2e2afd7b2df7cabc2dedb7a12d7aaf942d79ceb42d5394a92ce3b8062c9954b72c65d3a92c4c52ff2c306e882c103c4d2bf46a5c2bc587432b79616e2b68216a2b1c95c129f1646329ee4eb829bbe9e729a1ab792980959b297966aa295cb58929550244294d629929319030291c3a7828afdc832833113e2802c4592801e60727ea53a227bd888d27a1122b2784959527691619274faa662730388e2706edab26fb9dc326e3995a26d4ca9326c49bc626b6c16326b412d425f1432625e1a91625c1ce7f25865996255bb8042510241524ff982724f100e724d10b0024a5767f248168542476478024036df623fc988d23eea4b423e85963
  | 6, 4 => 0x38e29f2c38c7035538a219f238a1014138a067a738922be83884a7c838614c8937ff4b32379a93423775762b373d2d41373a34b5372ba97a36e8eba436cc886b36c7696e3683f8e835e25a4035c8eb4a35416791351bf31e34c20eac34b82ef0347c6b083404f0d233edbce533c8c9a03322aba9328fcaf33254b0b13253f2a23246c2d3321feb5131fb3b4c31e642f831e2835131b0cfc031941d6b317f1e3f317ce22f317a9f463161652c31524084313b1c9a313a997730e5d95630c1880d30b494cc309db3f1308bf1db3064998a3063c6d33034ff613002aa992fd1b8d42fcae5172fa3b10d2f9bcad72f616fe32f33d7b22f112bb82ecac6282e809857
  | 6, 5 => 0x4424f668440d97e743b022f142ca387642a3096242984a3a42605dae425c20214255415741fe241041eb97be4153463b413d112f4111c82940e5961440ce1b194058df3640540d2240248bcb3f8f704b3f75ffd03f7243763f609a813f240e253ec242563e821a323e25580d3de4570c3dd7bc4a3dc767453dc5f59a3d985b783cf6fbda3ca8825f3ca3a8143c0e8fe03c0430373bdbf8b63bb845fa3b96d0a03b78870b3b5d5fb73b542e083b2a6fdf3b0fa9ed3af77e033aeb4be93aea85b83ad84cb83ac319a33a9d6e1a3a6bfcf33a37aa813a28f4983a202f043a14cd883a0b6e9e39deae2739a3cbfe399fcdab395a886f39071eef39060eda3902cf29
  | 6, 6 => 0x4de7acdd4dca2f3b4db0bb4d4d9c7c234d0c970b4ceb4d7e4ce2b46c4cdbcc074c9f51664c93af664c85b62c4c84a4cb4c51d3214c3a186d4c2798c84c1932a34bbb3c494ba1f91e4b23817a4a8267a64a7cf7eb4a5291f44a42b9e24a1196ad4a0e57624952243e4939ded048eba693489665894882e6984866f3ad4861d80f485d3c0b48487471481f919647e4a8a747ce4a6947b021e247987992478cb0e0476d10b247599226472876c9469c62da4681223646727839462eb32a461dcc9346116fa445cc6db7456430e84542b2054508008d44c55bd544a4eb7044a4c047448bc0794481cf1d447fc6e044683f2b445f3857445dd8304431c295442ccf1c
  | 6, 7 => 0x58c929aa58c5df3a58c086f858898eb4581c944b57eba3bd57da0f5257be701a57b875be5774414b5731bb7d56fef60856dea83156ade106569f6bb5569f55cb569edac7569938815693d8a2564c427f56267718560274d955f9836555e0379d55b06daf55aa4a9555782f8e5530756a5514da7554f55cff54e2389d54d62c5754ce471154c2a3fb54ba99bb5463d44f542592bc54125ef653a75a84534fcb96534a22a95347d8285343898c53115bcc53024aef52cd213a52a3eccd52881384523ef9dc52110c1751f8a8e551b6e7195184c0aa51356ae650547df950322ea74ffd8e984ffb009b4fc1dd4f4fb366654f7955a14f47a8424e36380c4e21a80e
  | 6, 8 => 0x649367a464280f5663bb86df6398a58f637aa18b6374093663369ddf63049af163028c1062f9316f62d1522a628b695561e150ae61da2cf461d05f5861bbdb23617586fc60c2bff7609d0e64609aeae56019361b6000264c5fe8331d5f7e2c565f6b37ed5f5e955f5f5730f55f3e88a55ef445a45ef37f995edc7a425e9067d25e8665645e61b2975dc588315dbb5f1c5dabef535d21162d5d0e656d5d00f8835cdeb4cb5cc78c085cbf77a65caf5eaf5c8e35775c6931b55c457d825bcde43b5b77ccde5b6ed4b95b477e5a5b26e5415ad4b0395acc7d0e5ab49da45a7039215a45d1195a4163845a18dba65a01b22c591665a45908cfa258f0f87f58ef0874
  | 6, 9 => 0x73b428df738fc522732be1c3728ff1be726944a9725d8e7a7209458f7202062371763623716ab64c715d7e3e70f05c8170adb3f070a374a9704d32ea6ff736a96ff6e2256fec5ad36fa5724f6f9c625a6f911e796f73b8e76f6e5a546f5bea4b6f4d635c6e8c1a966d945b6a6cb0bd4f6c95b4df6c7d72296c05b3056bd3c5756bc115d46b9362bc6b80dc426b7ec3046b72d24f6af9d4a26af55f076ae3c8296ad43eb76a703f1169f2e2f669e5ad2669e529ef6965de336953edc16948166468fe7a0868dbf7e268c2ca2368c0acda68a13e3d67a6ae436798772066ed8cec664af62d6634fcfc65c395e6651b3395651817da650d90cb64e89c2464be63ae
  | 6, 10 => 0x820f835e82054c0f81e3b31581a4c6bb8141e47a807dc22f807231dd80524d3b803121627fc1fbbe7f90a83b7f6830967f43b54a7f3c12a77f3b10b37f0620ec7ecadd757ec43e667e149cbf7e0ffe9a7dc54e187d9cd7d17d144cf57ce1e2e17cb91fca7cab7e907ca394307bff85ef7bc27ef27b5c97007b31108b7adec19f7ad303997ab6e6837a74e2b67a5555d07a01457979b1912f79b12275798b58be797b105a78fa9e4278f5939b78dc555c78b52bd678a207ac787fbab3787aa840779cede7778e6885778d97e87774d90d7720a01276a7ab15766dc28376101e3c75982a12758426dc757864477554ffee7533a0f374ee9bba7499858573e2451d
  | 6, 11 => 0x8e8edb818e849db18e8078ec8e162a788e1408a78e0a77cd8dcd24868d9f2c1d8d8f6fa38d53221e8d38ebd18ca89b718c9be5568c78624c8be7d55b8bbac9798bb5be178b9b28348b660b6d8b08477e8ab9cf478ab5a6af8a72d2958989e411896f64e088d2541288baa1e188a384c0889c2de288642ee787df8b8587917655875741b38740ab4e8727ef6787208c3586f06e4886c87de086b3b8ec86a0024386353493862e81a18626bac385b7de8285776a04855ec584855300f084f32e9684b6436a849451aa845e8b9284413e5e8416241b840bb8b28387cc0f8382fcca83172afa82c0c9b682bef17c827693cb8253fe2782264b0f821a2804821929af
  | 6, 12 => 0x9a279f1c9a0281fc99e1c186998b2a4b992db92398bf6c6d98a648dd98904218986fef919838430b97f0da8e97d77d55977429b59747cbaf973abee1971037ad96f933e496d1d21796a35814968bee5e9655075e95c9fde9958347d3957f46c694f3db6694e5d1f594d0081b94b81edd9465b836945d9ecd944e33619419378394082a5793a5aef39382ccf592bad39c92b7858f921cce8691fa0cbe91ceb17191cbe1d691c0af3391a518c791a38e549183a36d917775ae916f6a8b9169de8a915fb2589129a36590e61e1a90ccd1a29097a832906d7d41906d141f902f066f9022f2f490160b8b9013795f8fcb80f48f8fec168f5273cf8f130bf18ec92e2d
  | 6, 13 => 0xa53791e7a4e86cc3a4d2c2e7a4978afba4148751a40fd2efa4022567a3ece9d7a3e70379a395f4bda3805d25a3126f06a2cc9adfa2bfc18ba2aab4ada29c1613a2859be5a254a6b5a217d3f7a1b23a19a174b6b0a12b48caa123159fa12267c4a11bd157a112fed3a09d81efa089b59fa07592afa056f4b2a025c2c7a01b1049a00d69cd9fd6078e9fc60e359f84d15a9f4326d89f3e44679f30342d9f1407989f0b21c89ec77af59e732cdc9e688ec99e1ee5119e10d19d9e0bd0e69dd0edf19dbf248a9d9e8b699d9c29849d6d99329cff49059cbba0599c654c059c6524859c26931c9be467c69ba8f3169ba0cef89b2e01b09ad8c8e99a5767fe9a2a0529
  | 6, 14 => 0xb056241db02beba9b007c403aff804bbaff371a7afe7b117afaf699caf22bacaaf06b80eaef17915aec9b438aec2052baeb71a47ae977bc0adff6ad3ad87b167ad7bb3a6ad52f7a7ad2692c1ad2399acaca54bd5ac90b8f6ab759e3bab58e448ab4c0f44ab45d39aab30921aab054d29aaf4d27baa8f9175aa40d24daa0fa716a9eb3917a9e7433ca9cb5d45a9b2870da98c62f2a9670339a94de9ffa9303a46a924cb54a9209315a8420ddda81413afa7db6a79a7afbaafa797f72da76eb33aa73e1758a7326c9ba7075740a6ceb083a6c93aaba6a1104fa6813368a677196aa671e36fa656bedda654dedca631bf06a5f61a72a5af9712a56d3df8a565ea4b
  | 6, 15 => 0xbf3d1184bf1d1a3ebf1c657cbe951407be3e8ee0be0265bbbdf1a677bd5c22febd5ad9babceb72a3bcdcf18ebc8ea691bc63f59abc438363bc35d6e8bbca7a3abb0962d5bad4c464ba2f0d5bba0b1c8cb9db4e5fb941c349b935cd79b8d1e5ffb8c72eb1b8b55894b7f3754ab7b18d95b78cbb96b767cb2bb6fd8da7b6fa9665b6f454ccb6c74ff1b6591d3bb6162b50b5fb7df4b5f96f84b5e1fb90b5580abab4dc7264b4d7325fb40cb1aab3c2fba8b3c1fcf4b3a8abfeb38345e9b318b886b2e66096b2ae0a7eb29e8c31b24247e1b221f937b21b29c8b21a2c7fb1996cc7b178c1d5b15ea873b139438db12a47adb12520cfb0a71a52b09eb758b08573eb
  | 6, 16 => 0xcb9e3be9cb885881cb68b3fccb2fa97fcb1e912ecaf0c3b7ca067fa5c9e893c2c9d9f44ac9bde2f1c9ba3ab6c96f31aac9158246c8950f9fc86fc240c8488ffcc7f8b436c7f18e81c7bf8f10c7aa2453c76e242cc72cae5ac7067771c6c12f93c6ac33f4c6ab74aec6326c0dc5f080a7c5e3b4f2c5e00c61c5b404f0c59f0257c562a5dac52c6c34c4ee3366c4b01f0fc4ab807bc464b72ac41e1c68c404e646c3beaca8c3967274c3720590c352c79ac3021721c2be03f9c2ad6318c28be5d2c22d0ce2c1f9051cc1d9af1bc1a240dfc19c2945c16d39cbc0fb70dec0b1a652c0885cafc06f32d3c05979eec04e5f12c01f2acebff81ce4bfec9fbbbf6409c3
  | 6, 17 => 0xd82f1198d7c6c86fd793f9d4d75a7235d72eb747d6e267d0d6e14765d6d6a858d6d585f1d6a872d4d69342e0d664c40bd6461723d62aca8ad61e1f34d59f2d56d562b79fd4fbe1aad4d464d5d4bcef66d475e0ebd46e3a96d45a0a28d40d11e9d3cbce47d35f25bdd30ba590d30106a1d2b80ec2d284a44dd1fd886bd1c858a3d1c722a6d1a47cb2d0f489e0d0da094ad0d2c324d0ceb8bcd06e36b2d0375542cffc5685cfedf6cccfa47cf3cf76652bcf544b7fcf416cfccf0ce227ceb8a3b2ce8a3999ce8081b0ce5c4e08ce1a70bbcd9b2639cd81d786cd7e7a38cd7b3b52cd25300ccd1b14d5ccc2a69acc740b6bcc4964dbcc26ad62cbb737c3cba20243
  | 6, 18 => 0xe39267cfe3892478e3711aece36fb375e35933f5e3000a80e2f8446ce2bbbd16e28608bfe283d45fe276b094e2697b54e1e12572e1dbdc72e1a79c46e1980ca6e1899738e13e0580e0fc18d7e0c30925e0b11bfae06028d2e057ef41e041f861dfd76eb5dfd53beedeeb36f0dedf8bc0de98b852de8fa455de5df72ede34eb93ddd87fcfdd9ecafddd911d8bdd890f16dd5aa4c6dc9cc360dc8f21e9dc52546cdc123e09dc092f2fdc05d3c3dbf74888dbdf376ddbb24489dbacd0dcdb8cd5eedb07592fdade6e1cda7f8581da6a61bbda443c77da1ad529d9665b0dd94cc558d922d145d8eab1a6d8bdf4c5d8a6f990d870fbb3d84e8665d84be5cdd8343827
  | 6, 19 => 0xefd891bfefd0f0e0efbcd4f7efb00889ef754ba5eee36bf3eee29b72ee75466eee27446fee1aa510edf33d1eedf25c3eedef0ef2ede4fbf1eddd8f2cedd670b6ed96c440ed309b68ecfc45faecab776dec89dcfcec6d0c59ec505285ec2e3e92ec213689ec0c17f3ec0708efebf9e09feb933c4beb742839eb366c73eb0c3b17eae48409eac0e566eaaa7aa1ea9ffa3cea92fc0bea81e9d2ea433822ea252325e9a2c195e99432b4e992426fe981d2fde8ec8e53e86f8abfe8628ecae829c121e802d347e7de4535e791f5bee7489c01e7320d18e6ce36d3e6b50914e65a36a0e608a5dee581ca45e562e7cfe5530babe488595fe475cda9e40c06ffe3e2b053
  | 6, 20 => 0xfcb8101dfca75a68fc6316dffc0f0688fbd708c0fb68af4cfb518b5ffb042995fafc3186faed70affaea166bfac2ece5faa09fa2fa76403efa73bbebfa441a37fa288ca3fa0246a5f9ff647df9cdf0c5f9b2785ff96fa518f96b085ff9696599f9373c89f8c36f3af88fbab8f888e8e0f861c5dff85ab88cf7fcf06df7e19b06f7d09295f7ce46d9f7a69f9cf756a7faf6e1f333f68120b9f561ad69f4f56410f4f52b56f4eaf66cf462835af461a07bf3abf757f3a67e3bf3881596f330d903f322d8a4f2fecb5df2fa03b3f2e0daabf27a20e0f26b5ddcf22fef38f1e00137f1d91148f1b35e26f1622af2f0e7c719f065b2daf03065a5f027f00cf003a91f
  | 6, 21 => 0xffb66d13ff8ae871ff7f8f5aff741231ff3a1147ff129f32fe94a561fe700120fe333f9afdfefa18fdecec4afdd6368bfdd14700fdc576fffd672136fd31ce0afd2f6313fd2c770afd08b4fefd03c4adfcf0e5ea
  | 7, 0 => 0x14b2375a14b0c4af146dfcc813eff2a21362fa7c13513b4f134db68413187bc312b537ef12a18ea912911c17124ce18511eded411184ce9a11261e6a108d389f1081c6fb100e59600fb7291e0f48b5ec0f2448680e815fdc0e5a1e2e0e34d0cf0e0ed9b10da7c2e70d7a0fcf0cfe4fee0cb30aa00c6afa440c1a782c0addeeaf0abc543e0ab03b970aa731dd09fa095309a12c7808b226850873f93507c6a9f607ae1fd707aa42f90798f6de071b3f21063628ee05c3837705aa24fd05132071046b140403a35d590395d94c035dfc2a0327e35d02f47b3702e1c92f029f682e0292e04402888618024ee8790249f8c1012f6d87010ac4f500a3bc5a00938f6b
  | 7, 1 => 0x2968e4a7287fa47e281eae9527d2d1f427728ca4272e52122712f5302680147a24a5767f2439f1d02400c93d23eea4b423c4502723a3ecc223a270e623985ea5237f80f323542413234b3b71231d885922845b3c227ab9b2227990fd22501e5f212e160120be759b206ae6441f7b8d121f2f8be31eed1d761ecbbe501e9cab2d1e2a1a901d9f53431d91f5001d6ca7a11d62988e1d5b74b21d3f22fa1cab95541c0daa7f1bf7bff61b5e6d211b56bfcb1b1745581a91d40d1a728e0b1a62698f19aec8271984bc3319149f5c1870b8ca1860fdf4172c4290172b694e16ce456c16b5290316ae89291634087215ae8bb315a8fff11505862714db623014c4ee5e
  | 7, 2 => 0x40905f014062abe9403a5e0d400c50703fb28c083f7a54163e738ef73dff1f103d230cf93d108ec83c61a32c3c3222713bd542c63ba9babf3b827a383b5c954f3aa619803a8d8f753a2789463a0fb12539f87e8039c47b3a387241dd38129ede3765cbc93759a16637182ba536bd029f3676b51d356232133555046d3539a7093411cf6b3403b2013333e92a32b28bdd328eee9d3264f9ea321e7fff31ff312a315e061a30b166f72fcc5d562fcb9b9f2ecac6282eb6289e2d5229572d4bfb262cd352332c9722672c6f002a2c48308d2c46bee22c3ee34c2c1fb0cb2c190bca2bfaa8ba2bb3de2c2b862b142acf22902a4cbc6929dd680229936b2c2977fb58
  | 7, 3 => 0x56b71f0a569f55cb5693d8a256896bf2560baea955e0e281551ad82e550dad0754f0091e5417cba95417078153b38e7d5388efbd5277a5cc51e49a3151b6e7195183555850a9cf3f506594ad4fcc44234f95cbd64f94316e4f93f59d4f9131484f47d5b04e99a3f24e960cb74d7f52974d6d05b64d0463f34ce1b05f4cd0d6ee4cbcdbe84c84a4cb4c4ab7ee4b7e6b464b5f7e134ae32a814a80d81f4a7dc2c848afe7be481559b747c7b99347bf5f14474e5339474cb476471e3efa46d88ebc46b97d6845eef3ef45e61386457fbf50453cfcda447019ce44546ac24403015543c04f58431d4bc242cececd42947e2741927149413d26094111efac40a7be37
  | 7, 4 => 0x6e63c67f6dbf76636db025176bb493446b7b5b9c6afe0f5a6aed1f3669e9f4f8697a20d26943930b68440def6836628c681b311e67e6d61467e5d5f0674ee3b96712f13766bc030366171fe965ca661c65bd3af564c955b664b47ff664a4ef7b649392ed64773c6364631c6b6382d65863369d2e62c42fd262350c2562314f1c62108e6a61a8206b617dadb460cac17c60b90220609d0e645f971a325f7125c95f6b37ed5f07c5e15e5360485dcde3895dad8de25d128af25cc1b7845cbf77a65c53f3345c3c3ac55bc1fb725b96f7ca5aa64b755a70db745a4e816c59c8ac6159432fa259150af958f8273a588f8e3a582cc9ec57a0f20a578dbc7c5710d6cc
  | 7, 5 => 0x8720e18086d94c1c86a151df8640efde86008e1a8584d33c84f1f28684999525841bb78e8402fa6082b0664182573e478221d25381a34e67818ef19d80e6ba2880d4082080c4ff178041276a7fd841cf7e95fb4b7e8260917e7758527d655db77cb415817c03d30c7b9883d87b7a57477a6f5d927a60f76d7a06db1479a122cf7969d0d57888088d77d884af77c27f25775307f077174bbb76d86f1375f3befc7508cc207368aa657350849d7329eac472ee7a6672c0b65d723e75997227a3f7720b91177193ec2c717a4f6a716573fc715cd1a2715c2b11714c9c5270e5eac670dff73d706f9f427012a60b6fff59976fb975de6f802e8a6f7531746f652dac
  | 7, 6 => 0x9b4118e19b22606b9a6ebf039a6e643a9a413d8f9a3d1233998d69fa97571f819748326c96949104966b7272963883fd9618fa2395e3c69f95c00f2a9570bb8b9529b47695231b67951da83f94f3db6694ee543494a767f49492baf793ffda41933042ac921495bd91bf43e191968d8c912469e99061f1618ff6849c8fd9ea318fcd41c38f3fc07f8f1e4b378ef8fdd88ed5edec8eaa978c8e7f77908dc7fe668d93e2e28d1015f98cecbf088c739ecd8bdfa72e8b9b6c9c8b9737868b6a5a9c8b5b16448ab70a548a7bcc688a4dfe6a8a09c3d889f8d1408939fb018900fdd888a8686488620b21880c66dd87ae69b98784566c8757ab4f8754f347873ae1ea
  | 7, 7 => 0xb0d88737b0177bebaee4fa07ae78e62cada3a8e3ad3c6fd2ac92327bac827441abe49c9bab9815c5ab51bbe5ab446848ab22ae8baaf0cb7daab8cce1aa634ffda98d7fb7a91ac863a9019348a8dc5b16a8cf3e23a887e7ada7f7c05aa7bfada2a75d1400a7441ef2a671e36fa61db144a60383aaa57d62bba570a2f4a564cb95a5209103a4f7e5fca450c82ca3f9d106a2e9192aa2e7c236a2be0fa4a29cb92aa2639c6ba2461b7aa23e2a67a20e1cdea0f9aeb4a0a339fca01f44f29ffed2bc9feeb7139fad14529f99c8339ef1bae29ee334009ead80509e1b6b8e9e18a21c9dddb7799d8792829d5af1e09d57554c9d3838729c8ce1e49c82837a9bd2e653
  | 7, 8 => 0xc487561ec480f836c46fc9f0c459a306c40b25b7c3d68f07c3a6019ec3244705c2f38be6c2c2864bc2af5a7dc24c978fc1f1eae4c1881525c1490fb0c10f8ab3c1029866c0f5346fc06fb7b0bf9487f5bf763104bf538c6cbf4c5994bf031b1fbea7fe26be5336d1bdfe8f61bde303d5bd646882bcbd5b30bcb0c71abbd7346dbba9bb29bb4453b7ba692e42ba309646ba187cd9ba08d5d6b9900c0bb8d83150b8c22beeb850c0dbb83e0cd0b80f7b03b80714f5b7f8aaa7b7beede2b78b7eaeb7843348b7476818b6c637d3b6a5d4edb5580abab4ba5f10b3ef1385b3aef31ab31fca37b2dbb0fcb2bf2806b2a5a02fb1f4dccab1cac194b1a31a57b137e0de
  | 7, 9 => 0xdbf66aa1dbd0ac32db6f16d1daae83f2da878644d9c64b7fd963705cd82f0806d7d381ffd79c2750d793c3a8d7689ce3d6f05407d6cdc5a0d6232f43d5e404d7d5d1b544d596e944d5904e8dd585dc22d57ffb6dd54c3885d54781a0d416c17bd38b288bd3734fa1d35fe8c0d309a9a1d2c56f0fd1bd4238d18277ead0756010d020d48ccf9f8124cf615ca7cf5a39c0cf338495cf0ceabaceb8a3b2ceae07d6cdab8bd8cd2fe4adcd27abd2ccf0eb90ccbfa9b5cc97886fcba15ef9cb211e44cacf85d9ca94471fca249fbdca1be471c9f0b7e0c9e893c2c916bd91c8e456edc7bb4e34c7806141c75562dbc752ae29c613a084c60798a8c5b19e05c4e75b56
  | 7, 10 => 0xee3d40c3ee185f5bee0058a2edd670b6ed902943ed6d77ecec78a825ec2966f5ebf8754deb7d653eeb72f88eeb371432eae60f57ead66b5bea6ccf62ea28f22de9c0add9e93eae44e90f23dce8f229cfe8df5e27e8a955ebe747f988e725f074e71a4670e6d716c5e6a073b5e64ec42ee6479495e6454fa4e5d49e08e55e6c17e532df29e4c8e0f5e47f5872e442cd34e3ce9eb3e3b74587e32e0aebe306ffeae2fce8c6e2c36744e2972e6ce2697b54e256bea3e23aba35e226a750e178f8fce151a343e10475e4e0689f35e0250becdf8d7722df6ed6cfdee67c22decd38b5deb12eedde946700de8be18ede3a57ffdd9ecafddd6364badd4d5431dc241db9
  | 7, 11 => 0xff8f7af5ff079b30feb29c66fe94a561fe74ba7afe2d1fa7fdfdd231fd4a30c9fd2b5a92fcbfcb7bfc7b90e9fc30d78cfbc10a92fb103719f9ec6150f9ddd615f99fef4ff960c8fff93803aff8d7dc64f853365ef8012445f6fe521cf60c17bff5869b00f4f3f8bef49f80c6f4356506f3b68dd8f3ac76b4f3335a80f2067172f18def99f1221791f1182d23f05b3707f02173e5efb00889ef8e932fef614ec5ef145c0beef548d5eed02179eeb1ec26ee817b55ee596d49ee4e58eb
  | 8, 0 => 0xf9ddd615f84c2d51f553222ef49f80c6efa17d4ec51de0f9bed5b13ebea7fe26b9a1e78cb1be7e3fa2461b7a9a3d12339570bb8b91968d8c8782eb1a82b0664181a34e67815f13d5808f4afe715c2b116abdfa6268b2219f5d128af25c7faa3c5417078153918ac24e6626c94459b3f04107d8883e738ef73ba9babf389276062721ad531813c59814b0c4af1362fa7c0cefe9c9
  | 9, 0 => 0xefa17d4e
  | _, _ => 0
def cutHash : Nat → Nat → Nat
  | 3, 0 => 0xf771d8283b701fe5
  | 4, 0 => 0xf3959353f317f056f0c96bfaedba91dcecaae761ec7872ace7f65ebfe433a70fdcc4bb5dd61d1501d141138bd051b7f5cf3cfd96cda350edc7d1c201c78db0e6c364251bc034c5e8c01bef46b3a5c25bae8863a6acc325d0abfa401dab1492eea978d191a656ac99a3953b52a1559c1c9ec8c0e0954d4ae49395c4818b57ded48981190185a4f4ec8294c9027d45f33f7b47fbc273d9cd4472d7b9356fef7e8a66e1bc8d5db7863b54b81f6945faba9f456348da436d141d4034eee03dfa44f53938a9503735880e30436fa62dc38a2e2c16d75727ca52b82179034f13881c750de4aef20d8df7760c1f1ec708e195c308bc3f8904ece20001e7ecdd001f5eb5
  | 4, 1 => 0xf8354f0bf5c3c152f42cfa78f3decd1b
  | 5, 0 => 0x125f71ba124d73691219a34311a7fc0111a50d0d111975dd102c3fb7102b17ce101e3cce0fcbd80a0ec06d3f0e8d49d00e1ef8a60dc49a4a0db62a9d0d450e360d212f280c473f670c29053f0b9e274c0b9b59750b372c0b0adf03680a7b8d510a2d3ec409c819a40937213408bb49c308b39df208737903080d7dfe078b9e1e0761a3cf0726c79306d0d61e05e9dd7b05c8a87605c593bd05c214bf058806270526d84e0519f2c504f1abf004cd566b04bfb5ff04ae1dca0452df1203bcbc4103b058950393fa8403683d6b033d463602fdb7b402e8736f029cbc130286909b0268ecc20259b8070231153b0226ab1101d402be01290e86011d5ec800562eb8
  | 5, 1 => 0x2223981c220b7de22165cf3b210138ed20ab8fe520a2b2962037cf0d1f7f83af1f4fc3331f2c46911f0754a81ea963f01e73b6e91e6d6cc61e3447b81e2a1a901e1801b81e0789ee1de6308c1db43cec1d783cd91d4df6b21d483cce1c783cec1c07db9d1bb438d21b9a40ce1b59b4141b4d1d911b4b9b6e1b415b011a27d20419faa31519f2444f19de93cf19917bde197b9b3f191cf45c1912f3b218992517172cbba61695de871687aee216502d63162cda26161323cd1609297515f7c00c15f0fe4715bed06215aef0b5152cdfdc150fb34f150b87f81505862714c4cba6141898e413f397db13b3ef17139d85e61389e1cb1343c24912ed467112a7e321
  | 5, 2 => 0x2f5ea9f42f39d5c02f07d6352ecac6282e99af6b2e8e36fe2e1dd53c2dfcaf732da090042d80821b2d6b08172d4e1a082d292d722cffb9902ce3b8062cc235f22c6310772c5ade3a2c4c52ff2c3f6bbb2c201ab22c077edf2ba6eb882b7aa83e2b2af8e52a65679a2a5104a02a21db2429e7c1e629dcdc3d29aa4d01295d1444290a16a428ba6e03283fb63a2833113e2826af57282055a927d73aa6279907f7276333bf2762a23226f2a833266c806625c91593252177d1250ad08124f100e724ec2ad2245c280324349fa923f8d1dc23f686b923eea4b423b744e823668006234129cc2313ebe722f55c1c22d197eb22ceb16b22b640112236ab9a222e0423
  | 5, 3 => 0x3d46e2513cda06093cc5b38a3caac1ff3ca3a8143c74c96c3c50fa803c3c46fa3bfded923bf5ba843be3a2183bd6e0193bcb138b3b8964d83ace5eb53a3f2f6c3a31401b3a13d4ba39d1bc93395172dc392e3ac839060eda38f55ec63893498b3865d291382684b23808148037ccd8f2378e803c36a9ec843678ba223655f8d4364631013638b828360435ab35ce81653597207c358770c43539a70934de4c9934dc957c34b82ef03483090233f12b933395203c32738525326f27123264f9ea326367063250e51d31cddcea31b1e3c131b0cfc03180c864311045c830ae2cf130ac3f2c309db3f1308e6dbe307618d23070c28830308a67302fb4032fa07a9d
  | 5, 4 => 0x4c6ba2da4c2e30844bbf99334b97b88f4b9540d74a8894d64a8267a64a4698bf4a3205d54a1230694a1196ad49a63acf499b33904910a9d348fda3334848747148099e3f47ebb22047453ed84718177946b71fb846943ca9468038dd463662384591266e455b881045472a02453cfcda44e415a544c55bd54495eda1448bc079447f3c9d446e65dd4467a841443518aa43ccdd104377bf044323c25342554157424f3cfb424680054239ed03422fbfdb41a0df46414dfb5c40df2a7440cd23c640900381408a34bf40842cdc407f54664058df363fd96d733fd74a953fbcb9303fb28c083fb279053f6a26863f5c2d653e01ae883dd5f2803dbdee3b3d4b708a
  | 5, 5 => 0x5ae857275abcd4715aa584855a5d0ca75a58ae945a4e816c5a05d30c5a02d7a359735b7c591559c05908cfa258898eb45855df50584db1b75833b67757fb21f457e7726657d8ea9457be701a578db74c570d814356fef608569e05ca5693d8a2568a83495646b3ce563fc84b5635d2785612d6c856037133557aa39855250556551ad82e5518ee9154dcd24c54ce4711546db1f75406b0365310fd7f527741f65254519452539a9f5222a8685217c6c651dda0a551a3f8b551a250fc50f24e6250c9b4b350b3092d5099369f500624194ff77e3a4fdf427f4fc1dd4f4f7a41fd4ef127154ee3880b4ea5b41b4df6d0b74dc3775c4d5cde744d55f5514c873019
  | 5, 6 => 0x68c7a64668656ab96845e9fe6831cb15680e807367c11c25677a840b66fa227466f02ccd66e5c0ef65fe9e7a65edc9fe658700b565135a1664be63ae64bcd33964739d4863c2444b630b7ed762f77ed3628e744c6286e99d6224525f61d05f5861b308e561aba1a461652750613f85a5613830f760f77d5960e0377f60dfce4660d6e30460aedaa16079af1c603c9f64601504c45fe8331d5edaa2485ea5cc405e90ba315e8f4d265e8c2f1e5e6abcb25e02f9355df09c8f5dcc18445d852ffe5d6454f85d5c1e595d53636a5d3ea2c15d1043595cda50715cc3d9a35cb9e8f55cb0314b5ca691d15c45810c5c37adf15be77bd15bcde43b5b7d26345b2e5d8f
  | 5, 7 => 0x7a8cdb047a5d4faf7a26c5a979d3f5f079c766ca79a3429c798d29b5798a2440795d3b3f78efffc078cb216578c9a34c78c3833e786dc12677ce9c5377c4e66a7775c98677174bbb76e21c1876d8505576682469756baeb574f9a0cc74275d26740bef5a73eca93773d3a58973aa71a473864e81736e2374732be1c372e640bf728db4c97276d4a37217058171ddfdfd71c8091d718e42c4714ffbcf7098340870819ad5702506e16fa26a726f9aad446f5a50936f58ddbd6f4774d76e7377d46db03aea6d5d39816d4b124e6cddd7096cdae86c6c1c1f6a6bd3c5756ba4c9366b7e925a6b33fae06b03fc1d6ad43eb76a7e16b26a21164f69f6e000696d5439
  | 5, 8 => 0x8739b38387265914870d713186e4ce0786bde61486b3b8ec8671d8cf860b9dd885f5886c85d82dda85d75c0e85cfd3e9858ec7d485513cdf851433cf84bfa4cb84a3ef09849563ce840a961383de28718366f59d83115d3e830528308303307182f4a53682e1837482de4ecc82ca573682517d428077c5128070e0e680534b1f801dc3327f87a42e7f069b327edbd4e27eb494597ea85f8c7e95fb4b7e89c4f27e6f49ec7e3acf2a7dc266587daa57d97d66a22f7d2a04ea7d0d8c8a7d0d6a977ce1e2e17ccbfbe57cbe42a97cb91fca7cb415817c3e2e737bc21d537b870f547b31108b7b2a33607b0729f27af403b87aed44227adec19f7ab607e37aaf2298
  | 5, 9 => 0x9244bef2921d62df917394a19130e124911df42a9118646f90e61e1a90e4c0b4906d141f8ffc14338fe590068fbc2d9a8faeb55e8fad70588f81d2f18f00bf818ecc9b9a8ec92e2d8e9f6b2d8e5eb7878e4a51f78e4858bd8e14a4f58e0a77cd8dd875ff8daaf4598d9f2c1d8d7303fb8d32a5048d0c6e768cfc92fa8c90766d8c5d1a338c3a44d78c384f6e8ba73d948b6d47868b4e64bb8b33f94f8b19d3418a9f048a8a3e78da89e43bae89cc898a89b458c689766598893c4d36892cdcb2890f0e9988f7825b88ccf04988c6d493888cdc6c885a79698831f2588822a11d8808903b8800797687dedf0c878e8394878b749a87887aac8784566c8771663c
  | 5, 10 => 0x9e81b8179e10f6099e0634049dea1aa69dd0edf19db29f1a9dac0c5d9d3b80d09d15661f9d0698479cb397059c970f0c9c8ce1e49bc1143a9bac98e19ac1d54c9a99ad749a985f669a7d2df89a677c5e9a081ae19a06f40a9957553e994f047899447685991253129903ac9d98c7f42e98904218980e432b97ea135d97de54ca97a54700977a51639761d03796f933e496b4890a964d1bdc95fb8ee995f314b695cefa8d954e0b949517eb8194fe088e94f3db6694ece3a794e662e3946c7912945e5dcc94585633943bec9394355a8393fc8c9593f8ce5b93a2d2d393888be19362128d9328cece9302c72492e2cd0492b7858f92aeea25926a1aa492602dab
  | 5, 11 => 0xb220f4a9b15ea873b13ea43eb0b70135ae82fffbae00928aade22c33ad9aefd1ad330cb2ad2692c1ad0fc7c2acf63dc6ac172a86ab4073d0ab362fefaafbb4efaabfa506aa447fd8aa2aaf9caa28b6f0a9f96ca7a98628d9a8eb4b22a8dbbcdca8c39edea89db973a800ecc1a7db4997a7674128a763f94ba75d1400a75889e0a7206d12a7096c5da6ea2a01a609eab5a5ec5bf7a5cfffada5920768a56892c4a567a626a552eac6a532fa6ea481bedda42be613a3e70379a35dc77fa3437d31a2f73492a2929e62a1c00a9fa1b91258a1b668d4a1313efba12b48caa127d2bda11e861ba0ad6724a0a339fc9febfc789fe6ab279f4d96459f09465b9e839bea
  | 5, 12 => 0xc10f8ab3c0e2f854c04da446c04cded5bff3086dbfec9fbbbfd0ce90bfc6cae5bfc33a12bf4ae296bf322823bef13553bee93727bec05dbabeb05174beac01bbbe8abe2abd9ba933bd2b3945bd26f7bebd15663abcb735febc438363bbf4649abbdd5e5bbbb397c5bb9a46bebb9363b9bb5ca73ebb525611bb466a5fbb1b8b23ba916c1bb987230eb9078ca9b8e28b34b850c0dbb822f3b2b7e71db7b7b1e2a7b78c41ffb75ad7a2b7442a1db6d71533b6721c54b63b4b44b5e0f854b5969916b58a6091b52a3d56b4aeaf43b4a18dabb4a0a951b4242093b3740c38b3342d74b31fca37b31e0110b30be838b2cc3f57b2ba4ddbb2ab269ab29d5047b26ff166
  | 5, 13 => 0xceb33a38ce778ef6cde80294cd7a9b3bcd3d1b47ccf17b2cccedf656ccb2cb47cc75b743cc43ad22cbc6d05ecbb737c3cb6a037bcb31a1d9cb2c37f0cb2b4b6ccb292671cb211e44caf5a9e9ca5f6099ca2d8d89ca067fa5c9d9f44ac9d98b46c9c01174c968d3b7c95f7fc8c9470a30c929e43fc9064515c8f47c4bc8886961c86fc240c82355bec7f8b436c7ef0d45c77b90a6c7609bdfc758e06ac73b092ac718df5ac6a4b640c62b7422c5d65c6dc5b19e05c57ea0a3c51374adc4b1b4d9c47175adc425b030c3d0401cc3cce382c3beaca8c3880442c37c78a8c317fc76c2fdb90ec2f38be6c2be03f9c2825ed0c1a240dfc1370a89c130b23cc1287f4e
  | 5, 14 => 0xdb9d172bdb89d9c9db452559db333997dabd0f2ddab8b11adaae83f2da7f8581da67a7fada5e9fbada315192da30e35ad9ccdcf8d98e6680d922d145d8dce559d856a0b9d7f5637fd7ef4651d7c6c86fd7bf9612d7293929d71ae720d680c993d65eb750d5c825fdd5c73a52d58942a7d57b022bd562b79fd4ca92e5d4bd6964d4a7b1e9d4a67288d470221ed45ae1cdd42ad145d4257027d41de970d3e23897d3be1a3dd3a95e7fd39d79c9d334575ad30ba590d2e075efd2b37e27d2a90c16d2654560d1fd886bd1c722a6d17b0af5d17ad8d1d160354ad0b9f652d07df689d0675f7fd065225ad002b2c6cffc160ecfe75688cfdb6591cfda4483cfb7db7c
  | 5, 15 => 0xea7c01c3ea4dcb48ea0f423eea0ebeaee9cf3914e9cadb01e9c0add9e942ff69e8ec34dbe8a71240e76e77b8e75627c0e6ce36d3e6a0bb94e6865cdae64cfe54e646c65ae6459f9ce6406714e63f5227e6074fbae5c9c4b7e59c26e7e56049eae53d0c51e532df29e52e56c9e4fed5ade4dbc91ae3d43e35e3ae51ade36aa3c7e367d291e3023147e2f8113be2f6baf5e2d4e91ce2d44707e2bbbd16e28c80f4e21e69f5e14e63ede1043eb6e05e0aaee02e70a4dff28678dfbf855adfaca697df7a3fdadf520fb4df0f15dedeeaa407de673d2ade1a6fc9ddede14fdd9a16ccdd98687fdd44b6a6dd0eed6fdcfec4cbdcabb17fdc9f62d8dbc83f0ddba32774
  | 5, 16 => 0xf7156ce4f713f685f69f0b20f64a793bf648ddabf62f1b90f5e5e313f5c2c1b8f5a8ed51f44f3830f4235134f4037c0ff3f436c8f3dc6f6ff3a9863ef36dfae5f32550a3f31b694bf2fe2790f2e78ecdf2e0daabf2996642f2491311f1ee1141f1b0f023f1622af2f12340c2f1103e22f0b12994f05cc263f05a35b1efd79e54efc4b923efba35b1efb00889efaae3edefa17d4eef4267eceef5eb61eed6803bee843b96ee78968aee6f4786ee3634ddee2212adee1141b0ede4fbf1ede09ddeedd8eff1edd670b6edbe6d09ed996630ed97ae62ed779879ec9df09eec6c12a5ec213689ec1b4f5eebd66d65ebcacbb1eb87bf22eb7d3aa8eaaa7aa1ea8f5af2
  | 5, 17 => 0xffbfba54ffbb38a4ffac9236ff7bd7c5ff75fdc0ff741231fea3309cfe9ed289fe94a561fdf4adbcfde8ea96fdd000defd5da977fd4698c6fd440c11fd124b41fcbbfaf6fc62341efc391166fbd63ed0fbcae13bfb837d8bfb7d050ffb2b6fedfa78d0d0fa76403efa3717defa288ca3f8b3d5ecf8a216def87bfccdf8172fc8f7aea398f7a94f32f7823038f77a09b5f764ea7af740b34cf71e23adf71d28bc
  | 6, 0 => 0x5f5717905b7088205a24f81059bf561059a845a05704400054bcafc0510e6b904ea165104bd5c37048ede3104594eff0457e6f004464a41042a052e04159a4103e46f3903a35d5903a1c19d0395d94c0392a8d90382ec3703657ea2034eb328031316f50306b8c402e8fe5e02cb874f0270b2f802497a6d0248b5910236a3b802306dac0224739c021cb8f40210c18f01f1dbe001e1ce2e01dc65ac01cf8cf901c6405001b9732901992dda015d59c60141b993012f6d8701283ab9010ba58b010a9a2501030cc201026c17010096ec00da456e00ce3cb100bd035300bb50bc00adc97000a3bc5a009f2f89007e9c740056df3c002e0f6b001dbfa900020b25
  | 6, 1 => 0xad81a910abc543e0a8dc5cf0a4001c70a391ece0a35dc860a35021a0a2634ae0a18eae70a00b85d0a00836b09f789be09e59b3b09dc854009d25dd909b71c1509b2f64609a3232c09a12c78099aef8d0980a0be09504bf0094e192c09476326091eb7a90913f62108e47fb308d4e24208c1d96708bfc00a08b69a1a089a5151088ebb0d087b324a08587e9d085441ce0805196b07f97d3707ef94ee07d800d907c13d6207bf765a079dccfd076c40750759fdcb073506f30724aa23071b5e7c06fb40ad06e31f8906d2b5ca06ad595a068a2acf0683aad40676623406730994066c75ac06693ecd065508f9065011910622d9a50621bd7b060ecbb405fcac13
  | 6, 2 => 0x106f4842105619cc104e4308100f7a281004d9930ff361490fd859330fd5e8940fcb141f0f9a0ca10f96e7fd0f83c8fb0f6cc7e30f52e3140f4a62240f48b5ec0f46f8740f3e78da0ef8b9870eebbe4e0ee6bff80ea296bd0e8bbc980e50023d0e02cc7d0df085500db493bf0dad0fda0d8247180d7094760d6b13c20d3240a70d1cbd9d0d087d160cfe4fee0cfb9b350cefe9c90cd9e93d0cbfdcba0ca269190c895c7f0c8118e80c7125880c6afa440c64c3c50c59dbb40c24a5540c1a782c0c0b67330be4849e0bd29e330bcc8f4f0bc5e6020bb354050bae98a50b9b59750b7dd60a0b5391130b4d21740b2e7a890b2a332b0b2506200aec21450adab158
  | 6, 3 => 0x175e538517156a56170cbe1416eed70a16dcd0a716d1704b16ce456c16ae8929169734e71689267a1687e19b16621c9b1652fa551648b900162873061609297515f7c00c15e0831915997f5d1583317e157e4c0a152eefb31505862714db623014d39c7d14ce223c14bf4fea14baf1d714b0c4af1495834d1483afae147f8ebf147130ca1459e72014437db2143182cf13bc17161375a3b21362fa7c13361e8913187bc312e5b81712e3efbb12b537ef12b4bd8912917e4d127c72d51232f623122eb3f711c59d8f11b9db7611b7d06911b7ce5e119da21d1199245d1184ce9a1176c6ba1167d78910f149fb10d7f16710cdb9b410b4c80d108721b410747c56
  | 6, 4 => 0x1cab95541c899de51c8860df1c76d19a1c7388171c6b825d1c4d6de41b8528da1b7c72a21b6617b51b5e7aa71b5e6d211b415b011b322cfe1b2931cf1b180e3d1b1745581b12c55d1af7bdbf1adbeb3a1ab960851aa8969f1aa6297f1aa061d11a8bbcfc1a7309711a728e0b1a724a2b1a69d4a71a2402cd1a14a57b1a00d14119fb226519d1ffd519ab885119992de319919a8c195d31bf1945ca9d19322f03193060181913aa2518b0d99318ab8bc318ab4812189c749f185a9a6418494b1b1845673b18381308182f6986182c9dbb18269ab7181df2c018193c9b1813c598180f692f17e6bf4517e5e44b17abc28817a44cc11795546a17876835176c5309
  | 6, 5 => 0x22b7bbcf2299794b227ab9b2227990fd226a3f82224ca454223ddf2022083c4f220241082201582321e0bcf721cedc2721b8356121b2e0a021a542d921913a052163e6d421564d60212e160120e1ea5220d6eb9220bfb1e520bab563209442e02077f6ad206db8512066ea5a205c41ba205002b92046adad2008a291200103471febbc971fd60f3a1fcb35da1f5702511f1b426c1f1388491ecbbe501ec96c501e67cb1d1e677cb71e61d0701e58f17c1e55221d1e4521571e2a1a901e0d3d331df89b351db67ce51db43cec1d8712331d4efbb21d4950221d3f22fa1d3d6e001d2eaead1d29873f1d22de031cedd7051cc64b0e1cbe20081cbdfff71cb30f2e
  | 6, 6 => 0x26f80e3226f5ac7f26ce98b426c0a04d26b171ed269d05342695ca88268ea031268a740c2677156a26768153265cb86a264e2d2f26270dfc2611e0d825f727a825d4fb6625cfaab625c80c9225c3ba2125a1b13c258514e6258134ce257d2ce4257b0d15257800e22556a0bb252becb124f321cd24b19c3124a139d02490b5af2486c1a824653988245a9f1d244eebaa244e31f6244404ce2439f1d024367bed23deb7aa23dd328823dbbf7023c95c9f23b2bac923ae519123a95a6723a3ecc223a270e6237f80f32350c5212331e55923281e082300427622f4046922f24b1822e97d8622e8888822e6278d22e0520422df86fa22d3fbfe22ceb16b22c5a917
  | 6, 7 => 0x2c48308d2c23764b2c14df2c2be2c0802be1baec2bbdb7122bbc8ed12bb9f9d62bb061dd2ba50c132b9233b52b862b142b779e782b5acf512b0dd10f2b03bfc02b00c2e32ae2132b2ad056f32ab94f9f2a8195762a7d23f52a7850ed2a729c042a64a20b2a50c24d2a2728382a1f67982a18775729df057e29dd680229a04994299f7a17298e54922982b55c2917c1c328eca82c28e6193128d4311d28c0dee328b609fc28b4b92328a733ec28a25385289d7503289bfd13289b3a52287775f1286c59912866735728545b00281eae95281db99b2815ae7928129c8a27e3788427dea23927d2d1f427cb2522279a09c527768a32272bda7b2722518d2721ad53
  | 6, 8 => 0x32914f8f32830d48327253b4326a3be13266010a3264f9ea325e9345325227553237ff2f323071ba321f2ace320bd2d032023b3a3201f8bf3200fe6231b1a5e931b0c17b3175fbd6313c469c3132d0343132262830e5402330cfc63a30bacbbf30ae2cf130a3f4dc3059028030259d3a3009686c2faeb4f72f9dfa9d2f96a8772f66ba942f5fac352f58b3ad2f4ded0e2f4b82432f3513162f30f8b32f28d2162f07d6352ed883ae2ed71fe62eca0dbd2ebbea4a2eb6289e2e8eb2fd2e23d7e12e1dd53c2df11fd42ddc929c2d9fb5402d760f2b2d3378312d2fb5f02d2f56202d22eade2cfe3d5b2ceb18e42ce7a4832ce768e22cd549322cca5a522c94d1df
  | 6, 9 => 0x3892bf8238927606384ae1b03845c7fa383f62ba38169eca37f208fe37eaf72c37dc6bf137d9376737abc9cb3762fd623741a9cf373a01fa370a26d63705b99a36febb3636eb759336d1fddc36bd029f36b8d9ea36b4ae4936af8cfe36993a633691dc783688abc6367feeac3662873936566c27365191fd3624cae13614d56635e37f7e35d0bcb735c20d25359f00d03599d594353caa1c3539a70935179f88351549e234e1f5e734da77fa34cf96d4345eb40e34224e7b3411cf6b340bfd8434036f4233f4cf8733c6318f33c50d0f33be9ce533be3ee633a0aad5336d3def336c6982335f571e3358faf5333601a6331b9dae32e640fa32ba7a8d32b1a691
  | 6, 10 => 0x3ecbe3073ebed30e3ea6c8c33e9e91663e90d9853e7dbc1f3e78e47b3e738ef73e4eb5513e42cea53e2cf2183e2a34293e1008fa3def0a373dbae4ef3d57f6753d4a64a53cf3dfc23cf1ab6d3cdbdb323ca152b13c99474b3c6c1cbf3c61a32c3c4710713c46a09c3c272c663be80f373bcc05ba3bca2aff3bb3e7e73ba9babf3b8cd3003b5d43573b51cf553b28b5873b2709133b03cf8f3af9eba33ad8936c3aba1d283a9536e53a7ee7133a6047693a4f08053a3f6b093a33f2173a22940739f87e8039f3c40239eb15cb39e6ab5c397f8ba039732d6d395ee51939344cac39290d7f38f8483d38f0469d38d6be2b38d0901538af2f3038aead9d389ca32e
  | 6, 11 => 0x4385d6944377bf044375f0f9435de8bc435cdaa7435a9d7d4358f64b433961f1431d4bc242f35ac742ce64bb42c23b1a42947e27428f3cb8428ea75842797045423c1beb4213af9942138a024201093041ce632e419d95b9419c046a41874608416d66fc41670dbd415e5cb04148ef494117b5f9411663c34111efac4107d88840e905e840e8b75340c31b77409722d5407a04d24038988d40338d2f4025f8474010257a3ff3b0c23fee35693fe2ba6f3fd6b52c3fbb95a43fb28c083fad0a693f8b428f3f7a54163f7933923f7774333f4d5fdf3f3e81cc3f3e34f93f3ccbf03f17a0593f0c8a293f030da03efffa533eebb24e3ed83b4e3ed116723ecd632a
  | 6, 12 => 0x493e8e8b4922ec9d492126da48fdec1548d2d71748c846f848bd4b534895df4a488557544823f2594816db664803610847efee4047d4e02a47bf5f1447859e19476c4bc8474e5339474cb476472c69ad46dcd4aa46b47fbf46b264bf464d57bd464b7fab46479daa46453a7d46419d4a46357049462298c04619b55f45f6c4b545f50cd245eef3ef45a431d94586b427457fbf50456e7465454dae74453cfcda452ebb5245219b50451df00744ed9d7944dd60be44cbc50844bbe2f844b08f8044ae39a944a97e58449f93fc448a1dc74474e55e4464f8f34463e1184459b3f043df13fd43d3e36043adb51943a281ee439dc20a4391e75a4390521d4387f8fa
  | 6, 13 => 0x4e7053f14e6626c94e597bbe4e5657fd4e525dcb4e4911e44e326de74e3206964e1f5a154e00b3c74df4a2884df358d24de975df4dac5d2e4d82b76e4d7f52974d6d05b64d66b70a4d2c523d4cd06f124cbcdbe84c9b1a314c814f174c6b25a44c60ecfe4c5aa6c44c4139ad4c1cb2944c1440b44be849714bc519594bbeb15c4ba3c00e4b93e4f94b8ee7dd4b8a792a4b8778ba4b84db4e4b83592c4b7e6b464b7a861c4b7293ee4b5fa9ce4b02dd544b0138034afc25594aeea1ba4ae576c24ab9ba2c4a95d3654a68849b4a5de3074a410fa14a3b00524a2dfab149eefef149eee4cf49b361f949b35eae49a8695c4987672e4974ce89495cc1af4942c812
  | 6, 14 => 0x541cce525417078154009e2453e1599653da0d8953c997be53bf284353b5e7f553a015fd539be4a6539bb7ea5398433653918ac2534cdc035329c0865307bb3f52e1d2d852d07ac452cb0d0452ad4f81529abea6524bfae95243e6c7523e4b835230792c522751d851e68e1851dde51a51c67e2a51ad95e151a58426519b2e9a5194e50a518c481f5132c82e512d0fff50f8bcba50f63c8e50e4ed4450d8312550bec5e650bb180850a19b0f50891fee506120c1502ee5c85028aa4e5019e0b8500c5b074fec45214fd6731f4f94316e4f9131484f47d5b04f3180104ef127154ecff1cb4e95ce0c4e84f1514e807fcc4e7ad9014e76f5334e74b2044e735bf0
  | 6, 15 => 0x5acb2e6f5aa64b755a9ce8b25a6b6d5f5a5056645a4e816c5a47680f5a4445605a11c77959c715e159b25da4598e7049591b590458d3711858ae60ad588431e55879894558256081580234eb57f9eef457f219ff57c84c8057b36f1e579e9bf0579d1dcd579cd16c577a5560576f348c574ed13d573d0e72572ce1ae5720fe3c5710dc575704541a56f1d316568bcd7b563fc84b563b430556364953562e46255623395f56155ef955cb010655b56edc554e469e554b7c5a552ccef0551ad82e550dad07550617fe54fca03354fa364654e0963b54dc85ff54d60a0e54cf009054b1226d548aa0af5478dff85434a50754315dc6542ad08154274cf2542134a9
  | 6, 16 => 0x5fd95be35fc340e45fac0cbf5fa5dab35fa108585f971a325f87c25a5f82cbab5f7ae09d5f6ddc175f4c84e45f24a8ee5f110d955f01f0475ec380e65e8891975e6bd0465e58b3005e53275c5e4ed5095e43837a5e42f1575e38cb2a5e27e2515e1fff185e1267305ded183a5de3ddbc5de2cf1f5ddde2305dd56fca5d930bd15d906ae85d8093fb5d6728bd5d594edc5d566c965d2dcc575d253cfa5d22ef5d5d1cb81a5d128af25d02e0815cdac1955cc159fc5cb980f75c7faa3c5c57b0c85c515ba95c4fb9535c42a61f5c21b93e5bfcf9805bfcdd105bfc5c655bd035c75bbc15735b9d64145b9d21215b91dc1a5b8343d75b617ae95ad742345ad4f9b2
  | 6, 17 => 0x652d12fb65297269651c35c064ef770264dd2aed64c5806064c1d36964a08d97649dbd9e649a4203648ada336460b04f645fbf29643ec290643547f563ff598463d387c963a843426384b92d6361f0596345286963369d2e630a2f9462ec55c062ec2fa662e1414862da8a1262d975c962d8379762ce556362bf8f0462ab202362a8c9cd62a6326b6290cac86284b2d5626bf73c626b642262446ca7623eb3b06226592f6203253261e0f83561d90a4d61c986b161b1053c61a1274b615a5c67614ee7926148f9e9613b883b613830f76126050d611c14926116c51f60f117dd60dae5f960d0316960a200136050c660604f5c3d601d9675600b2ecd5fe9baf3
  | 6, 18 => 0x6ad4cb936acc859d6ac8278a6abdfa626ab2a1a26a93804e6a8834a06a69b0ee6a4c443b6a3e3e946a27d9226a1210976a08adcd69f8ca6069c734b669a904b669956289698a92956988274e697a14f16960e11469550aa869481e2569086fd468f2edca68c17eaf68bc4ec768b2219f6870d67d685c58ca68440def683cffcf682e47016824d4526814ce7e6811bab867e6d61467b97e6d67ae83f667675b81673921a9671b134866e7150766dec8f066c1ce1b66bb749366b53ad566b0af42668d4c22663012f1662ffc0f660976af65fac0c465f555af65eff8e365ca661c65c4686365bbabd365a53f3d657ecd30657964cc6566a455654d85fc6545491c
  | 6, 19 => 0x702281f170179b997010d59a700f64716fff59976fdb358a6fd4d62f6fbd2cf56f9c5a436f9075ca6f652dac6f31bc356f2222d36f1e3d786ed5086b6e6fbb6d6e57eb4e6e4e6cf86e2ef7986e1401c26e11b9c16e0e89d06e0c5de16dfe2f436dd4b55b6dd057056dbf76636dbdf35b6db30a346daf45246d9436b36d8f20cb6d8c5eb96d8753d06d773b246d6c63176d37a41f6d2d17996d00a7ec6cfc2c396ce6ec666cdf9d6c6cb6c8966cb25c126cb0550b6c6c1a796c23b83c6c1054846c0473bc6c0226816bf2c4bf6be939bd6be76b776bc034f46b9c51a26b96090c6b8a013c6b88fcf06b7b5b9c6b6d53316b24bb526b2251fd6b0239576afe0f5a
  | 6, 20 => 0x76fd90bf76f075b076cf0ef876caf9ef76958fca769147f0768b1e1c767584b6763b11407622d3ba7620acd9760e378075bb0b8f75acc03e753ccb28752212bb74f53a2174cdd5ba74b6011274b18e97749d2ac77476bb0774151b5773eb039973b530eb73a0fcc373864e8173734a9e7354d5ec732c99b573122a0e72e2513272c0b65d72ba738a729d029b72991c667296187d72710762726176d472296625720f412371d618de71c7a93271b824f371aeaf9271a5e904719ce113718312c671756e7e716ab0b471665839715c2b11714374c170f0ad5670e5eac670e3f9e870e0f9cf70df004970babcbb7097c10b707496e2704995277040070a70375048
  | 6, 21 => 0x7cc8f09b7cbfac847cbd2cdf7cb415817cb29e767cb0f1337cac4bba7c9cf3557c9085e37c81e10a7c76febc7c593f477c3570777c3012557c154f337c127c0d7c07bd5f7bf473d87bb5e5f07ba320037b7e44607b7a57477b55f2a27abd306a7aaea52f7aae7b897a9c46557a7b182f7a6fad297a6dc1cc7a652fea7a437b9c7a418ff77a3593ad7a1c6bc57a1a77977a0d8f2679ef832879e36f6d79a122cf799843127953a1e978e3989778c5cceb78c3833e78c034ed78a6db56785dabcd78563c317854b23c7841c81c783d1bcc781eaa34780684e777dc26d277bbbee077a549b2778ae48b77848e427764081f7734b0427732bc0d77174bbb7701a6c5
  | 6, 22 => 0x81a21ba581975bca817517108174b8eb81736998816d9f10816940fd815f13d58153a48281530be681370b93811081bd80f843c980c06388809dd639809c1eaf8099782680980643808f4afe805640ad804f5324804daf7580497a208041276a803d2f708027eedd7fe6cd0a7fd841cf7fd0c4d27fafb30d7f94073d7f87a42e7f5dc8cd7f5d6c5f7f01c17d7f00fd917edec29d7ec322287eba9c7d7e95fb4b7e90ceac7e8260917e7758527e70f59e7e6d375b7e2a9fc17e25e6c67e1d04eb7e12f57d7dd260197dc5bc707d8d20787d85e4427d7fbc7b7d655db77d4145357d238b067d2034757cfe8f5e7ceec40b7ce9ec617ce380927ce280ec7cd977ab
  | 6, 23 => 0x875c44d98757ab4f874a17ac874427e3871d308c86c373b986c24e1d86bac94b86a7c2cb869fa36e8680c0fd864ed4f285fd0dbf85cfd3e985a1f636854a18d78520c66985108cd784fa690d84d63adf84d3eb2a84999525849563ce8481f8e8847b4b0a8474bfdd8447e6c2842bb53a840e59a48402fa608402a455840256de83ef19ca83e8efab83e0393983cb552483b2345483affe0383afe71483a2430b839b194d8371bc08834c908982f4a53682d1db9c82ce888d82ba936982b34e2f82b0664182abb9f1829fa4c38265ba6182573e4782512b19823c00e78209445c8208a4b681f9c0ec81c5151981ba2d1c81b218f981b1d9a281ad7b8f81a34e67
  | 6, 24 => 0x8d471cde8d4013d18d1f3c188d0465328cf3f6248cd3bbd08cc6b0ab8cb50cff8c4b7d458c4b12318c4117038c1ae9a28c00885b8bfd79938bf8fc7c8bb8ceb48b8fa5ba8b8897bc8b7a39df8b6a5a9c8b4cc11f8b3587808b33f94f8b152fa38b021d668adaa7608acad7c98ab70a548a9c7c1c8a9bf5f18a8978528a8370b98a66da398a635a1e8a4ff2e78a4708ae89e5041689e0263389cc898a89bece4089be820c89a1cd4289936746894ffdf5893b97d08919c8a9890f0e9988ccf04988944ae28888e42988433bec883b63388839fcb88835252d87f2b8d187deb22887ce9ef687ca674787c3bb4d87b3136d87931c5a8784f4cb8782eb1a876c1b1d
  | 6, 25 => 0x93fc8c9593cb38fb93b72d1593ae00f093a433249374a4cc9364a2cb930dc4ef930a41bb9305574992e5d02b92a240f692818bfc927610d492757af592602dab925238879227bfd6922320f8921495bd9212967491e2f45891b6787491a0bab491968d8c9189efcc91820e1f9136c687912d90949118e74290ebafd990ddbcf790d1e1c590a42bc69096767a9078af1990523be88ff6849c8fce740e8fb208438f98c2788f8273118f6cd8948f68d2c48f49c4248f261ecb8f0c1f0e8ed9a6188ed93b9d8ed1bc958eb0afe48e91d1598e603bb28e5087d68e4858bd8e2df5928dc195ce8db8a6c68da91a848d949f2b8d93e2e28d8244e08d68d5958d5ac907
  | 6, 26 => 0x99b6dd5799afa07d99af313c998d69fa998d62ac994697a49923a7499910a18498f9ff5c98e8ac1c98e5602a98e3098098d5547b98c9069798c8cf309895aa759872059b986c05fe9854aaeb984f717f98300465981522cc97f195b097eafaa197e52b5b97e1eda197cffc9297cbb751978fb2819785e1c59771dc0b976346da97626dae96e78f7096da841d968559ca967bb1f79677cce79676132d965dea0d96470f3896430922963883fd9627763e95ca9da3957ae8b395782a939570bb8b95682910953f3e6395359a8395231b67951c14b6950874d794f67cc994edc24494c2aa9a94b4416694a946f0949258d8946ac2aa9464aa10945c42be940f0e83
  | 6, 27 => 0x9fe79ee59fe4c8539fc1fdfb9fbf21b69f8994059f55fddd9f3a29c09f2ea21c9ef8ea839eed63ba9ee226c99eccd7309ec80d809ec2003c9ea3e7fb9e6498c59e456e3d9e40fc2d9e272d579e18a21c9df0412a9de5fbd79de0130b9dcdb89f9da776cc9d9c68359d9890c89d8792829d8406739d62b1bd9d58dc1c9d57554c9d4278629d33df919d2246349d1c9dfc9d09be919d0442009cdb83479ccb84e39c8ce1e49c88fbaf9c7b54949c4d97bd9c4b306b9c35e8639bbd51c19b9a50c69b4971d59b4118e19b04015e9addd35b9ab12a4a9aa580469a94df4b9a8db77b9a7d2df89a7902619a4b9d6e9a473f5b9a3d12339a03f8de99f9cc7b99f1dede
  | 6, 28 => 0xa5520242a52d161da5265dcba4fc9531a4e7246fa4dced4da4bf8dffa4aeee30a4a33323a47e95f8a47189bba469decea463e39ea44a84efa428163ba401a655a3f9d106a3f90424a3f421baa3a542aca3a358d5a3a2997ca38ba29fa3520c6da34b9037a3438132a33f7a24a32c51c6a3257f9ba320f671a31442fca302000aa2f18fbca2d42c08a2c5c88ba2be0fa4a2b073a5a29e7211a28d13c5a25f75d2a2546ebca25048a2a2461b7aa2183d3ea20e1cdea1f2366ea1e3d049a1c35ce2a19b9c67a178749aa119e6c8a10d8e89a0f9aeb4a0daa619a0a98027a084c0eea07b0ee2a076d982a0737121a04fcb62a04aa110a0351bc7a029f141a012ae08
  | 6, 29 => 0xacc29e3bacb7cdfcacae7fa0ac90ce36ac6bbd4aac5b1778ac33a0f7abe1604eabddaecaabb4dca6ab962f82ab1f221aab0b9261aaf4cb83aaf2b611aae14ca8aadbd305aad909f3aad4ad98aac8f71eaab657baaa634ffdaa593d1eaa52eb1ea9b504caa9afd500a9a4ab2fa97dc966a9418f64a9374271a92d0a4ea91d1ed4a90d74a6a8a7a58da887e7ada882493da879d903a86d0c6ea8621871a856e0fca827593aa8113b9da80635a7a7fa33dca7d45f06a7827537a75d1400a74fe01aa7293330a722d5d4a6e797daa6d01593a6710e2ba65c6c29a64e9627a63f28eba63a00c2a6398c25a62969afa61db144a5ca9df8a5a95277a567a626a55a6f58
  | 6, 30 => 0xb2fa11ddb2f7ebbbb2f30b66b2cbd871b2b2e167b29dc988b28b97a2b250d9d5b24bf4e7b248d453b236a945b22fbe7eb1ff3fffb1e2eecfb1cd097ab1c8ab67b1be7e3fb1bd585cb1b2851db1779f74b159e14eb14beda3b1390383b1345733b11f43fbb0d88737b0bce50db07dcaf5b078a987b0759c23b02ae79db01bb99ab0177bebb0064857b0027465afecd6c7afea2676afdb8f1cafb338bbaf9bf4ceaf569c54af334967af208fd0af18766daf17e840af019dadaefbcc95aedbf317aecda81daebf5923aebc2f10ae9bcf2fadf856d5ade770e5adca4fe0adca302eadc9c845adb1b06badacf839ad8176fead418245ad3c6fd2ad0eb8e0ad07ac18
  | 6, 31 => 0xb8a108a6b85f530cb850c0dbb84d79eeb84c6e60b83e0cd0b81dcdafb7e9cf12b7d6daf4b7d1376eb7beede2b797c27bb784d146b7789e96b7476818b7449e73b73d954eb7150a5eb71077c7b702a00ab6cff7a5b6c9618db6ae976eb6a180b9b6a0ec8eb692f57eb6352ca3b6173414b60b885cb5fcf72cb5f075cdb5ef487bb5d7be42b5ac3b3bb58cf73eb558821db53eab7bb52ab74bb525c0a1b5177875b512cc73b51216bbb4eb799bb4671319b45db32ab456847cb4515e98b44eac14b4344586b41fa7adb40171cfb3e34b42b3d3beb7b3c82babb3c4cbe4b3c11817b39c8dcdb3829b06b36b1641b368d0beb33d3da0b32eb265b31fca37b30e3e3b
  | 6, 32 => 0xbe6f8568be4da12bbe43083abe3e8ac2be2fff87bdd620afbdc9d340bdc57d7fbd99691fbd90c088bd88ac9dbd7221cbbd6661bfbd6623b0bd57ea4abd4ec453bd29dfcabd0e775fbd0aa4a6bcd428c6bcca4756bcbd5b30bcb0c71abcaf27fbbca617b0bc35e691bc1593d3bbd019babbd01280bbb2f9c5bb9363b9bb65e5a8bb6075b4bb1939b1bacf091cbaaf42d4baa55e62ba928db6ba83e616ba4ae1eaba0fd153ba0322c7b9fad33ab9f7fe08b9eb75dab9da8d83b9d7ee09b9b072c7b9ac14b4b9a1e78cb9927bc7b9906261b98f41aab9551658b9132ae7b910ef1fb8f4e1c9b8dbe971b8d83150b8d16f17b8c33059b8bea374b8b91abfb8a3d3d0
  | 6, 33 => 0xc414f9b2c3f958cdc3d68f07c3d40f36c3880442c3606f91c352d461c34acb79c34456fcc336f86cc3244705c31f892cc30761d8c2f38be6c2befab9c2bc1813c2918112c290b594c28d19a2c26c1bd6c20240b6c1ec993bc1cd44a2c1be40d2c1b3276fc1702d2ac15cbc5fc10f8ab3c104959fc0fb6da1c0cc9741c0af244bc071ef51c06a6c55c046ceeac0274e31c0084473bff8a186bfda3c1bbfd45c90bfd31538bfc6cae5bfb893d8bfa24827bf7843b0bf73271cbf606ff1bf5ee9ecbf594caebf53cbcebf3c4f9dbf394c8abf24023cbee43c79bedfde66bed5b13ebec40b9fbeb22b4ebea7fe26bea14e8dbe9b135fbe8cbd42be8906b3be82b833
  | 6, 34 => 0xca4667b6ca3c966cca2fed42ca249fbdca2333a5ca0fb238ca0c0e34c9a1bb8cc97862f4c96798a9c965b81ac92e5a69c915a952c911fa5ac90ecb19c8fa7670c8f64adac8d8d4a1c8c5af75c8bc52f2c8a78a0bc8a530c6c87da6f5c85b7a1cc8599325c7cf0ae3c7ccb96bc75f6680c75df2a1c756dc3fc74f9a2dc74e15e2c7480a8bc7339436c72ebb62c7239df9c719fbe5c6f7aa9dc6e59fd3c68f902cc665b04dc661bd23c656c73bc63a902bc62774b9c60bf46bc5e95d64c5d9dcc4c5c996f4c5b19e05c5a50e39c586ccfdc582c262c52e5041c52b8d99c51de0f9c50857edc505c3fcc4ec3735c4b5904fc466cb03c4609beec4229071c41a3871
  | 6, 35 => 0xcfc5e56fcfc16f8bcfae0c5fcfa739f2cf9f8124cf3b72c2cf04831dceec66a9cedfec67ceded3f6ceaeed96ce483e1bce418891ce29a03bcdef9b76cde34646cddd4cb9cdd6e7f6cdca2104cdc8d951cdb46c63cda79629cda363e3cda20473cd8e295ecd89f3e5cd865c86cd747498cd59d6a9cd4dd87bcd3e6fe8cd2fe4adcd22d55dcd17d14eccbf8439cca49ae2cc9dc256cc934b81cc880d76cc4ba5c3cc431f08cc382207cc2cceeacbee1dd5cbd284a7cbcf825dcb86272acb6342e5cb4f1c57cb3b1e99cb211e44cb002f57cafdc767cafa9e0fcacdeb42cabfb3e9cabaad23caafa17dca8acc27ca7f3bc7ca7c1247ca7525c2ca6cacc4ca5e0f27
  | 6, 36 => 0xd576a15fd57384d1d56afe80d568f122d55fcbbbd50839f5d4ac0825d49c18a4d49a0465d497711dd462a8d3d4550c1ad451fe0ed44fa7bcd411090cd40fb319d3cd6a3cd3b116d4d3acc00ed3ab94c7d3734fa1d36a38e6d3677577d351351cd2d45f1bd2c174fbd28f5f49d27dcee5d24f950dd22b3bbfd21083e8d1f2b28ad1ce41fad1cc1e74d1c0c716d1b055b6d1a59703d1919206d18d34b0d188fbf6d170228fd16c4c23d146ace6d13e5195d137aa71d0fee824d0e010e3d0db2272d0d42008d0c9f2e0d0c2b9b5d0ba86d3d0ada408d0a059b8d09ece23d09da13fd09ad762d04a24bbd03fe5cdd0182cc7d0065e76cfed1849cfd5e799cfcf5c4a
  | 6, 37 => 0xdb921281db78befcdb6f16d1db584bd2db56afd9db49c097db2ad9ccdb17b322db08e546dac67e43daae83f2da852d94da15b671d9fb1abbd9ed9c2dd9aee871d97eb3ffd9754d15d96540d7d963705cd9626edfd94d9a70d9360f9bd9165bb8d8dfbc1cd88b84eed886c963d87d18e7d8795f5dd85ecfedd85cc6f1d846480fd828bbf4d815ce16d80c3aa0d7d381ffd7a24e98d793c3a8d790a898d7726f3bd76e1dd7d74349d1d73ecdf3d71ae720d712b110d70e21edd70acc2ed6fa9361d6f5bf76d6f1b4ebd68c59add661eddfd6413df5d63a014bd6230e61d6054efbd603246dd5fbbf08d5f29012d5e404d7d5dd5430d5dbf536d5af0ae0d586df67
  | 6, 38 => 0xe1299fb4e1240f60e113011fe10475e4e0b6c351e0b5b035e0aa01b6e0a47800e0a422f5e0a223f4e07e4a10e07be27ce066e065e05ea37ee0471b81e028000fe0250bece022f78edfe3fb3ddfac876adf8d7722df7dc053df7a3fdadf6bf442df63297edf505e80df3271e3df218aa6defb2349defa99c6dedd4405de9a6856de946700de8be18ede7c1911de580d5cde53ce02de2e9ad5de22ae20ddf37734dde4d41eddda9a55ddcbf7c6ddc1ca9eddbe0f3edd91c0d2dd60083cdd49ed3bdd2167b0dd1e6aa6dd161f0cdd008ecfdceca884dca7b929dc9000a8dc8dba5fdc7818dadc638403dc22729cdc0bd3e6dbd2478cdbd0ac32dbbe23a5db953b2d
  | 6, 39 => 0xe7503a85e73a8477e7350657e7149417e70df89de70b88c7e69cebc4e691d86fe633d007e62a96a5e61ed214e60ba5a5e606fdcee60553ade604fa66e5f5c025e5f5ba6ee5f1122ae5c1bdc1e5aef5f9e58fac81e55e6c17e55ba94de532df29e5256ed9e5099816e4eadcb9e4d12f08e4c8e0f5e4ab69ebe4947459e4816c8ce472da30e464a351e45a5eece3fbbb71e3c5ed0fe362ad81e35a0d49e3223ca9e30b857ee2c36744e2a0f3ede28c80f4e2731c26e26cca0ce26ca4a3e268ddb6e261b03be24d5e0ae23aba35e23620c4e226a750e1e58622e1d709dee1d4b37fe1a10083e16f6454e15fd599e1542f4ae1527247e151a343e150164de12f9f5b
  | 6, 40 => 0xed5e4e80ed5d6a5fed40392ded2d4843ed103450ecfadc79ecdba69beccbfec4ec554b22ec4c6cd6ec29cb9aebfd6c79ebd407d7eba7ccadeb7d653eeb65d430eb64af83eb3c4f1ceb3700c6eb3609fdeb34f684eb2954e7eb0cc083eae60f57ead2948dea51983eea4e20edea3ce8aaea30e2a1ea205404ea132410ea0464caea0252cdea019387e9e69f02e9cbaa67e9c0add9e9befb21e9b5abb5e9ac1208e9865d90e981b7c9e9704e97e94def83e90aee01e8f229cfe8a955ebe895a9bbe8857142e86327e8e85596f2e8516f29e83cab41e8395832e82c83d8e82a84cee80f9f46e7ca750ee7b8e3a8e7a7fea0e7887dade781a652e76f58fbe754ff16
  | 6, 41 => 0xf2892493f27f4c14f2572a34f233c8cff223c2edf216f43ff2067172f1f8ffbcf1f1b833f1dd428af1bc20f8f1acab21f1943f3cf191d1e3f18f169ff18def1ef1730fd0f14ee334f14575b9f1442962f13ae845f11c8266f0cf78f2f0c2c04cf0b770d7f09211f9f07fff48f058b655f0572a90f04e5873f04e0cb8f038fab5f02e8cc8f007646befffec6eefe64fdcefa17d4eef9827f5ef8e932fef7252b9ef6f37f0ef614ec5ef4b3768ef1c006aef0996a6ef01e63eeeeacf00eee6118beedf47b6eea09e68ee69431dee5863feee4de464ee3c3b00ee33d1baee23e64fee1f89e6ee105f90ee0557aaedc49ca3ed7f09a1ed7a7787ed70547fed5e6292
  | 6, 42 => 0xf7c9a0e9f7bcd9d2f77dc4c1f72bb60af724556ef713f685f6cf4218f6cadd4af6b9ebf4f6b5b98af69f0b20f6916d79f68e0da6f64a793bf641796ef6320cc4f631c326f62f25a9f6234d6cf621bd93f5f609c9f5f2353ff5e5e313f5d7acbcf5d56c08f5c4b9d2f5b3a886f5882134f55e97d9f55d4f56f55bb06bf554955df553222ef53f2dcff526a449f5085457f4e68f86f4dd7204f4c00658f4ae0c01f4aac3aaf4a9adeef49f80c6f4863e36f481fadbf47aed88f45ea4d5f45458cbf43c0e9df41eeffaf3fd06a0f3eeb661f3cb70fff3b884e1f3a8ed96f393668ef3869832f3655171f33d87a8f3335a80f32b67d7f32b0cbdf31bcf12f2d4742e
  | 6, 43 => 0xfd2b5a92fd212673fd131a48fce34b13fccb11c7fc656428fc42efaefc3eceeffc30d78cfc154aa2fc10c2effbfea8c6fbef4f68fbd34e30fbbf523efbb660e7fb9e7f6efb7c5932fb4a7617fb48b8a8fb3d82d1fb00052ffae3be9dfa9d3682fa9a1194fa673c13fa20ce0ef9ec6150f9e8033df9ddd615f9cca43df9c61bf8f9a81672f989be98f977061bf9766c8ff9592c6bf94f4bb5f93e2df9f93803aff9374fc6f90979f8f904e177f8fc723ff8e3e8daf8df00bef8d80932f8d7dc64f8d1f97ef8cb3066f8aaa4eaf853365ef851c4f1f84c2d51f83a8943f839d3d8f8398760f8341dddf8340c2df82154b8f812c97df8012445f7fce055f7db67dc
  | 6, 44 => 0xfff08f44ffc29d9bffbfba54ffbdcb53ffb1e0e2ff424af4ff3115d6ff2807a8ff20e037ff086d62feefa3f0feec0836fee66449fe831f6bfe74ba7afe6ec344fe56ebb6fe46eb0cfe239797fde2f2abfdb43bc6fda6081ffd930943fd849c55fd3ceede
  | 7, 0 => 0x15d23954159a99cc15598f471556ccb014c5217a1480e6e813b11e11139e33f1138de7e01360e4ee136034c8133e53aa12c9f09c129012fb122eb3f7119da21d10b48ed6108327ba103c0c78101fb41a0fd859330f4e90a50e535d710dbd8e220d1cbd9d0cefe9c90cc787bf0cc1522b0cb076480c86c5d00c71b8170c6c3bb60bae98a50b9c72df0b10e4040b0a39750b0842c609b2f646096b542a093d98dd085cd63e084a22e507b90b6507338ea606bba5ad0676b4e1066c75ac0623217c0622d9a505fcac13056f38e7055239930532d7d9047dfe24041748b903bc08e10324d9790319c19802e90b090255415202082aad01d5b8a600908fe8005907f8
  | 7, 1 => 0x2cfbb4a62cdafb532cd8dda72cb01bd12c79dc412b9233b52b2adfe32a6ff5e12a1f67982a1bd240290dee6d28928e9e289126b32880cba5281bb13327ddff6e2751fe082721ad53265e893b254a3a1424fe2ef524b8609f244404ce243ab94f23e28a7422f649eb22f24b1822e8123422c5beb220875f1a207de36c205aa64420526c431e5ffe461e1771bf1e158d5b1dc56a781db9ec4b1d9a5ab91d11c9101d0875811cc43aef1ca3b56d1c6de3081c560ed91c5425831c319ac21bf472181aa4be2d1a9aee7c1a928a1e19d965a819d6179b19992de3194081a118669107184a1797182c9dbb1813c5981752e75116843c33160ddf1e15ef509b15e75370
  | 7, 2 => 0x4107d88840cc0a18401334393ff3b0c23fbf4aca3f39ce0b3e441ae63e2e854a3dab42943d90797e3d5aab113d259e033ccba6203cb2cfde3c8566e03c46a09c3c387ba23b51cf553b24eefe3a2294073a0fea673a0e6a1239f22e5239aeb8e8397dc42839344cac38927606383f62ba382f77c737e6558f37d9d84437b8a277377841df3740a3d83715366e36eb759336963e3e36526a2535a2394d358cc69835838daa3567ee8d3545524b350117b934be64a03447ec9334314ee233792c0232fb7fcd328a828731fc0de731d6e11f3132d034310ccbde30d5e2a530765a473001f7392f7c8d622e9521ef2e7bce1e2e001c3d2d5ee5462d53435b2d22eade
  | 7, 3 => 0x51c9d139514beb6b5134fe0c50e86c6850d78257509a5ad5509347c5502b08da4fc37eee4ecc63e14e6626c94e077e694ddf16174d23a5594ce237434cc3ba9f4cc214174cb0d07f4c3208264c30f4b44bbeb15c4ba3b8a54b860d684b83592c4b44314f4a8fb53c4a274a224a0b58d049e2d91f49c90f4349b5260749b2888b499fec0b4984cdaa4957b768493e8e8b4912bf6f48d2d71748bace3b47f8e9b747252b0c46d9ab2e462298c046143c894605dc0045a555a24538917044e0515244cd673244af0f6d4474e55e4459b3f0442533d743fd31f6438d8a704387f8fa437c14c64371926f4356d0bf42e4d65542ac4bef426261c0412f39fe412dbddb
  | 7, 4 => 0x6abdfa62697146236968fb516960e11468c14faf68b2219f6814ce7e67b48462678fbd6666e5d74166becfc0668ffec56641bd6a65608223652a5a3f64590dac644f65d9643d7c71641c030963d387c9616c54a76104be5060af112660830813602940725f77f2d15f76dc005e5645035da1bd675d78d1685d253cfa5d046e5a5cff4ec55c7faa3c5c5a13245c2670d65ad742345a9eb7ce5a3ad8585a0d254059f9c10258a27f90583fb40c571fb21256db778056663dab564217955636495355e81f5e554b25f155070ea654ec248b54a55a16548f34c0545a64e853918ac253642a4153146d29529225305291afe2527c3eb851f7845151e8250851dec7ec
  | 7, 5 => 0x8118fed480f2b22f808f4afe80604a0f7faca8a77f00fd917e3f38e17d3ed0d57ce380927c9cf3557c894fcb7bd9e3f57bbee87d7baaef507aaea52f7a3b16097a23c8ec7a1c6bc579ce16b779264ee278e11b1878bfe4dd78a0d223781eaa3477f7089a77d58648776947df774d54a0771c029e770dcff176f1473676b6a927765a2e897620acd975dd03c175c9d65f7553757e74fa532974d9390273756e2a732b2e6373122a0e72b265a07277b522724a020a71dd253e71b96b8571756e7e70f429d070df00497031a75e6fdb358a6fbbfdda6f8234b06e58a98a6d987af46d4b91b06d43eb706d07571e6ccbfc3a6c4685b86c41a3a56c378e476b24bb52
  | 7, 6 => 0x9291e65a919306f6914e67da90c8eb1b90b84948902d9b1d9004a7e08f6cd8948ecce2e08e4136dd8dee5ec38ddc32168dc169008d75602d8d6433778d4aaca88d348ffa8d24b1438d09502f8cffa9288c80ee928bfbee338b9d87228b6e00648b11bac78b06a4688acba3c58961a2e3892103478917adf688f4a5b088e695af88d61b7c88b0ce1d8874f54187f50b2687c3bb4d87c153d98782eb1a876487af8710b8b586a2a8e9865d174d8644905d863adb15862d61ee85e656ce85e5557c858d4e768537995484eafdf6849ab377849563ce8435509a8425940683e0393983affe038359553282c3506181db218081911449815f13d5811ee54c81192927
  | 7, 7 => 0xa84184aaa8113b9da7f55abba7d297c2a7827537a721d1eea6b295c8a693548da691a1dfa684cd8fa66e5b36a646568ba61f418ea5e981f8a59e925fa54a2ad5a5265dcba4d15795a4796afaa3438132a320f671a320ed79a31e5d6ba2fcc8f3a2a4eb57a259229da181e5cda074dcc4a03251a4a011bcdc9fcc82039fc759889fbdec909f94fe839f3b15ab9f3a29c09ef9d0bd9eb06a309e9c82e29e76a54e9e70225d9d8b0db99d66c1889d0800399c88fbaf9c50ee849aad10139aaab3ec9a49eb4b99ce735b99915d5d990b950698f7c7079840066897fd11aa978b969d9712993596d9200a9542fd2f94cb457c945214e9942461d193b1546b932bc599
  | 7, 8 => 0xbc2138b1bbfad706bbdcfe1fbb6075b4bb60693ebb273ed2ba8002ecba4d23c9ba438066b9f7fe08b9e44ad1b9a1e78cb9237e6cb9097ee3b8df43dab884762cb770231fb6bc81b7b692f57eb629597db56483dbb53bf8dfb52090c6b4e67995b49b410eb3a49f9cb378ecb2b32eb265b2ebac88b2983c36b256343db22ed534b207f2a7b1be7e3fb0c62442b08954d7b015ebc9aff53364af5e8217af5378cdaf17e840af11787aaec82196aebc2f10ae938b6aade60576ad7fd9f9ad013c87acc3d182acbccffcac55a121abee3135ab3598abaad909f3aa7df487aa50416faa1596b1a9d15c1fa944f8aea91d1ed4a8f52612a85510e3a854fae3a849c164
  | 7, 9 => 0xcecb8dd2ceaeed96ce61ee99ce29d727ce1bc55ccdc890fccd675146cca22f13cc3f9d05cc376f60cc150069cbb5c97ccbb44919cb7fcadacb6c4f6fcab863c4ca6452c4ca500c8dca2333a5c9fa5e86c982a3ddc980b6d8c98043b6c9120a05c86c584ec852c893c776cb1ac72ebb62c704fe60c6b6e2a0c61461b3c608f615c59736ebc52e5041c51de0f9c4ba4b73c414f9b2c3de4053c3d3b4b6c39f9de7c2f066bbc2bc1813c286d46dc277ad05c15cbc5fc13a23e9c0cf4e45c091edadc02e3cbabfe7c69abfe5e82dbf686c20bedaaec0bed5b13ebe9feb04be96742ebe4da12bbe2fff87bdc6ab57bdb0ca75bd92b21cbd6a5841bc24559cbc242d2b
  | 7, 10 => 0xe0e6a766e067f7e2e047c40fe023bd50dfbedb0adf7d7bd3df6a64bbdf53f479df242f62de9eb2a3de7c1911de61b443de11d1e4ddc1ca9edd2167b0dc9fb15adc6cffa2dc3b21bcdc0eb7a8dbbe23a5db921281db49c097dac3b137da30c689da144db3d9dbd9ebd9d8b611d9734eaad924f481d91fc104d8e94654d783c0c4d77b8703d774728cd70ee1d9d6ee0c7ad6dac616d65b8509d654fcc3d6174a77d51f57ded50839f5d49c18a4d48566dbd462a8d3d429ab9bd3f79d20d3cbf8bed3afe6cdd344e2acd2a81be4d2a7be3dd1f5a638d1ce41fad1a59703d195620ad0c9f2e0d08383e7d073e3d2d031257ecfb83b74cf66dbd1cf3b72c2cecdede5
  | 7, 11 => 0xf553222ef4a9dc6cf4611808f45f6b81f44aba23f3eeb661f3bf4980f34782eaf32b67d7f223c2edf21592dbf1f3081af1998e53f1023455f04e0cb8f0345e05f027f4b0efabaa76efa17d4eef7c2e9bef5a6810ef4bbea3eef6b1dceef5de98ee96dd32ee23e64fedaf34a6ec4c6cd6ec3479eaec22ce5febd407d7eba36d6deb615924eb3c4f1cea44239bea3baf86ea2d285aea0464cae9cb4de3e81fb2d3e79edf37e738da94e6f05759e6b35dd5e63c5f15e618d89ae594c036e5935bdbe586195ee54f2149e504d531e4cd3ddfe45a5eece3f4709ae3e4f89fe3d65841e2f10b05e26c4d74e2142fd6e187f9dce1750fbce12572cfe11be7c2e0fb6577
  | 7, 12 => 0xffed2374ff617a14ff200b7aff0b3dc5fee98d94fee66449fedbd98dfddfcd75fdc6bbb0fd131a48fccb11c7fc9e10fefc6952f2fc0d1197fbebdd0afbdf5e7ffbd3f4b2fbabc812fb7c647dfab3f2b8faaf76f7fa6fb826fa5125a6fa3c4818f9e645bef901bbaef8aaa4eaf8982d12f877b20cf84c2d51f7fbb7d4f7d92d13f79304e2f7466058f6d947e5f67a467ff655e143f6282e2bf5d7acbcf5cb2243f5911e50
  | 8, 0 => 0xdb49c097a34381328b06a46882c350617aaea52f2cd8dda7
  | _, _ => 0
def cutHints : Nat → Nat → Nat
  | 3, 0 => 0x848820010d105
  | 4, 0 => 0x18a2054c42480a8062901000c9101a6212405454008068064900d348420000000010c53108000000001801091010021a20b493008029882900a04802000020a2040042441280629010000000300190206004344140084882001091040021a20a004244100064880801091040020a2040043441698849010010d1050021a20a004244100000001d3105201002122080043441400848825310520100000006004244100082081d00c92010000000e004244040084882000000080000000c004144040084882001091020021a20a004344140086882d00c9201a018a4040042441000868828010d1050021a20a004244100084882500c9201
  | 4, 1 => 0xa4a004040043441400848820010d105
  | 5, 0 => 0x8000000040000002540c52000000000c000000180000002d1081200000000020000001c0060081000c0101002122040000000400000021044020000180202000000200000000000000000000000200000020000000080105102a29804000000000c0000000800000020021220200424410000000400000003000000020000001c00828808000000500000010000000180082881001091020000000600000020000000300000004000000000042440400000038010510200000010000000040000002801091010021a20a000000169a8210000000005a89884000000001400000038000000700000010003244040000000d20c5200
  | 5, 1 => 0x100000001c0064081801041030000000000000010000000180000004000000080042440800000008000000600000003512108000000002000000010000000a0000001c000000200000003001922020043441400000024350c2000018a2040042440400000018010510200000004000000100000001800000010000000c004144080000004000000080000000800000010000000400000005002122040041040c0084880800000030018a205403148000000001800000030000001000424406926010000000003649904000000002000000008000000500000009512008020280100001091026098040140314800000000200000001
  | 5, 2 => 0x20a2020041040c0000000800000040018a20400000010000000180105101001922020000000c00000020000000100180202000000140000004524c0200000000020000001800000030010910100212202004244040000001801091010000000b01400800000000300000007a8980400000000080000004001041030000000a0000001e88409001044020000000008000000180000002800c81030000001000424408000000000000008000000040000000800000040000000200180204000000100000000544c4200208804000000001e9a82100000000050000000a0042440800000020000000400000004000000180000000c0500200
  | 5, 3 => 0x8000000169882900800000030000000a0041040ea060900000000020000000ac13008000000004000000080000000200000020000000180109101000000040000001400000008000000200000002000000100000002800000000000000e0032040c00868828000000000000008000000180080080904402000000000f4c20480000848810000000684a104000000001c0000001d408520000000010000000180064880d048420082a084000000001a90629000000000200000000003244040000003d010d20000000008c53108000000001000000020000000c000000140000001000000010018a20400000004000000400000008
  | 5, 4 => 0x1000400406a240100104402000000000c000000140000003c15042000000000a0000000c0000001800c8103000000040000000000828808000000200000004004344140000002001091020000000d4c41480400828815010d20000000008000000069a821000000000286a184000000000aa2601000000000700000002004144080000004000c010200000008000000080000004000000030000000a812008029280100000000010020a20200414408000000400000001002122040043441400000040000000300000002004144040000000d408520000000003502048000000001800c51020000000400000018000000200000007
  | 5, 5 => 0x1922020000002280629000010910100000008000000040064880800000080021a20a0000001c0000003000c9101001922000041040c000000280000008a6908400000000000000002000000010000000c00000016a240100000000060020a202003244040000001801091020021a20a812008028242100415042000000000600000014000000300000005000000020000001800848820000000700000003513008000000002800000040000000e0031440298849010000000200180202004144040000000000000020000000400000018000000451081200000000020000000c00820818000000800000008000000080000004304c0200
  | 5, 6 => 0x21220540314808008288153109202000000080000000c000000080000002a8988400000000161a861000000000700000010003244040000002540c12000018a204000000100000002800000010020820751300800000000080000006000000080043441400648808010910100000006000000040082081801051010000001000000012a2401000000000142908400000000140000003000000030021a20a0000001800000000000000884a10400004144040000000800000010000000c000000080000002500c520260980400000000040000002800c9101a8988400004144040000000800c8103a2212400000000200000004540c5200
  | 5, 7 => 0xe0042440aa040900000000080021220951210800000000380109102000000060041440800000020010d105000000060000001000000000010910200000002000000058a62100000000070021220200000020000000100000004000000020000001000848821044020000000005513008000000003800000010020a203502148000000002800000050000000c000000140084882000c01010000001000000006928010000100101000000100000001c0062881000000010021a20a00000020000000380000002000000100032440400648808000000800000008000000080082881000000036298840000414404000000080000001
  | 5, 8 => 0xa89884014c414804004088000109102a2980400000000140000001001051010019220200000022a060900000000030000000951200800000000180000008a890840000000000008008100000004001902060000001482201000010910100000003403148000084881521052000000001000424408000000453484200a09084000000000c008008100000005a49804000032440400000010000000140900401503048000086081000000010000000a000000040082881500c52000000000800000012a06290000000004000000040000000482201000010510200000005414208018a62100304c02000019020600000004006288100000002
  | 5, 9 => 0x40032040c0000003800c910100000002004144040000003534842000019020600000008000000000000001000000000000001400000032048020000000010000000180000002800000050000000e0000000ea240100000000060000000a000000040000003511092000000000e00000000000000200000004002122020000000800820818010410300000008000000140000001510812000000000c0000001c000000400000002000000020042440400000028000000200000006000000200000001800000060000001000314408008288150484200001022000000000800828814350c2000000000400414408000000100000003
  | 5, 10 => 0xc000000180000003800c0102000000060000000800000040000000400000000000000140084881314c42000000000400414404008288100000005a018a4040000000c0000001800000020000000a003004080000003000000020000000485210800000000100000008002122034940080000820818000000500212208000000040000000800000080000000f0541080000000019044020084a104000000000c0000000544c02000000000e0000001c0064880000000020018a2000042440800820818000000700000006000000128062900531012000020a202000000200000004000c51020021220400414404000000180000001
  | 5, 11 => 0xe00000010000000380000003a6a08400003244040000003800000060000000400000016a24210000000005a2980400004144040000002800c81030000000c0000000800000020000000664990400000000200064081800c5102000000040000001c0000001104402000000000800314408000000100000007a49804000041440800848810000000600000010000000040064081800000050000000400000008000000200000002a018a4000000001c00000008000000500000003502048000060080800000050019020600000014000000200000008a69084010942080000000008010d105000000080000001c000000300000005
  | 5, 12 => 0x348314800000000321484200000000040000001800628810000000100000002000000100000001800000040000000a00000020008208180000000002122040000001c00828809044020000000002003004040000003531012000000000a000000100000001000000020018a2040000000800848820000000800192200000000100000002544c420000000002000000200000001d24c0200000000000000001c0000003000000020000000a8120080000848811044020000000004000000140000001000000020000000600000014000000400000007000000054c2048028062900000000080000000800000020000000080000001
  | 5, 13 => 0x6000000140064081800000060000000d44204800000000280000002000000020000000800800810000000500218202000000080000000214842000000000c0000000400000028010010280a0040000000010000000380000004000000060000000400000000000000400000002003244040000002800000080000001000414404000000380000002000000040000001e906290000105102002122034420480000000020000000300000004004304080000003314c4200000000020000001c00000028000000220880400000000040000003800c5102a6908400000000080000002000000050000000200000018008488200000006
  | 5, 14 => 0xb4c20480000600810000000200212203494008000000000800000010000000f502048000000004535042000020a20400314408000000390440200001902075130080000000018000000300000000004244100000001800c91010000000400324406884090000104103002122040000000c0000002800000080020a203502148029884901001091010000000c00000010006008080000002000000000000000c0082881000c810300192200411008000000001001051026499040000000014000000400000005208804000032040c0000001000000000000000200000004000000200000008001922020032040e928010000000008
  | 5, 15 => 0x1000000044150420000212203493008000000000800000040000000a411008000080080800000040000000a000000200000002000000020000000800000018000000380000002208804000000001c0062881001041030000000800000004008288100000004a89084000000001800820818000000100190207484148000000004324c8200000000114d41080000820818000000200208207513108000064880000c8103a69084000000001a8086900500c5200000000040000000400000025150c200000000080041040c0082880d4484200002122080000001e9880900000c51020018a204852108000000000d00c9201
  | 5, 16 => 0xa2102400000000040000001800000010020a2020041040c000000080109101a019240200424408000000400109102000000100000000a88849000000000400180204003004040084880800000010000001101400800000000280000004a6908400000000100000001000000080020a202000000100082880800000000000000b51210800000000300000008000000014420480000628800010c10100192202000000100000002800000070000000c4110080000000035210520000212208000000140000000800c81030000000a00000018000000280000000000000094c2048000082881540c5200a890040145300800000000400105102
  | 5, 17 => 0x600000002806490080000008a4a00400004144040000004000000040000000800000014000000200000007000000000041040c00000028000000520880400004144040000002800c510200102200411008000000004000000020000000c000000080000003000000050000000e004244040000000a04802000000000000000018000000400000004001902060042440a926010000109104
  | 6, 0 => 0x8000000080000001801001000000000a0000000c000000400000004000000020000001c000000100000001002082060000001c0000003000411000000000c0000000c0000000800000060000000e000000000000003800411000000000a0000001000000010000000500000006000000100000002000000060000001000324400008488000000000000000040000001400000028000000100102200004304000000003000000080000000800000018002008000000004000000000000000c000000280000000000000000000000400000030000000464990400000000080000000800000030000000200000018000000200000001
  | 6, 1 => 0xa00000018000000080000004001922000000002000848808000000100000002000000080000002524c02000000000a00404402984090000000001000000020000001000000010000e10000000008000000140000001000000080000000c0000001c000000080000002000000060000000c000000280000003000042000000001d0a42100000000030000000200000004000000300000002a818a40000000014000000200000008000000040000001c00200800000000700000006000000000000004000000070000000e0030440000000040000000500000000000000180000001000c0100000000040000000c000000100000001
  | 6, 2 => 0x60000000c00000030000000600000006000000180000000540c52000000001000000012a26210000000004000000040020040000000030000000600000006000000100000001000000010000000200000008000000280000003000000034420480000000010000000300000006000000000000000800000020000000200100400002008000000006000000000000000c0000000800000040000000c00000004000000180000007001882000000001c0020880000000050000000800000008000000200000001002122000000000c0000001000000010000000e001044000000001800000020000000600000004000000380000003
  | 6, 3 => 0xe000000040060880000401000000000c000000040000003000000070020a2000000000c0000003800000030021a2000000001400000030000000300000006000000200000003800811000000000e0000000c000000080000006000000080000001c000000400000004000000060000000800000010000000300000006000000180000001800000040000000c0000000c0001080000000050000000200000020000000280000004000000090d4308000000000800c5102000000060000000800000010000000460980400000000080000004000000080000000a0000001c0009080000000000000000e0000000c000000280000002
  | 6, 4 => 0xe000000000000003800000000000000e000000040080080000000000000000e0000001400000030000000200000006000000040000000000000080000000200000008000000280081100000000060000000a1a86100000000020000000800000014000000100040100000000040003840000000028000000760980400000000140000003800000000000000e0000000800000018000000400000002000000040082880800000010000000c0000001000000000000000100000002000000100000000000000010021a20000314402a0629000000000200000000000000029280100000000020001420000000014000000100000002
  | 6, 5 => 0xe00000020000000280000003a81024000000000c00000008004110000192200000000040000001800000010019220200000004000000300000000000000040000000c0000001405002000000000200000004000000400105101000000100000000c000000080000005000000020000000c0000001544c020000000000000000000000000000000010000000a000000040000001000000040000000e000000200000001800000080000000000000010000000080000005000000060000000c0000001800000020000000c0030040000000038000000000000000000000180000000800c41000000000800000008000000200000003
  | 6, 6 => 0x18a2040000002000000010008510000000010000000180000002000000010000c2000000000c00000038000000800000000000000180082080000000000000000c000000200000003000000010000000e000000100000004000c5102000000060000001c006408180000003000000060000001c0000002000000060000000c000000100000001000000010018220000000008000000180000002000000020000001400000038000000600000010000000000000001800000040000001000000010006008100000003000000020000000c00000040000000186a18400000000080000001000000020000000c00430400000000100000006
  | 6, 7 => 0x600000014000000080000008000000020000001800000008000000684a104000000001c0000000800121000000000000000016908290000040100000000060000001c0000002000c91000000000a0000001698809000010c102000042000000001c0000002800000020000001000000010000000400000007000000040000000c0000000800000020000000e0000000c000000100000002000000020000001c000000180000000000000040000000c0042080000000020000001000000004000000280000001000142015130080000000018000000300000008000000168086900314c42000000000600400400000000200000003
  | 6, 8 => 0x822000000000c0000002800000040000000200000008000000380000002609804000000001000828808001210000000000000000140000001800000020000000a0000001c000000300000002000000054d410800000000200100102000000040031440aa260100000000020000000ec53108000000002800000050000000600000018000000280000001000000020000001400400800000000500000002000000180000000800000020018020000000010000000280000004000000060000000400200800000000000000006000000000000001000000060000000200000008000000300000000a89084000000001c002008000000008
  | 6, 9 => 0xe0000000800000020000000100000004000000098a621000000000800000004004004040001080000000020000000e0001840000000030000000200000002000000040000000800000030000000c000000100000002000000010000000c00000018000000400000007000000040000000800000008010410300000002000000100000000800000050000000200000008000000180000004000000020000000c0000001000000030000000c00000000008288000000002000000020000000c008088042508200000000020000000c000000300000001000000080000000c000000080000002000000000000001c0000001800c5102
  | 6, 10 => 0x8004344000000004000000030000000a003104000000003800000020000000c000000100062880000000050000000c002044000000002000000060000000a0000001c0000001800000060000000c000000200000000800000040000000400000008000000000000002a6202400000000200007080000000020008020000000008000000080000003000000020000000c0000001000000020000000600000006a06090000000002000000040000001800000040000000000202200000000040000001800000000000000a0000000400000018000000100000002000000180000003800c01010000001000028400000000080000004
  | 6, 11 => 0xc000000080000001000000040000000c00000014000000280000004000000020000000c0000001540c12000000000800000000006408180000004a8900400000000040000003000000010000000c0000000c0000000000000040000000c0000000000608800000000300000002000000180000004000000000000000e000000180000002800c91010000000200314400000000000000004000142000000000800000030000000100000002000000200000000800000040000000800000014000000180000000001802000000000800000018000000600000008000000180000002800000070000000200000004000000100000003
  | 6, 12 => 0x20000000c000000380000008000000060000001800090800000000800000002000000180000003000000000000000a0000000000000010000000400000004000000040000004001041000000000c0000001400648800000000200000002000000040000003000c5100000000100000000800000005108120000000000000000100000004000000040000000b5120080000000000000000200000010000000140000000800000030000000400000010000000000000001000000040000001400000028000000400000006000000200086080000000020000000400000010000000180000007a418a40000424400000000200000002
  | 6, 13 => 0x212200000000040000000000000050000000c00000000000000080000001000000114d2108000000002000c910100000004000000000000000800411000000000e0000001c0000002000000000000000a000000200000001800000030021220400000014000000100000004000000080000000c0000003800000010001c2000000001000000030000000100000006000000040000001000000080000000600204400000000080000000000000040000001c00000010000000200000004000000040000003d11092000000000e00000008000000000000006000000020000001c0000004000000040000000e00000000000000100041100
  | 6, 14 => 0xc000000100000003800c910100000008004204000000001800000010000001000048400000908000084100000000060000001c0000002800000000020a202000084000000001000000070000000e000000140000003000401000000000600000020000000180000001000000100000001c00000040000000000014200000000140000004000000080000000e00000004000000300000003a018a4000000001400050800000000200000010c53108000000002000000000000000e0000000c0060080000000070000000c000000040000002800000010000000e002144000062880000811000000001000000014000000400000003
  | 6, 15 => 0x60000000c0064880800000080000000e00000004000000180000000000000000000001800000038000000000000011403148000000004000000030000000800000000000000280000006000000060000001c0000002800000030000000a002004000084881000000020000000a000000140000000800000030020a204000000180000001000c8103000000060000000c000000121484200000000054d2108000000000800000040000000c00000004000000080000003000802000000000c0000001000021000000000200000010000000300000004000000040000000c0000000800000004090040000434400000000100000004
  | 6, 16 => 0x21a200000000000000002800000050000000000000008000308000000001000000060041440000000008000000300000004000000180000004000000070000000a00324404000000380000000000000068521080000000038000000100000008003144080000003000000030000000e004104000000001800000020000000e00000004000000200000008000000040000000400000010000000500080200001004000000003800000040000000a00000020000000000000008000000060000000c0000003800000030000000c00000008000000180000001a61024000000001c0042080000000060000000b4c204800000000100000002
  | 6, 17 => 0x60000000400000040000000600000002000000140000001800c910100080200000000080000000800000020000000600000008008488000000005000000040000000c0000004000021000000000c0000001800000020000000100004200000000200000003000000020018a2040000000c00648800000000200000008000000080000003000000080000000400000020000000280000003000000040000001c00000010000000200000002000000040000000800000030000000a00000014000000180000003002122040000000a8062900000000080000000200000018000000180000006000000020041440000000010000a100
  | 6, 18 => 0x10000000180005080000000010000000e0041440800000030000000100000006c13008000000002800000040000000000000008000000080000004000000080000001800000020000000200000002000000180000002000000060000000c0000000000820800000000300000000000000140000001801091020010020000000014000000180000003000000040000002000000028000000300000004000000100064081800000040018a2000000001c0000000000000080000000a00000004000000100000003000000000000001c0000001000000030000000b494008000000001000000030000000e00000018000000280000000
  | 6, 19 => 0x40000000c0003080001001010000000c00000000000000280000004000000040000000400000008000000300000006003244000000002544c4200000000040000000c0000002000000070000000c0000000400000040000000800000005494008000000001800000050000000600000008000000300000006000000060000001800620800000000700000004000000080000000000000070000000400424408000000200000001000000060000000c00000030000000200000006411008000040880000000080000000a000000200000000800000010000000e000000200000003800000010000000400000018000000080000001
  | 6, 20 => 0x60000000c008288000000004a69084000000000c0000002800000010000000c0000001800000008000000100102200000000180000001000000020000000d4930080000000022048020000000004000000000000003000021000000000c0000000c000000100000001000000050d4308000000001800000070000000e0000000c000000100000002000000070140080000000008000000700192200000000080000000000000060000000c00000004000000300000003000000020000001800600800000000200000008000000200000004000411000000000c0000000c0000001000000050000000800000020000000200006100
  | 6, 21 => 0x40000002000000018000000200000008000000040000004000000020000000000000008000000180000003002102000000001400000008000000800024200000000140000003800000080018a2040000000c00000015448420000000000000000040000003800000040000000e0000000400000028000000000000000000000180000000800000070000000c000000080000000800000040000000d4031480290829000000000700000006003144000000003800000030000000b5020480000000008000000300000006000000040005080000000040020820600000010000000380000004000000060000000c000000080000005
  | 6, 22 => 0xe0000001800620800010410000000010000000200086880000000020000000200000018000000100000007a420a400000184000084880d44c020000000008000000040000000800000070000000e0041440800000000000210000000002000000100000004000000050000000400324400000000400000003000000080000001c00000020000000300000004852108000000001800000020000000c0000000c0000004000000040000000400000010000000080000004000000040000001c0000002800000050000000a0000000c0000003800000020021220000000014000000000000001a810a40000000006926010000000003
  | 6, 23 => 0x80000000800000030000000200000004000000040003080000000020000000c00000000000000300000002000000020000000c0000003800000010000000a0000000800000020000000700000002000000200000000000000000000000e0000000c0000001000000020000000e00000010000000380000006000000060000000000000018000000600000006000000080000003800000070019020600000008000000100000001a890840000000020000508000000008000000020000000c000000200000002000000020000000400000010000000200180200000000000000002000000070000000400000020008288000000003
  | 6, 24 => 0x802000000000000000020000000500192202000000100000004000c010284a1040000000004000000080000000000000040000000c000000100000003000000020000000c000000200000003000000020000001c000000100109101000000080000000c0000000800000070000420000000008000000000000007000000080000001400000038000e100a6908400003004080000001000000010000000200000010006408000000003a420a400000000040000001800000030000000800000014000000280000005000000020000001400000040000000800000004000000200000001000000070010a20000000004000000000105101
  | 6, 25 => 0x75120080000000000000000000000002000000080000002000000060000000550304800000000380000002000000100000000800000018000000182a084000000001800000030000000642908401484148029880900000061000000c2000000000c00000030000000000000002000000040000003800000000000000d4420480000000040000000000000010000000080000000800000050000000a000000100000000800801000000000e0000001c00828810000000000000002002104000000003800000030000000c0000000c00000018000000200000000000000180000000800000020000000c00000008000000000000001
  | 6, 26 => 0x4000000180000002000000050000000400000004000000100000006000000000010040000000020000000500000002000000140000003800000020000000c004044000000000000000010000000400000020000000000000000000000100000000000000018000000300000007442048000003080000000050000000e0000000800000028000000300000002000000000000003800000010000000c00000018000000300000004000000020000001000000008000000400000006c932080000000000000000400000002000000180000002800000070000000800000004000000180000004000000060000000c000000080000002
  | 6, 27 => 0xc0000001c000000180000006000000040000001000000000000000500000004000000140000004304c02000000000a00000010000000080000003000000040000001800000030000000600000008000000080000000800000080000000a0000000000000010000000400000001493008000000000800000040020a20200000018000908000000004000000060000001c000000200000001000000040000000800000008000000600190206000000080000004000000010018220000000020000000200000003000000080000001c0000001800000040000000600000020000000300080100000000020000001e988090000000007
  | 6, 28 => 0x80000001000000020000000e000000080000002800000010000000600000010000000300000003000000080000001c0000002800000030000000800204400000000080000004000000040000000c0000004000000080000000600000000000000200000007000000020000000c0000003000000020000000c000000000000002000000010000000800000020000000080000003000000060001840000000028000000400000010001004000000000000000030000000600000020000000100000006000000080000000c0000000800000060000000a0000002000000008000000100000008000000040086880324c8200
  | 6, 29 => 0x81200800000000000000006000000060000000800000038000000600000002000000040000000800000060000000e000000000000001800000030000000e00000000000000380000005000000060000000c000000200000002000000060000000400808800000000000000002000000100000001800000010000000e0000000c00070800000000700000004000000080000001000021006499040000000008000000080000006000000020000000c0000001000000010000000e0000000c0000000800000060000000200000020000000200000003000000060000001c0000004000000040000000e0000001c000000100000003
  | 6, 30 => 0x6000000180000000000000000001c2000000000c0000002000000020000000a0000001000000040000000400190200000000040084880800c9100000000020000001c0000003800000020000000b4c2048000000000800000070000000a0000001000000018000000200000006000000140000001800000010000000e0030040400000008000000440900400000000080000001000000070000000e00000004000000280000006000000020041040ea262100000000010010a200000000100000001d348420000000008000000040000000800000010000000e0000001800000018000000600000008000000080000001000c5100
  | 6, 31 => 0x200000008000000080000001000000060000001c0000001000000030000000a000000040000000800000030000000a000000180000001800000030010820000430406a262100000000060000000e0000001400000015448420000000002000000000000001000000020000000e0000000400000040000000200000008000000200000000800000080000000d51300800000000100000001000000000000001c00000010000000100180200000000180000003800000020000000600000008008408000000007000242000000002000000030000000100000008000000000000000800000060000000c00000004000000100000002
  | 6, 32 => 0x40000000c0000000800000060000000600000014000000180000007000000100000000c0000001520c520000000000004144080000002800000010000000800000020000000300000003000000000000000400000038000000300000000000000140080080000000000000000e0000000000000010000000300000004003004040000000800000030000000e000000200000004000000010000000e00000020000000000000002000000040041040c0000002001091010010a2000000000400000030000000500000002000000000000000800000020000000200000020000000400000002000000060000000c000000080000001
  | 6, 33 => 0x60000001000000010000000200000002000000000064081800000010001c2000000001800000008000000200000006000000080000000800000010000000e0032040000000008000000400000004411008000000004000401000000000600000020000000100000001000000000000001c000000280000002000000060000002000000020000000200000004000000040000000001091010000000a000000040000002000000080000000c000000180000001000000010000000151310800000000200000004000000040000001800840800000000100000008000484000000001800000080000000e00000004000000100000001
  | 6, 34 => 0x400000020822010000000005000000060000000c00600808000000800000006003244040000003000000010000000400000018000000380080100000000100000000800000008000000264990400000000080000000c05002000000000a0021040000000000000000200000004000000200000003000000070000000a000000040000001000851000000000000000008000000000000004000000020000001e928010000000004000000080000000400000010000000100000006000000080000001520c520000000002000000040064081800000000000000c0000000c0000004000000010000000a00434400000000100000001
  | 6, 35 => 0xa000000000000003000000000000000c00000004000000380000003000000060000000c0000000800000060000000a000000100000004000000010000000a000000229062900001041030000000400000020000000080000002000000060000001400608800000000100000002000000140000003000000060000000e000000140086880000000000000000600000008000000180000003000000040000002000000030000000200000002000000080000001000000020000000a00000008000000080000006000000040000000c00000015408520000000000000000080000003000000040000000400000010000000380040100
  | 6, 36 => 0xc000000140000000d24c02000000000800000000000000400000001000000080000001800000008000000100000004000000140082081800000070001c200000000140000000000000060000000400314400006208000000006a810a400000000040000003000000030000000400414408008088000000001000000034c204800000000080000006000000020000000800000040000000600000006000000080000000800000010000001000000004000000054081200002002000000000c000108000000000000000020000000602801000000e1000018a2014d4108000000000800000040000000e00000004000000080000002
  | 6, 37 => 0x40000000c0000002d44842000000000c0000000000000028000000100000008000000100000000800000050000000c000000180000001001041030000000a000000200000001000000020000000c00430400000000000000008000000020000000c0000001801091000000c2014d410800000000080000007000000080000000c00000010000000100102200000000200000004000000080000000e0000001800000018000000300000002000000180000001000000020000000e000000180000002000000070000000e0000001800200800000000000000002000000000000003000000060000000e00000004000000400000000
  | 6, 38 => 0xa000184000000003000000060000000c0000000c000000280085100000000074d4108000000000800c910000000004000000180000000c150420000000004000000100000001000000010000000e0000001000000010000000800000008000000080000003000000010000000600000000000000180000002000000020000002000000000000000100000008000000100000000800000010020a205094208000040880000000010000000e0000001c00000020000000300000002000000080000000000000060000000e00000000000000300000003000000040000001c0000000800000030000000a00000004000000180000003
  | 6, 39 => 0x10000000300000005629884000000000c0000002800000040000000e00000020000000200109102a418a4000000001800628800000000300180204000000180000001800000020000000a000000080000002000000010000000a000000140000000800000070000000200000020000000100100100000000020000001c0000000800000030000000e0000000c0084880000000030000000800000004008288000000002000000044110080000000028000000400000006000000040000003800000060000000a00000014000000100000007a8900400000000140000002800021000000000600000014000000100041100
  | 6, 40 => 0x20000000400848810000000400000000000000140000001800000030000000400000000000000180000003000000020000001c00000040000000200000004000000040000000800000020000000a0000000c0000001000000010000000c000000000000000d3101200000000020000001800000038000000320880400001004000000001000000010000000200000012a240100000000070000000000000018000000180000001000822000000000c000000280000008000242000000001c00000038000000882a0840000000020000000080000001000000020000000c0000001800000010000000400414404000000200000005
  | 6, 41 => 0x60000000400000028000000100000002000000000020080001051010000000600008400000000200000003000000040000001000000000000000600000002000000200000001800000040000000600000018000000200000003000000100041040e0a82100000000050000000400100400000000100000004000000020000002000000010000000300000000000000040005080000000070000000200000008000000100000002001082000000000800000038000000200000000000000040000000800000070000000200000004000000280000002a018a40000000000000000080000002000000100000001e884090000000004
  | 6, 42 => 0xe0000001800000028000000200000006000000040000001800c8103000000100000000c0000001800000010018a20000000004000000380000001000000000000000800848808000000300000004003044000000000800000010000000a0000000c000000080081100000000020003840000000020000000700000004000000000000002800000040000000e000000140064880000000060000000400320400000000080000006000000040000000c008488080000003000000020000000c000000080000003000000060000002000000008000000500000002000000080080880000000080000000600404400000000280000006
  | 6, 43 => 0x6000000080000000800000040000000000000014000000400000001000000020000000800000010010910200000000003104000000002000000020020a20000000008008288100000002000000040000001400000020000000100000006000000000000003800000060010820000000004000000280000001000000000000000400000038000000500000006003244000000002800000060000001000038400000000400000001000000100000000c00000000000000300000004000000140000000000401000021220000000000000000180000006000000020000000c0000001000000060000000c00000014000000400000003
  | 6, 44 => 0x1000802000000000c00000018000a100000000100000000000000010000000000000002000000100000002000000020000000a00018400000000100006100409004000000000c0000002800000000020820000000004000000100000003
  | 7, 0 => 0x14200000000000000000800000030020a20000434400004088000000001000000060000002000000018000000300200200000000000000001800000030008020000000004000000300000002000000000000001c00000018000a10000000002000000000000001000c01000020a2000000001000000038010d10000000004000000100000000000000010000000200000004000000080000007000000060000000c0020880000000030000000a000000080000000000000010000000400000004000000200000001000000000030040000820800000000500000002000000080000000800000000000001000000008000000100101100
  | 7, 1 => 0xc2000000000400000000000000000000002000000040000000800000010000000400310400000000180002100000000000000000c0000000000000000001c2000000000c00000020008010000180200000184000000001000c110000000006000384000000000800000000000000600000008000000200000001000000060002840000000028000000100000004000000100000000800000020020a20000434400000308000000003000000060000000c000000180000001000000000000001800000018000000600000006000000000000001000000010008020000000004000000100000002000000000000000c000000000000006
  | 7, 2 => 0xc0000001800000020000000a000484000000001000000030000c2000000000800010800000000300192200000000040000000000000030000000400000004000000000000000000000040042440000000008000000000000008000000040000001000000020000000c0000000c000000080000003000000060000000c0042080000000010000000600028400000000080000003000000000001840000000040000000800000002000000140040880000000020000000a00000008000000000000002000000040000001c00010800000000300218200000000040000001000000060000000200200400000308000000001
  | 7, 3 => 0x2420000000008000000100000001000000060000840000000018000000000000002000000040000000800000030010020000000004000000180085100000000020000000400000028000000300000002000000140000003800000020000000c000000040000000000000020021020000000010000908000000000000000040000000c000000380000001000042000000000c002008000000007000000060000000c0000001000000000000000c000000080003080000c910000000002002144000000001800000030000000400000000000000080000002000000040000001c0000002000000020000000200000004000308000000002
  | 7, 4 => 0x200000018000000180000001000000020000000c00000018000000300000002000000080005080000000020000000c00324400000000000100100000000040000000400000010000000200000006000000080000003000000000000000200000004000000080000000000000080000001c0000001000c010000000000000000000000000800000050000000400000004000000080012100000000060000000400000000000000300000006000284000000002000000020000c200000000080000000800000020000000600000018008208000000003000000020000000c0000001000000020000000000420400008088000006100
  | 7, 5 => 0x42000000000400000008000e100001902000000000c00000000000610000000002000000080000002800000030000000200000008000000000000006000000040000000c0000000000000040000000400000000000000180000003000000060000000c00000008000000100000004000000080000000800000030000000e000000040000003000000020000000600000004006408000000008000000000000000c0000000000000030002420000000004000000000000001000000020000000c00000010000000000000002000000040005080000000020000000a002144000086880000000020000000a00000008004088000000002
  | 7, 6 => 0xc003004000020880000121000001c200000000000000000800000010000000a00000004000000280000003000000060000000800000018000000200000004000000040000001000841000000000e00000008008488000000000000000060000000000000008000000200000006002004000062080000000010000000200000004000708000000004000000040032040000000000000000200000004000000040000001000000000000000e0000000c0000001800801000000000200000008004208000000002000000000000000400000028000000300000004000000000000000000000030000000400000008000000100000001
  | 7, 7 => 0x1902000000000800050800010110000000006000000040000004000000050000000000008400000000400000003000000000041040000000020000000500000004000000000000003000000000000000600314400000000180000003000000060000000c0000000000000060000000600000000000000080000004000000080000000c0000003000000000000000e00000010000000080000000000042000000000c0064880000000040000000400000018000000180000003000802000000000800000018000000100000002000000180000000000000020000000c0000000c000000080000005000000060000000c000000000000007
  | 7, 8 => 0xa000000040000001000000020000000600000000000000200000002002002000000000800000030000000100000006000000040000001800000040000000400000004000000000000000000000020000000c000000380000001000000060000000c00628800000000100000004000000080000001801001000000000200000004000000000000002002022000000000800000018000000100000002000000000001080000000030000000400000000004208000000000000000020000001c0000000000000000018a200000000000084080000121000000000a000000080000001800000010001c20000000000000000300000003
  | 7, 9 => 0x1c200000000080000000000000010000000000000000000000100000003000000020000001c0000000000c5100001822000000000c000000100000005000000020000000800000018000000100000002003104000000002000000060000000c00000020000000180000002000042000003840000000038000000400000006000000040000000000000000000000600000004000000300000004000000040000000400800800000000300000004000000080042080000000000000000e000284000000000000021000020a2000000000c000000080000002000000060000000c004088000000000000000000000000c000000080000001
  | 7, 10 => 0xe00000020006408000000008002182000001840000000018000000100000008000484000000000000000040000000600000004000000080000002000000000000001c00000018000000300000004000000000000001800000020000000400000018006208000109100000000040000000c0000000000000020021820000200400000708000000000000000000000000c0000003800000020000000a000000000000001800000040000000200000000006088000000002000000000000000000010800000000300000002000000040000001000c410000000006000000080000001000000020000000400430400000000080006100
  | 7, 11 => 0x400000000000000000000000000000080000000c00820800000000100000006000000040062080000000070000000200000008000000100040100000000040000000000000000004110000000006000384000009080000000020000000200000008000000080000000001822000000000c0000000800000060000000000000004000000200000001000000060000000c0000000800401000000000c001044000000001800121000000000600000014000000000000003001082000000000c00000020000000000000002000000000000001800000000000000600000000000000280109100000000020000000c00000008000e100
  | 7, 12 => 0xa0000001c000108000000007000000040000001800050800000000200000002000000000000001800c01000021020000000004000908000104100000000020000000c00000018000000200000006000000080000001800000040000000200000000000000000040100000000000000000c00000018000000300000002002144000000000800000030000000600000004000508000000002
  | 8, 0 => 0x0
  | _, _ => 0
def widthAt : Nat → Nat
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 74
  | 9 => 64
  | _ => 0
def NN : Nat → Nat
  | 3 => 11
  | 4 => 88
  | 5 => 508
  | 6 => 1365
  | 7 => 751
  | 8 => 37
  | 9 => 1
  | _ => 0
def CN : Nat → Nat
  | 3 => 2
  | 4 => 68
  | 5 => 1128
  | 6 => 2841
  | 7 => 809
  | 8 => 6
  | _ => 0
def facts : List SliceFact := [(Restriction0.dom, Restriction0.roots, Restriction0.goal, 7), (Restriction3.dom, Restriction3.roots, Restriction3.goal, 6), (Restriction4.dom, Restriction4.roots, Restriction4.goal, 6), (Restriction6.dom, Restriction6.roots, Restriction6.goal, 6), (Restriction10.dom, Restriction10.roots, Restriction10.goal, 5), (Restriction11.dom, Restriction11.roots, Restriction11.goal, 5), (Restriction13.dom, Restriction13.roots, Restriction13.goal, 5), (Restriction14.dom, Restriction14.roots, Restriction14.goal, 5), (Restriction16.dom, Restriction16.roots, Restriction16.goal, 5)]
def dat : ExclusionData :=
  ⟨dom, goal, roots, pairs, 570, 10, 128, widthAt, 31, 32, 0,
    dictW, dictA, dictB, packedStates, NN, stateHash, CN, cutHash, cutHints, facts, [], false⟩
theorem factsSound : dat.SlicesValid := by
  intro e he
  change e ∈ facts at he
  simp only [facts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction0.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction3.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction4.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction6.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction10.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction11.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction13.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction14.lower⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Restriction16.lower⟩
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
private theorem tagChecked_360 : ∀ i, 360 ≤ i → i < 372 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_372 : ∀ i, 372 ≤ i → i < 384 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 372 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_384 : ∀ i, 384 ≤ i → i < 396 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_396 : ∀ i, 396 ≤ i → i < 408 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 396 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_408 : ∀ i, 408 ≤ i → i < 420 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_420 : ∀ i, 420 ≤ i → i < 432 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 420 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_432 : ∀ i, 432 ≤ i → i < 444 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_444 : ∀ i, 444 ≤ i → i < 456 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 444 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_456 : ∀ i, 456 ≤ i → i < 468 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_468 : ∀ i, 468 ≤ i → i < 480 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 468 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_480 : ∀ i, 480 ≤ i → i < 492 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_492 : ∀ i, 492 ≤ i → i < 504 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 492 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_504 : ∀ i, 504 ≤ i → i < 516 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_516 : ∀ i, 516 ≤ i → i < 528 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_528 : ∀ i, 528 ≤ i → i < 540 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_540 : ∀ i, 540 ≤ i → i < 552 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_552 : ∀ i, 552 ≤ i → i < 564 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tagChecked_564 : ∀ i, 564 ≤ i → i < 570 → dat.tagsOK i = true :=
  span_ok (by decide +kernel : span (dat.tagsOK) 6 564 = true)
private theorem tagChecked : ∀ i, 0 ≤ i → i < 570 → dat.tagsOK i = true := (range_split (range_split (range_split (range_split (range_split tagChecked_0 (range_split tagChecked_12 tagChecked_24)) (range_split tagChecked_36 (range_split tagChecked_48 tagChecked_60))) (range_split (range_split tagChecked_72 (range_split tagChecked_84 tagChecked_96)) (range_split tagChecked_108 (range_split tagChecked_120 tagChecked_132)))) (range_split (range_split (range_split tagChecked_144 (range_split tagChecked_156 tagChecked_168)) (range_split tagChecked_180 (range_split tagChecked_192 tagChecked_204))) (range_split (range_split tagChecked_216 (range_split tagChecked_228 tagChecked_240)) (range_split tagChecked_252 (range_split tagChecked_264 tagChecked_276))))) (range_split (range_split (range_split (range_split tagChecked_288 (range_split tagChecked_300 tagChecked_312)) (range_split tagChecked_324 (range_split tagChecked_336 tagChecked_348))) (range_split (range_split tagChecked_360 (range_split tagChecked_372 tagChecked_384)) (range_split tagChecked_396 (range_split tagChecked_408 tagChecked_420)))) (range_split (range_split (range_split tagChecked_432 (range_split tagChecked_444 tagChecked_456)) (range_split tagChecked_468 (range_split tagChecked_480 tagChecked_492))) (range_split (range_split tagChecked_504 (range_split tagChecked_516 tagChecked_528)) (range_split tagChecked_540 (range_split tagChecked_552 tagChecked_564))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 11 → dat.check 3 i = true :=
  span_ok (by decide +kernel : span (dat.check 3) 11 0 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → dat.check 3 i = true := z3_0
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
private theorem z4_84 : ∀ i, 84 ≤ i → i < 88 → dat.check 4 i = true :=
  span_ok (by decide +kernel : span (dat.check 4) 4 84 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 88 → dat.check 4 i = true := (range_split (range_split (range_split z4_0 z4_12) (range_split z4_24 z4_36)) (range_split (range_split z4_48 z4_60) (range_split z4_72 z4_84)))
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
private theorem z5_504 : ∀ i, 504 ≤ i → i < 508 → dat.check 5 i = true :=
  span_ok (by decide +kernel : span (dat.check 5) 4 504 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 508 → dat.check 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_12) (range_split z5_24 (range_split z5_36 z5_48))) (range_split (range_split z5_60 z5_72) (range_split z5_84 (range_split z5_96 z5_108)))) (range_split (range_split (range_split z5_120 z5_132) (range_split z5_144 (range_split z5_156 z5_168))) (range_split (range_split z5_180 (range_split z5_192 z5_204)) (range_split z5_216 (range_split z5_228 z5_240))))) (range_split (range_split (range_split (range_split z5_252 z5_264) (range_split z5_276 (range_split z5_288 z5_300))) (range_split (range_split z5_312 (range_split z5_324 z5_336)) (range_split z5_348 (range_split z5_360 z5_372)))) (range_split (range_split (range_split z5_384 z5_396) (range_split z5_408 (range_split z5_420 z5_432))) (range_split (range_split z5_444 (range_split z5_456 z5_468)) (range_split z5_480 (range_split z5_492 z5_504))))))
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
private theorem z6_1128 : ∀ i, 1128 ≤ i → i < 1140 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1140 : ∀ i, 1140 ≤ i → i < 1152 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1140 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1164 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1164 : ∀ i, 1164 ≤ i → i < 1176 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1164 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1176 : ∀ i, 1176 ≤ i → i < 1188 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1188 : ∀ i, 1188 ≤ i → i < 1200 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1188 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1212 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1212 : ∀ i, 1212 ≤ i → i < 1224 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1212 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1224 : ∀ i, 1224 ≤ i → i < 1236 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1236 : ∀ i, 1236 ≤ i → i < 1248 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1236 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1260 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1260 : ∀ i, 1260 ≤ i → i < 1272 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1260 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1272 : ∀ i, 1272 ≤ i → i < 1284 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1284 : ∀ i, 1284 ≤ i → i < 1296 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1284 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1308 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1308 : ∀ i, 1308 ≤ i → i < 1320 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1308 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1320 : ∀ i, 1320 ≤ i → i < 1332 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1332 : ∀ i, 1332 ≤ i → i < 1344 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1332 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1356 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 12 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1356 : ∀ i, 1356 ≤ i → i < 1365 → dat.check 6 i = true :=
  span_ok (by decide +kernel : span (dat.check 6) 9 1356 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1365 → dat.check 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_12 z6_24)) (range_split (range_split z6_36 z6_48) (range_split z6_60 z6_72))) (range_split (range_split z6_84 (range_split z6_96 z6_108)) (range_split (range_split z6_120 z6_132) (range_split z6_144 z6_156)))) (range_split (range_split (range_split z6_168 (range_split z6_180 z6_192)) (range_split (range_split z6_204 z6_216) (range_split z6_228 z6_240))) (range_split (range_split z6_252 (range_split z6_264 z6_276)) (range_split (range_split z6_288 z6_300) (range_split z6_312 z6_324))))) (range_split (range_split (range_split (range_split z6_336 (range_split z6_348 z6_360)) (range_split (range_split z6_372 z6_384) (range_split z6_396 z6_408))) (range_split (range_split z6_420 (range_split z6_432 z6_444)) (range_split (range_split z6_456 z6_468) (range_split z6_480 z6_492)))) (range_split (range_split (range_split z6_504 (range_split z6_516 z6_528)) (range_split (range_split z6_540 z6_552) (range_split z6_564 z6_576))) (range_split (range_split (range_split z6_588 z6_600) (range_split z6_612 z6_624)) (range_split (range_split z6_636 z6_648) (range_split z6_660 z6_672)))))) (range_split (range_split (range_split (range_split (range_split z6_684 (range_split z6_696 z6_708)) (range_split (range_split z6_720 z6_732) (range_split z6_744 z6_756))) (range_split (range_split z6_768 (range_split z6_780 z6_792)) (range_split (range_split z6_804 z6_816) (range_split z6_828 z6_840)))) (range_split (range_split (range_split z6_852 (range_split z6_864 z6_876)) (range_split (range_split z6_888 z6_900) (range_split z6_912 z6_924))) (range_split (range_split z6_936 (range_split z6_948 z6_960)) (range_split (range_split z6_972 z6_984) (range_split z6_996 z6_1008))))) (range_split (range_split (range_split (range_split z6_1020 (range_split z6_1032 z6_1044)) (range_split (range_split z6_1056 z6_1068) (range_split z6_1080 z6_1092))) (range_split (range_split z6_1104 (range_split z6_1116 z6_1128)) (range_split (range_split z6_1140 z6_1152) (range_split z6_1164 z6_1176)))) (range_split (range_split (range_split z6_1188 (range_split z6_1200 z6_1212)) (range_split (range_split z6_1224 z6_1236) (range_split z6_1248 z6_1260))) (range_split (range_split (range_split z6_1272 z6_1284) (range_split z6_1296 z6_1308)) (range_split (range_split z6_1320 z6_1332) (range_split z6_1344 z6_1356)))))))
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
private theorem z7_504 : ∀ i, 504 ≤ i → i < 516 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_516 : ∀ i, 516 ≤ i → i < 528 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 516 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 540 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_540 : ∀ i, 540 ≤ i → i < 552 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 540 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_552 : ∀ i, 552 ≤ i → i < 564 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_564 : ∀ i, 564 ≤ i → i < 576 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 564 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 588 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_588 : ∀ i, 588 ≤ i → i < 600 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 588 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_600 : ∀ i, 600 ≤ i → i < 612 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_612 : ∀ i, 612 ≤ i → i < 624 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 612 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 636 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_636 : ∀ i, 636 ≤ i → i < 648 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 636 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_648 : ∀ i, 648 ≤ i → i < 660 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_660 : ∀ i, 660 ≤ i → i < 672 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 660 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 684 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_684 : ∀ i, 684 ≤ i → i < 696 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 684 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_696 : ∀ i, 696 ≤ i → i < 708 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_708 : ∀ i, 708 ≤ i → i < 720 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 708 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 732 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_732 : ∀ i, 732 ≤ i → i < 744 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 12 732 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_744 : ∀ i, 744 ≤ i → i < 751 → dat.check 7 i = true :=
  span_ok (by decide +kernel : span (dat.check 7) 7 744 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 751 → dat.check 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_12 z7_24)) (range_split (range_split z7_36 z7_48) (range_split z7_60 z7_72))) (range_split (range_split (range_split z7_84 z7_96) (range_split z7_108 z7_120)) (range_split (range_split z7_132 z7_144) (range_split z7_156 z7_168)))) (range_split (range_split (range_split (range_split z7_180 z7_192) (range_split z7_204 z7_216)) (range_split (range_split z7_228 z7_240) (range_split z7_252 z7_264))) (range_split (range_split (range_split z7_276 z7_288) (range_split z7_300 z7_312)) (range_split (range_split z7_324 z7_336) (range_split z7_348 z7_360))))) (range_split (range_split (range_split (range_split (range_split z7_372 z7_384) (range_split z7_396 z7_408)) (range_split (range_split z7_420 z7_432) (range_split z7_444 z7_456))) (range_split (range_split (range_split z7_468 z7_480) (range_split z7_492 z7_504)) (range_split (range_split z7_516 z7_528) (range_split z7_540 z7_552)))) (range_split (range_split (range_split (range_split z7_564 z7_576) (range_split z7_588 z7_600)) (range_split (range_split z7_612 z7_624) (range_split z7_636 z7_648))) (range_split (range_split (range_split z7_660 z7_672) (range_split z7_684 z7_696)) (range_split (range_split z7_708 z7_720) (range_split z7_732 z7_744))))))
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
private theorem z8_36 : ∀ i, 36 ≤ i → i < 37 → dat.check 8 i = true :=
  span_ok (by decide +kernel : span (dat.check 8) 1 36 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 37 → dat.check 8 i = true := (range_split (range_split z8_0 z8_12) (range_split z8_24 z8_36))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true :=
  span_ok (by decide +kernel : span (dat.check 9) 1 0 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → dat.check 9 i = true := z9_0
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, dat.check s i = true := by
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
end Restriction17
namespace Top
def dom : Nat := 0xffffffffffffffffffffffffffffffff
def goal : Nat := 0xeac8e0c0e8c8e000eac8e000e8c8e000
def roots : List Nat := [226854911280625642308916404954512140970, 272225893536750770770699685945414569164, 320265757102059730318470218759311257840, 338958311018522360492699998064329424640, 340277174703306882242637262502835978240, 340282366841710300967557013907638845440, 340282366920938463444927863358058659840]
def essential : List (Nat × Nat × Nat) := [(340282366920938463444927863358058659840, 38, 102)]
theorem lower : Lower dom roots goal 11 :=
  lower_weaken (by decide +kernel) (lower_slice
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) essential
    (by decide +kernel) (by decide +kernel) Restriction17.lower)
end Top
def target (x : Fin 7 → Bool) : Bool := (312082368928979065767609896390516858880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_114741

theorem PEqualNP.Outside.L_meta_114741 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312082368928979065767609896390516858880 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312082368928979065767609896390516858880 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by
  intro t h
  have same : (fun x : Fin 7 → Bool => Nat.testBit 312082368928979065767609896390516858880 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) = (fun x : Fin 7 → Bool => (312082368928979065767609896390516858880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) :=
    funext (by decide +kernel)
  rw [same] at h
  have size : 11 ≤ t := PEqualNP.Outside.L_meta_114741.lower t h
  let circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [16, 15]⟩], 17⟩
  refine ⟨circuit, ?_, ?_, by decide +kernel⟩
  · intro gate member
    simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_trans (by decide +kernel : circuit.size ≤ 11) size
