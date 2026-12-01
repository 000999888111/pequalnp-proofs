import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100122__k10_aux

def tabT : ℕ := 0xfffafffaff000000 * 2 ^ 64 + 0xc0c0000000000000

def fn (x : Fin 7 → Bool) : Bool := tabT.testBit (PEqualNP.MetaComplexity.tableIndex x)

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

theorem Run.done {d y : Nat} : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {d y : Nat} {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {d y : Nat} {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {d y : Nat} {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {d y : Nat} {P : ∀ t ws, RunD d y t ws → Prop}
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

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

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

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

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
  [mask256 / (2 ^ 1 + 1) * 2 ^ 1,
   mask256 / (2 ^ 2 + 1) * 2 ^ 2,
   mask256 / (2 ^ 4 + 1) * 2 ^ 4,
   mask256 / (2 ^ 8 + 1) * 2 ^ 8,
   mask256 / (2 ^ 16 + 1) * 2 ^ 16,
   mask256 / (2 ^ 32 + 1) * 2 ^ 32,
   mask256 / (2 ^ 64 + 1) * 2 ^ 64,
   mask256 / (2 ^ 128 + 1) * 2 ^ 128]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def nlet (a : Nat) (f : Nat → Nat) : Nat :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

def pc64 (w : Nat) : Nat :=
  nlet (Nat.sub w (Nat.land (Nat.shiftRight w 1) 6148914691236517205)) fun a =>
  nlet (Nat.add (Nat.land a 3689348814741910323) (Nat.land (Nat.shiftRight a 2) 3689348814741910323)) fun b =>
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.add b (Nat.shiftRight b 4)) 1085102592571150095)
    72340172838076673) 56) 255

def pcW (w : Nat) : Nat :=
  Nat.add (pc64 (Nat.land w 18446744073709551615)) (pc64 (Nat.shiftRight w 64))

def ckey (xv y : Nat) (zs : List Nat) : Nat :=
  zs.foldl (fun t w =>
    nlet (Nat.land w xv) fun a =>
    nlet (Nat.add (Nat.add (Nat.add (Nat.mul (pcW a) 4225) (Nat.mul (pcW w) 65)) (pcW (Nat.land a y))) 1) fun h =>
    Nat.add t (Nat.land (Nat.add (Nat.mul (Nat.mul h h) 2654435761) (Nat.mul h 40503)) 4294967295)) 0

def ckeys (xs : List Nat) (y : Nat) (zs : List Nat) : List Nat := xs.map (fun xv => ckey xv y zs)

def cselStep (st : List Nat × List (Nat × Nat)) (c : Nat × Nat × Nat × Nat) : List Nat × List (Nat × Nat) :=
  let ki := st.1.getD c.1 0
  let kj := st.1.getD c.2.1 0
  if kj < ki then ((st.1.set c.1 kj).set c.2.1 ki, (c.2.2.1, c.2.2.2) :: st.2) else st

def forceL : List Nat → (List Nat → List (Nat × Nat)) → List (Nat × Nat)
  | [], k => k []
  | a :: t, k =>
    match a with
    | 0 => forceL t (fun r => k (0 :: r))
    | n + 1 => forceL t (fun r => k ((n + 1) :: r))

def csel (keys : List Nat) (net : List (Nat × Nat × Nat × Nat)) : List (Nat × Nat) :=
  forceL keys (fun ks => (net.foldl cselStep (ks, [])).2.reverse)

def capply (dm y : Nat) (ms : List (Nat × Nat)) (zs : List Nat) : List Nat :=
  ms.foldl (fun acc m =>
    if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] y == y) then acc.map (applyMoves [m])
    else acc) zs

theorem capply_runD {dm Y u} : ∀ (ms : List (Nat × Nat)) (zs : List Nat),
    RunD dm Y u zs → RunD dm Y u (capply dm Y ms zs)
  | [], _, h => h
  | m :: rest, zs, h => by
    have h1 : RunD dm Y u (if moveOK256 m && (applyMoves [m] dm == dm) && (applyMoves [m] Y == Y)
        then zs.map (applyMoves [m]) else zs) := by
      split
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact applyMoves_runD [m] (by simp [hc.1.1]) hc.1.2 hc.2 h
      · exact h
    exact capply_runD rest _ h1

def nletB (a : Nat) (f : Nat → Bool) : Bool :=
  match a with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem nletB_eq (a : Nat) (f : Nat → Bool) : nletB a f = f a := by
  unfold nletB; cases a <;> rfl

def crange (cp : Nat → Nat) (chk : Nat → Bool) (h : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, j, e =>
    if j = e then false
    else nletB (cp j) fun x =>
      if Nat.shiftRight x 16 = h then chk (Nat.land x 65535)
      else crange cp chk h f (j + 1) e

theorem crange_sound {cp : Nat → Nat} {chk : Nat → Bool} {h : Nat} :
    ∀ (f j e : Nat), crange cp chk h f j e = true → ∃ k, chk k = true
  | 0, _, _, hh => by simp [crange] at hh
  | f + 1, j, e, hh => by
    rw [crange] at hh
    split at hh
    · contradiction
    · rw [nletB_eq] at hh
      split at hh
      · exact ⟨_, hh⟩
      · exact crange_sound f _ _ hh

def iprobe (ht : Nat → Nat) (n h : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f + 1, i => if ht i = h then i else iprobe ht n h f (i + 1)

def goalT : Nat := tabT

def dom_d15_14 : Nat := (4611756388245323776 * 18446744073709551616 + 4611756388245323776)
set_option maxRecDepth 100000 in
def roots_d15_14 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_14_pairsG : List (Nat × Nat) := [(30, 62), (30, 94), (46, 62), (46, 110), (78, 94), (78, 110)]
set_option maxRecDepth 100000 in
def Sd15_14_r1sG : List Nat := [30, 30, 46, 46, 78, 78]
set_option maxRecDepth 100000 in
def Sd15_14_r2sG : List Nat := [62, 94, 62, 110, 94, 110]
def Sd15_14_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_14_pool6G : List Nat := []
def Sd15_14_xsM : List Nat := roots_d15_14.map (· &&& dom_d15_14)
def Sd15_14_goalM : Nat := goalT &&& dom_d15_14
def Sd15_14_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_14_dictT : Nat → List Nat
  | 0 => [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4611756387171565568 * 18446744073709551616 + 4611756387171565568), (4611756388245323776 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_14_wireAt (i : Nat) : Nat := (Sd15_14_dictT (i / 64)).getD (i % 64) 0
def Sd15_14_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_14_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_14_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_14_stT_L2
  | 3 => Sd15_14_stT_L3
  | _ => fun _ => []
def Sd15_14_SS (s j : Nat) : List Nat := ((Sd15_14_stT s (j / 64)).getD (j % 64) []).map Sd15_14_wireAt
def Sd15_14_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_14_SS s j).map (fun w => (w, projBit Sd15_14_r1sG w, projBit Sd15_14_r2sG w))
theorem Sd15_14_SD_eq (s j : Nat) :
    Sd15_14_SD s j = (Sd15_14_SS s j).map (fun w => (w, projBit Sd15_14_r1sG w, projBit Sd15_14_r2sG w)) := rfl
def Sd15_14_htAt (s i : Nat) : Nat := hk 0 (Sd15_14_SS s i)
def Sd15_14_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_14_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_14_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_14_btT : Nat → Nat → List Nat
  | 2 => Sd15_14_btT_L2
  | 3 => Sd15_14_btT_L3
  | _ => fun _ => []
def Sd15_14_btAt (s b : Nat) : Nat := (Sd15_14_btT s (b / 64)).getD (b % 64) 0
def Sd15_14_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_14_htAt s) (Sd15_14_NN s) h1 4 (Sd15_14_btAt s (h1 % Sd15_14_BM s))
def Sd15_14_idx (s : Nat) (zs : List Nat) : Nat := Sd15_14_idxH s (hk 0 zs)
def Sd15_14_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_14_CM : Nat → Nat
  | _ => 1
def Sd15_14_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_14_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_14_cbAt (s b : Nat) : Nat := (Sd15_14_cbT s (b / 64)).getD (b % 64) 0
def Sd15_14_cpAt (s i : Nat) : Nat := (Sd15_14_cpT s (i / 64)).getD (i % 64) 0
def Sd15_14_cvAt (k : Nat) : Nat :=
  let e := (Sd15_14_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_14_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_14_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_14_cpAt s) (fun k => Sd15_14_checkCutByIdx s ws (Sd15_14_cvAt k)) (h1 / Sd15_14_CM s) 12
    (Sd15_14_cbAt s (h1 % Sd15_14_CM s)) (Sd15_14_cbAt s (h1 % Sd15_14_CM s + 1))
def Sd15_14_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_14_cutHitH s (hk 0 ws) ws
theorem Sd15_14_cutHitH_sound {u ys} (h : Sd15_14_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_14 Sd15_14_goalM u ys := by
  unfold Sd15_14_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_14_checkCutByIdx u ys (Sd15_14_cvAt k) = true := hk1
  unfold Sd15_14_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_14_cutHit_sound {u ys} (h : Sd15_14_cutHit u ys = true) : ¬ RunD dom_d15_14 Sd15_14_goalM u ys := Sd15_14_cutHitH_sound h
def Sd15_14_symsG : List (List (Nat × Nat)) := []
theorem Sd15_14_symsG_ok : Sd15_14_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_14 == dom_d15_14) && (applyMoves ms Sd15_14_goalM == Sd15_14_goalM)) = true := by decide +kernel
def Sd15_14_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_14_xsG : List Nat := [(4611686019501129728 * 18446744073709551616 + 4611686019501129728), (4611756387171565568 * 18446744073709551616 + 4611756387171565568), (4611756388245323776 * 18446744073709551616 + 0)]
def Sd15_14_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_14_symsG cz (hk 0 cz)
def Sd15_14_oriC (zs : List Nat) : List Nat := capply dom_d15_14 Sd15_14_goalM (csel (ckeys Sd15_14_xsG Sd15_14_goalM zs) Sd15_14_netG) zs
def Sd15_14_ori (zs : List Nat) : List Nat := Sd15_14_oriP (Sd15_14_oriC zs)
theorem Sd15_14_ori_ok {u ys} (h : RunD dom_d15_14 Sd15_14_goalM u ys) : RunD dom_d15_14 Sd15_14_goalM u (Sd15_14_ori ys) :=
  pickMin_runD 0 (Sd15_14_oriC ys) (capply_runD (csel (ckeys Sd15_14_xsG Sd15_14_goalM ys) Sd15_14_netG) ys h) Sd15_14_symsG (Sd15_14_oriC ys) (hk 0 (Sd15_14_oriC ys)) Sd15_14_symsG_ok (capply_runD (csel (ckeys Sd15_14_xsG Sd15_14_goalM ys) Sd15_14_netG) ys h)
def Sd15_14_Z (s : Nat) := bar dom_d15_14 Sd15_14_goalM Sd15_14_pairsG Sd15_14_r1sG Sd15_14_r2sG Sd15_14_mpG Sd15_14_SD Sd15_14_SS Sd15_14_NN Sd15_14_htAt Sd15_14_idxH Sd15_14_ori 0 Sd15_14_pool6G Sd15_14_cutHitH s
theorem Sd15_14_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_14_Z 0 i = true := by omega
theorem Sd15_14_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_14_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_14_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_14_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_14_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_14_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_14_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_14_Z 3) 1 0 = true)
theorem Sd15_14_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_14_NN s, Sd15_14_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_14_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_14_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_14_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_14_z3 i (Nat.zero_le i) hi
def Sd15_14_RootG (s : Nat) : Bool :=
  scr dom_d15_14 Sd15_14_goalM s Sd15_14_pool6G Sd15_14_xsM || Sd15_14_cutHit s (Sd15_14_ori Sd15_14_xsM) || found Sd15_14_SS Sd15_14_NN Sd15_14_idx s (Sd15_14_ori Sd15_14_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_14_rootChecked : span Sd15_14_RootG 2 2 = true := by decide +kernel
theorem Sd15_14_proper_failG : ∀ zs ∈ Sd15_14_xsM.sublists, zs ≠ Sd15_14_xsM → unorientedCov Sd15_14_pairsG zs = false := by decide +kernel
theorem Sd15_14_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_14 Sd15_14_goalM s Sd15_14_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_14_rootChecked s hmin (by omega)
  unfold Sd15_14_RootG at hr
  rw [scr_no Sd15_14_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_14_cutHit_sound hcut (Sd15_14_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_14_SD_eq (by decide +kernel) Sd15_14_ori_ok Sd15_14_cutHitH_sound Sd15_14_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_14_ori_ok h))
theorem Sd15_14_noCircuit : Lower dom_d15_14 roots_d15_14 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d15_14 goalT := by
    have h0 : isConstB dom_d15_14 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd15_14_xsM ∧ ws.Perm zs := by
    refine ⟨Sd15_14_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd15_14_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd15_14_xsM
  · subst heq; exact Sd15_14_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd15_14_pairsG (by decide +kernel) hrun'
    have hbad := Sd15_14_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d15_14 : Lower dom_d15_14 roots_d15_14 goalT 4 := Sd15_14_noCircuit

def dom_d7_6 : Nat := (4629771061636907072 * 18446744073709551616 + 4629771061636907072)
set_option maxRecDepth 100000 in
def roots_d7_6 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_6 : Lower dom_d7_6 roots_d7_6 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 86, 94)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d3_2 : Nat := (4919131752989213764 * 18446744073709551616 + 4919131752989213764)
set_option maxRecDepth 100000 in
def roots_d3_2 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_2 : Lower dom_d3_2 roots_d3_2 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 50, 54)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d5_4 : Nat := (5787213827046133840 * 18446744073709551616 + 5787213827046133840)
set_option maxRecDepth 100000 in
def roots_d5_4 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_4 : Lower dom_d5_4 roots_d5_4 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4629771061636907072 * 18446744073709551616 + 4629771061636907072), 52, 54)] (by decide +kernel) (by decide +kernel) low_d7_6

def dom_d11_10 : Nat := (4899991162510656512 * 18446744073709551616 + 4899991162510656512)
set_option maxRecDepth 100000 in
def roots_d11_10 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_10 : Lower dom_d11_10 roots_d11_10 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 58, 62)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d9_8 : Nat := (6124988953138320640 * 18446744073709551616 + 6124988953138320640)
set_option maxRecDepth 100000 in
def roots_d9_8 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d9_8 : Lower dom_d9_8 roots_d9_8 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4899991162510656512 * 18446744073709551616 + 4899991162510656512), 60, 62)] (by decide +kernel) (by decide +kernel) low_d11_10

def dom_d21_20 : Nat := (5787125522518507520 * 18446744073709551616 + 5787125522518507520)
set_option maxRecDepth 100000 in
def roots_d21_20 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd21_20_pairsG : List (Nat × Nat) := [(22, 54), (28, 92), (30, 62), (30, 94), (52, 54), (52, 116), (60, 62), (60, 124), (84, 92), (84, 116), (86, 94), (86, 118)]
set_option maxRecDepth 100000 in
def Sd21_20_r1sG : List Nat := [22, 28, 30, 30, 52, 52, 60, 60, 84, 84, 86, 86]
set_option maxRecDepth 100000 in
def Sd21_20_r2sG : List Nat := [54, 92, 62, 94, 54, 116, 62, 124, 92, 116, 94, 118]
def Sd21_20_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd21_20_pool6G : List Nat := []
def Sd21_20_xsM : List Nat := roots_d21_20.map (· &&& dom_d21_20)
def Sd21_20_goalM : Nat := goalT &&& dom_d21_20
def Sd21_20_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd21_20_dictT : Nat → List Nat
  | 0 => [(4629700418014806016 * 18446744073709551616 + 4629700418014806016), (5764607524376412160 * 18446744073709551616 + 5764607524376412160), (5787125521171087360 * 18446744073709551616 + 5787125521171087360), (5787125522518507520 * 18446744073709551616 + 0)]
  | _ => []
def Sd21_20_wireAt (i : Nat) : Nat := (Sd21_20_dictT (i / 64)).getD (i % 64) 0
def Sd21_20_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd21_20_stT : Nat → Nat → List (List Nat)
  | 3 => Sd21_20_stT_L3
  | _ => fun _ => []
def Sd21_20_SS (s j : Nat) : List Nat := ((Sd21_20_stT s (j / 64)).getD (j % 64) []).map Sd21_20_wireAt
def Sd21_20_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd21_20_SS s j).map (fun w => (w, projBit Sd21_20_r1sG w, projBit Sd21_20_r2sG w))
theorem Sd21_20_SD_eq (s j : Nat) :
    Sd21_20_SD s j = (Sd21_20_SS s j).map (fun w => (w, projBit Sd21_20_r1sG w, projBit Sd21_20_r2sG w)) := rfl
def Sd21_20_htAt (s i : Nat) : Nat := hk 0 (Sd21_20_SS s i)
def Sd21_20_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd21_20_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd21_20_btT : Nat → Nat → List Nat
  | 3 => Sd21_20_btT_L3
  | _ => fun _ => []
def Sd21_20_btAt (s b : Nat) : Nat := (Sd21_20_btT s (b / 64)).getD (b % 64) 0
def Sd21_20_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd21_20_htAt s) (Sd21_20_NN s) h1 4 (Sd21_20_btAt s (h1 % Sd21_20_BM s))
def Sd21_20_idx (s : Nat) (zs : List Nat) : Nat := Sd21_20_idxH s (hk 0 zs)
def Sd21_20_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd21_20_CM : Nat → Nat
  | _ => 1
def Sd21_20_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_20_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd21_20_cbAt (s b : Nat) : Nat := (Sd21_20_cbT s (b / 64)).getD (b % 64) 0
def Sd21_20_cpAt (s i : Nat) : Nat := (Sd21_20_cpT s (i / 64)).getD (i % 64) 0
def Sd21_20_cvAt (k : Nat) : Nat :=
  let e := (Sd21_20_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd21_20_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd21_20_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd21_20_cpAt s) (fun k => Sd21_20_checkCutByIdx s ws (Sd21_20_cvAt k)) (h1 / Sd21_20_CM s) 12
    (Sd21_20_cbAt s (h1 % Sd21_20_CM s)) (Sd21_20_cbAt s (h1 % Sd21_20_CM s + 1))
def Sd21_20_cutHit (s : Nat) (ws : List Nat) : Bool := Sd21_20_cutHitH s (hk 0 ws) ws
theorem Sd21_20_cutHitH_sound {u ys} (h : Sd21_20_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d21_20 Sd21_20_goalM u ys := by
  unfold Sd21_20_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd21_20_checkCutByIdx u ys (Sd21_20_cvAt k) = true := hk1
  unfold Sd21_20_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd21_20_cutHit_sound {u ys} (h : Sd21_20_cutHit u ys = true) : ¬ RunD dom_d21_20 Sd21_20_goalM u ys := Sd21_20_cutHitH_sound h
def Sd21_20_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (18446744069414584320, 32)]]
theorem Sd21_20_symsG_ok : Sd21_20_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d21_20 == dom_d21_20) && (applyMoves ms Sd21_20_goalM == Sd21_20_goalM)) = true := by decide +kernel
def Sd21_20_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd21_20_xsG : List Nat := []
def Sd21_20_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd21_20_symsG cz (hk 0 cz)
def Sd21_20_oriC (zs : List Nat) : List Nat := capply dom_d21_20 Sd21_20_goalM (csel (ckeys Sd21_20_xsG Sd21_20_goalM zs) Sd21_20_netG) zs
def Sd21_20_ori (zs : List Nat) : List Nat := Sd21_20_oriP (Sd21_20_oriC zs)
theorem Sd21_20_ori_ok {u ys} (h : RunD dom_d21_20 Sd21_20_goalM u ys) : RunD dom_d21_20 Sd21_20_goalM u (Sd21_20_ori ys) :=
  pickMin_runD 0 (Sd21_20_oriC ys) (capply_runD (csel (ckeys Sd21_20_xsG Sd21_20_goalM ys) Sd21_20_netG) ys h) Sd21_20_symsG (Sd21_20_oriC ys) (hk 0 (Sd21_20_oriC ys)) Sd21_20_symsG_ok (capply_runD (csel (ckeys Sd21_20_xsG Sd21_20_goalM ys) Sd21_20_netG) ys h)
def Sd21_20_Z (s : Nat) := bar dom_d21_20 Sd21_20_goalM Sd21_20_pairsG Sd21_20_r1sG Sd21_20_r2sG Sd21_20_mpG Sd21_20_SD Sd21_20_SS Sd21_20_NN Sd21_20_htAt Sd21_20_idxH Sd21_20_ori 0 Sd21_20_pool6G Sd21_20_cutHitH s
theorem Sd21_20_z0 : ∀ i, 0 ≤ i → i < 0 → Sd21_20_Z 0 i = true := by omega
theorem Sd21_20_z1 : ∀ i, 0 ≤ i → i < 0 → Sd21_20_Z 1 i = true := by omega
theorem Sd21_20_z2 : ∀ i, 0 ≤ i → i < 0 → Sd21_20_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_20_z3 : ∀ i, 0 ≤ i → i < 1 → Sd21_20_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd21_20_Z 3) 1 0 = true)
theorem Sd21_20_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd21_20_NN s, Sd21_20_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd21_20_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_20_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_20_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd21_20_z3 i (Nat.zero_le i) hi
def Sd21_20_RootG (s : Nat) : Bool :=
  scr dom_d21_20 Sd21_20_goalM s Sd21_20_pool6G Sd21_20_xsM || Sd21_20_cutHit s (Sd21_20_ori Sd21_20_xsM) || found Sd21_20_SS Sd21_20_NN Sd21_20_idx s (Sd21_20_ori Sd21_20_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd21_20_rootChecked : span Sd21_20_RootG 1 3 = true := by decide +kernel
theorem Sd21_20_proper_failG : ∀ zs ∈ Sd21_20_xsM.sublists, zs ≠ Sd21_20_xsM → unorientedCov Sd21_20_pairsG zs = false := by decide +kernel
theorem Sd21_20_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d21_20 Sd21_20_goalM s Sd21_20_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd21_20_rootChecked s hmin (by omega)
  unfold Sd21_20_RootG at hr
  rw [scr_no Sd21_20_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd21_20_cutHit_sound hcut (Sd21_20_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd21_20_SD_eq (by decide +kernel) Sd21_20_ori_ok Sd21_20_cutHitH_sound Sd21_20_checked s hs _ hf.1 (Run.perm hf.2 (Sd21_20_ori_ok h))
theorem Sd21_20_noCircuit : Lower dom_d21_20 roots_d21_20 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d21_20 goalT := by
    have h0 : isConstB dom_d21_20 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd21_20_xsM ∧ ws.Perm zs := by
    refine ⟨Sd21_20_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd21_20_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd21_20_xsM
  · subst heq; exact Sd21_20_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd21_20_pairsG (by decide +kernel) hrun'
    have hbad := Sd21_20_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d21_20 : Lower dom_d21_20 roots_d21_20 goalT 4 := Sd21_20_noCircuit

def dom_d17_16 : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
set_option maxRecDepth 100000 in
def roots_d17_16 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_16 : Lower dom_d17_16 roots_d17_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((5787125522518507520 * 18446744073709551616 + 5787125522518507520), 50, 54)] (by decide +kernel) (by decide +kernel) low_d21_20

def dom_d49_48 : Nat := (6148820866244280320 * 18446744073709551616 + 6148820866244280320)
set_option maxRecDepth 100000 in
def roots_d49_48 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def Sd49_48_pairsG : List (Nat × Nat) := [(50, 54), (52, 54), (52, 116), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (112, 116), (112, 120), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd49_48_r1sG : List Nat := [50, 52, 52, 56, 58, 58, 60, 60, 112, 112, 114, 114]
set_option maxRecDepth 100000 in
def Sd49_48_r2sG : List Nat := [54, 54, 116, 120, 62, 122, 62, 124, 116, 120, 118, 122]
def Sd49_48_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd49_48_pool6G : List Nat := []
def Sd49_48_xsM : List Nat := roots_d49_48.map (· &&& dom_d49_48)
def Sd49_48_goalM : Nat := goalT &&& dom_d49_48
def Sd49_48_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd49_48_dictT : Nat → List Nat
  | 0 => [(4919056692995424256 * 18446744073709551616 + 4919056692995424256), (5787125521171087360 * 18446744073709551616 + 5787125521171087360), (6124895493223874560 * 18446744073709551616 + 6124895493223874560), (6148820866244280320 * 18446744073709551616 + 0)]
  | _ => []
def Sd49_48_wireAt (i : Nat) : Nat := (Sd49_48_dictT (i / 64)).getD (i % 64) 0
def Sd49_48_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd49_48_stT : Nat → Nat → List (List Nat)
  | 3 => Sd49_48_stT_L3
  | _ => fun _ => []
def Sd49_48_SS (s j : Nat) : List Nat := ((Sd49_48_stT s (j / 64)).getD (j % 64) []).map Sd49_48_wireAt
def Sd49_48_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd49_48_SS s j).map (fun w => (w, projBit Sd49_48_r1sG w, projBit Sd49_48_r2sG w))
theorem Sd49_48_SD_eq (s j : Nat) :
    Sd49_48_SD s j = (Sd49_48_SS s j).map (fun w => (w, projBit Sd49_48_r1sG w, projBit Sd49_48_r2sG w)) := rfl
def Sd49_48_htAt (s i : Nat) : Nat := hk 0 (Sd49_48_SS s i)
def Sd49_48_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd49_48_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd49_48_btT : Nat → Nat → List Nat
  | 3 => Sd49_48_btT_L3
  | _ => fun _ => []
def Sd49_48_btAt (s b : Nat) : Nat := (Sd49_48_btT s (b / 64)).getD (b % 64) 0
def Sd49_48_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd49_48_htAt s) (Sd49_48_NN s) h1 4 (Sd49_48_btAt s (h1 % Sd49_48_BM s))
def Sd49_48_idx (s : Nat) (zs : List Nat) : Nat := Sd49_48_idxH s (hk 0 zs)
def Sd49_48_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd49_48_CM : Nat → Nat
  | _ => 1
def Sd49_48_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd49_48_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd49_48_cbAt (s b : Nat) : Nat := (Sd49_48_cbT s (b / 64)).getD (b % 64) 0
def Sd49_48_cpAt (s i : Nat) : Nat := (Sd49_48_cpT s (i / 64)).getD (i % 64) 0
def Sd49_48_cvAt (k : Nat) : Nat :=
  let e := (Sd49_48_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd49_48_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd49_48_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd49_48_cpAt s) (fun k => Sd49_48_checkCutByIdx s ws (Sd49_48_cvAt k)) (h1 / Sd49_48_CM s) 12
    (Sd49_48_cbAt s (h1 % Sd49_48_CM s)) (Sd49_48_cbAt s (h1 % Sd49_48_CM s + 1))
def Sd49_48_cutHit (s : Nat) (ws : List Nat) : Bool := Sd49_48_cutHitH s (hk 0 ws) ws
theorem Sd49_48_cutHitH_sound {u ys} (h : Sd49_48_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d49_48 Sd49_48_goalM u ys := by
  unfold Sd49_48_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd49_48_checkCutByIdx u ys (Sd49_48_cvAt k) = true := hk1
  unfold Sd49_48_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd49_48_cutHit_sound {u ys} (h : Sd49_48_cutHit u ys = true) : ¬ RunD dom_d49_48 Sd49_48_goalM u ys := Sd49_48_cutHitH_sound h
def Sd49_48_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), (17361641481138401520, 60)]]
theorem Sd49_48_symsG_ok : Sd49_48_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d49_48 == dom_d49_48) && (applyMoves ms Sd49_48_goalM == Sd49_48_goalM)) = true := by decide +kernel
def Sd49_48_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd49_48_xsG : List Nat := []
def Sd49_48_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd49_48_symsG cz (hk 0 cz)
def Sd49_48_oriC (zs : List Nat) : List Nat := capply dom_d49_48 Sd49_48_goalM (csel (ckeys Sd49_48_xsG Sd49_48_goalM zs) Sd49_48_netG) zs
def Sd49_48_ori (zs : List Nat) : List Nat := Sd49_48_oriP (Sd49_48_oriC zs)
theorem Sd49_48_ori_ok {u ys} (h : RunD dom_d49_48 Sd49_48_goalM u ys) : RunD dom_d49_48 Sd49_48_goalM u (Sd49_48_ori ys) :=
  pickMin_runD 0 (Sd49_48_oriC ys) (capply_runD (csel (ckeys Sd49_48_xsG Sd49_48_goalM ys) Sd49_48_netG) ys h) Sd49_48_symsG (Sd49_48_oriC ys) (hk 0 (Sd49_48_oriC ys)) Sd49_48_symsG_ok (capply_runD (csel (ckeys Sd49_48_xsG Sd49_48_goalM ys) Sd49_48_netG) ys h)
def Sd49_48_Z (s : Nat) := bar dom_d49_48 Sd49_48_goalM Sd49_48_pairsG Sd49_48_r1sG Sd49_48_r2sG Sd49_48_mpG Sd49_48_SD Sd49_48_SS Sd49_48_NN Sd49_48_htAt Sd49_48_idxH Sd49_48_ori 0 Sd49_48_pool6G Sd49_48_cutHitH s
theorem Sd49_48_z0 : ∀ i, 0 ≤ i → i < 0 → Sd49_48_Z 0 i = true := by omega
theorem Sd49_48_z1 : ∀ i, 0 ≤ i → i < 0 → Sd49_48_Z 1 i = true := by omega
theorem Sd49_48_z2 : ∀ i, 0 ≤ i → i < 0 → Sd49_48_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_48_z3 : ∀ i, 0 ≤ i → i < 1 → Sd49_48_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd49_48_Z 3) 1 0 = true)
theorem Sd49_48_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd49_48_NN s, Sd49_48_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd49_48_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_48_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_48_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd49_48_z3 i (Nat.zero_le i) hi
def Sd49_48_RootG (s : Nat) : Bool :=
  scr dom_d49_48 Sd49_48_goalM s Sd49_48_pool6G Sd49_48_xsM || Sd49_48_cutHit s (Sd49_48_ori Sd49_48_xsM) || found Sd49_48_SS Sd49_48_NN Sd49_48_idx s (Sd49_48_ori Sd49_48_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd49_48_rootChecked : span Sd49_48_RootG 1 3 = true := by decide +kernel
theorem Sd49_48_proper_failG : ∀ zs ∈ Sd49_48_xsM.sublists, zs ≠ Sd49_48_xsM → unorientedCov Sd49_48_pairsG zs = false := by decide +kernel
theorem Sd49_48_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d49_48 Sd49_48_goalM s Sd49_48_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd49_48_rootChecked s hmin (by omega)
  unfold Sd49_48_RootG at hr
  rw [scr_no Sd49_48_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd49_48_cutHit_sound hcut (Sd49_48_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd49_48_SD_eq (by decide +kernel) Sd49_48_ori_ok Sd49_48_cutHitH_sound Sd49_48_checked s hs _ hf.1 (Run.perm hf.2 (Sd49_48_ori_ok h))
theorem Sd49_48_noCircuit : Lower dom_d49_48 roots_d49_48 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d49_48 goalT := by
    have h0 : isConstB dom_d49_48 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd49_48_xsM ∧ ws.Perm zs := by
    refine ⟨Sd49_48_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd49_48_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd49_48_xsM
  · subst heq; exact Sd49_48_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd49_48_pairsG (by decide +kernel) hrun'
    have hbad := Sd49_48_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d49_48 : Lower dom_d49_48 roots_d49_48 goalT 4 := Sd49_48_noCircuit

def dom_d67_64 : Nat := (1229782938247303441 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_64 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd67_64_pairsG : List (Nat × Nat) := [(68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 88), (84, 92), (84, 116), (96, 100), (96, 104), (112, 116), (112, 120)]
set_option maxRecDepth 100000 in
def Sd67_64_r1sG : List Nat := [68, 72, 72, 76, 76, 80, 84, 84, 96, 96, 112, 112]
set_option maxRecDepth 100000 in
def Sd67_64_r2sG : List Nat := [100, 88, 104, 92, 108, 88, 92, 116, 100, 104, 116, 120]
def Sd67_64_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd67_64_pool6G : List Nat := []
def Sd67_64_xsM : List Nat := roots_d67_64.map (· &&& dom_d67_64)
def Sd67_64_goalM : Nat := goalT &&& dom_d67_64
def Sd67_64_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd67_64_dictT : Nat → List Nat
  | 0 => [(1157442765409226768 * 18446744073709551616 + 0), (1224997790627664128 * 18446744073709551616 + 0), (1229764173535182848 * 18446744073709551616 + 0), (1229782937960972288 * 18446744073709551616 + 0)]
  | _ => []
def Sd67_64_wireAt (i : Nat) : Nat := (Sd67_64_dictT (i / 64)).getD (i % 64) 0
def Sd67_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd67_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd67_64_stT_L3
  | _ => fun _ => []
def Sd67_64_SS (s j : Nat) : List Nat := ((Sd67_64_stT s (j / 64)).getD (j % 64) []).map Sd67_64_wireAt
def Sd67_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd67_64_SS s j).map (fun w => (w, projBit Sd67_64_r1sG w, projBit Sd67_64_r2sG w))
theorem Sd67_64_SD_eq (s j : Nat) :
    Sd67_64_SD s j = (Sd67_64_SS s j).map (fun w => (w, projBit Sd67_64_r1sG w, projBit Sd67_64_r2sG w)) := rfl
def Sd67_64_htAt (s i : Nat) : Nat := hk 0 (Sd67_64_SS s i)
def Sd67_64_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd67_64_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd67_64_btT : Nat → Nat → List Nat
  | 3 => Sd67_64_btT_L3
  | _ => fun _ => []
def Sd67_64_btAt (s b : Nat) : Nat := (Sd67_64_btT s (b / 64)).getD (b % 64) 0
def Sd67_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd67_64_htAt s) (Sd67_64_NN s) h1 4 (Sd67_64_btAt s (h1 % Sd67_64_BM s))
def Sd67_64_idx (s : Nat) (zs : List Nat) : Nat := Sd67_64_idxH s (hk 0 zs)
def Sd67_64_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd67_64_CM : Nat → Nat
  | _ => 1
def Sd67_64_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_64_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd67_64_cbAt (s b : Nat) : Nat := (Sd67_64_cbT s (b / 64)).getD (b % 64) 0
def Sd67_64_cpAt (s i : Nat) : Nat := (Sd67_64_cpT s (i / 64)).getD (i % 64) 0
def Sd67_64_cvAt (k : Nat) : Nat :=
  let e := (Sd67_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd67_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd67_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd67_64_cpAt s) (fun k => Sd67_64_checkCutByIdx s ws (Sd67_64_cvAt k)) (h1 / Sd67_64_CM s) 12
    (Sd67_64_cbAt s (h1 % Sd67_64_CM s)) (Sd67_64_cbAt s (h1 % Sd67_64_CM s + 1))
def Sd67_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd67_64_cutHitH s (hk 0 ws) ws
theorem Sd67_64_cutHitH_sound {u ys} (h : Sd67_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d67_64 Sd67_64_goalM u ys := by
  unfold Sd67_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd67_64_checkCutByIdx u ys (Sd67_64_cvAt k) = true := hk1
  unfold Sd67_64_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd67_64_cutHit_sound {u ys} (h : Sd67_64_cutHit u ys = true) : ¬ RunD dom_d67_64 Sd67_64_goalM u ys := Sd67_64_cutHitH_sound h
def Sd67_64_symsG : List (List (Nat × Nat)) := [[((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd67_64_symsG_ok : Sd67_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d67_64 == dom_d67_64) && (applyMoves ms Sd67_64_goalM == Sd67_64_goalM)) = true := by decide +kernel
def Sd67_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd67_64_xsG : List Nat := []
def Sd67_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd67_64_symsG cz (hk 0 cz)
def Sd67_64_oriC (zs : List Nat) : List Nat := capply dom_d67_64 Sd67_64_goalM (csel (ckeys Sd67_64_xsG Sd67_64_goalM zs) Sd67_64_netG) zs
def Sd67_64_ori (zs : List Nat) : List Nat := Sd67_64_oriP (Sd67_64_oriC zs)
theorem Sd67_64_ori_ok {u ys} (h : RunD dom_d67_64 Sd67_64_goalM u ys) : RunD dom_d67_64 Sd67_64_goalM u (Sd67_64_ori ys) :=
  pickMin_runD 0 (Sd67_64_oriC ys) (capply_runD (csel (ckeys Sd67_64_xsG Sd67_64_goalM ys) Sd67_64_netG) ys h) Sd67_64_symsG (Sd67_64_oriC ys) (hk 0 (Sd67_64_oriC ys)) Sd67_64_symsG_ok (capply_runD (csel (ckeys Sd67_64_xsG Sd67_64_goalM ys) Sd67_64_netG) ys h)
def Sd67_64_Z (s : Nat) := bar dom_d67_64 Sd67_64_goalM Sd67_64_pairsG Sd67_64_r1sG Sd67_64_r2sG Sd67_64_mpG Sd67_64_SD Sd67_64_SS Sd67_64_NN Sd67_64_htAt Sd67_64_idxH Sd67_64_ori 0 Sd67_64_pool6G Sd67_64_cutHitH s
theorem Sd67_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd67_64_Z 0 i = true := by omega
theorem Sd67_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd67_64_Z 1 i = true := by omega
theorem Sd67_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd67_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd67_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd67_64_Z 3) 1 0 = true)
theorem Sd67_64_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd67_64_NN s, Sd67_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd67_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd67_64_z3 i (Nat.zero_le i) hi
def Sd67_64_RootG (s : Nat) : Bool :=
  scr dom_d67_64 Sd67_64_goalM s Sd67_64_pool6G Sd67_64_xsM || Sd67_64_cutHit s (Sd67_64_ori Sd67_64_xsM) || found Sd67_64_SS Sd67_64_NN Sd67_64_idx s (Sd67_64_ori Sd67_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd67_64_rootChecked : span Sd67_64_RootG 1 3 = true := by decide +kernel
theorem Sd67_64_proper_failG : ∀ zs ∈ Sd67_64_xsM.sublists, zs ≠ Sd67_64_xsM → unorientedCov Sd67_64_pairsG zs = false := by decide +kernel
theorem Sd67_64_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d67_64 Sd67_64_goalM s Sd67_64_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd67_64_rootChecked s hmin (by omega)
  unfold Sd67_64_RootG at hr
  rw [scr_no Sd67_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd67_64_cutHit_sound hcut (Sd67_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd67_64_SD_eq (by decide +kernel) Sd67_64_ori_ok Sd67_64_cutHitH_sound Sd67_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd67_64_ori_ok h))
theorem Sd67_64_noCircuit : Lower dom_d67_64 roots_d67_64 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d67_64 goalT := by
    have h0 : isConstB dom_d67_64 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd67_64_xsM ∧ ws.Perm zs := by
    refine ⟨Sd67_64_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd67_64_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd67_64_xsM
  · subst heq; exact Sd67_64_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd67_64_pairsG (by decide +kernel) hrun'
    have hbad := Sd67_64_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d67_64 : Lower dom_d67_64 roots_d67_64 goalT 4 := Sd67_64_noCircuit

def dom_d1_0 : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
set_option maxRecDepth 100000 in
def roots_d1_0 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_0_pairsG : List (Nat × Nat) := [(22, 54), (24, 88), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 54), (38, 102), (40, 104), (42, 106), (44, 108), (46, 62), (46, 110), (50, 54), (52, 54), (52, 116), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (96, 104), (98, 102), (98, 106), (112, 116), (112, 120), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd1_0_r1sG : List Nat := [22, 24, 26, 28, 30, 30, 36, 38, 38, 40, 42, 44, 46, 46, 50, 52, 52, 56, 58, 58, 60, 60, 68, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 96, 96, 98, 98, 112, 112, 114, 114]
set_option maxRecDepth 100000 in
def Sd1_0_r2sG : List Nat := [54, 88, 90, 92, 62, 94, 100, 54, 102, 104, 106, 108, 62, 110, 54, 54, 116, 120, 62, 122, 62, 124, 100, 102, 88, 104, 90, 106, 92, 108, 94, 110, 88, 90, 92, 116, 94, 118, 100, 104, 102, 106, 116, 120, 118, 122]
def Sd1_0_mpG : Nat := 2 ^ 46 - 1
set_option maxRecDepth 100000 in
def Sd1_0_pool6G : List Nat := []
def Sd1_0_xsM : List Nat := roots_d1_0.map (· &&& dom_d1_0)
def Sd1_0_goalM : Nat := goalT &&& dom_d1_0
def Sd1_0_NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd1_0_dictT : Nat → List Nat
  | 0 => [(4919131752989213764 * 18446744073709551616 + 4919131752989213764), (6147507294872556800 * 18446744073709551616 + 5787213825698693120), (6148820867675914240 * 18446744073709551616 + 6148820867675914240), (6148914689804861440 * 18446744073709551616 + 0), (5787213825698693120 * 18446744073709551616 + 5787213825698693120), (6124988953138320640 * 18446744073709551616 + 0), (6148914689804861440 * 18446744073709551616 + 6148914689804861440), (6148914691236517205 * 18446744073709551616 + 0), (5787213827046133840 * 18446744073709551616 + 5787213827046133840), (4629771060558954496 * 18446744073709551616 + 4629771060558954496), (6124988953138320640 * 18446744073709551616 + 6124988953138320640), (6148820867675914240 * 18446744073709551616 + 0), (4919131751843889152 * 18446744073709551616 + 4919131751843889152), (1431655765 * 18446744073709551616 + 1431655765), (4919056694140731392 * 18446744073709551616 + 4919056694140731392), 6148914691236517205, (93823560602965 * 18446744073709551616 + 93823560602965)]
  | _ => []
def Sd1_0_wireAt (i : Nat) : Nat := (Sd1_0_dictT (i / 64)).getD (i % 64) 0
def Sd1_0_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd1_0_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 5, 2, 3], [0, 1, 2, 6, 7]]
  | _ => []
def Sd1_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 8, 5, 2, 3, 6], [9, 4, 10, 2, 6, 7], [0, 4, 10, 2, 3, 7], [0, 4, 5, 2, 6, 7]]
  | _ => []
def Sd1_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 8, 10, 11, 2, 6, 7], [12, 8, 10, 2, 6, 7], [0, 8, 5, 2, 6, 7], [0, 4, 10, 2, 6, 7], [13, 0, 8, 10, 2, 7], [14, 8, 10, 2, 6, 7], [15, 0, 8, 10, 2, 6], [0, 8, 10, 2, 3, 6, 7], [16, 0, 8, 10, 6, 7]]
  | _ => []
def Sd1_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 8, 10, 2, 6, 7]]
  | _ => []
def Sd1_0_stT : Nat → Nat → List (List Nat)
  | 3 => Sd1_0_stT_L3
  | 4 => Sd1_0_stT_L4
  | 5 => Sd1_0_stT_L5
  | 6 => Sd1_0_stT_L6
  | 7 => Sd1_0_stT_L7
  | _ => fun _ => []
def Sd1_0_SS (s j : Nat) : List Nat := ((Sd1_0_stT s (j / 64)).getD (j % 64) []).map Sd1_0_wireAt
def Sd1_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w))
theorem Sd1_0_SD_eq (s j : Nat) :
    Sd1_0_SD s j = (Sd1_0_SS s j).map (fun w => (w, projBit Sd1_0_r1sG w, projBit Sd1_0_r2sG w)) := rfl
def Sd1_0_htAt (s i : Nat) : Nat := hk 0 (Sd1_0_SS s i)
def Sd1_0_BM : Nat → Nat
  | 3 => 2
  | 4 => 4
  | 5 => 7
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd1_0_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_0_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd1_0_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 3]
  | _ => []
def Sd1_0_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 4, 5, 5, 6, 6, 7, 8, 8, 9]
  | _ => []
def Sd1_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_0_btT : Nat → Nat → List Nat
  | 3 => Sd1_0_btT_L3
  | 4 => Sd1_0_btT_L4
  | 5 => Sd1_0_btT_L5
  | 6 => Sd1_0_btT_L6
  | 7 => Sd1_0_btT_L7
  | _ => fun _ => []
def Sd1_0_btAt (s b : Nat) : Nat := (Sd1_0_btT s (b / 64)).getD (b % 64) 0
def Sd1_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_0_htAt s) (Sd1_0_NN s) h1 4 (Sd1_0_btAt s (h1 % Sd1_0_BM s))
def Sd1_0_idx (s : Nat) (zs : List Nat) : Nat := Sd1_0_idxH s (hk 0 zs)
def Sd1_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(1342980610, 0), (803075, 0), (5, 0), (4, 0), (0, 0), (3, 0), (803074, 0), (1065217, 0), (524545, 0), (1065216, 0), (524546, 0), (786688, 0), (786689, 0), (1, 0), (2, 0)]
  | _ => []
def Sd1_0_CM : Nat → Nat
  | 4 => 2
  | 5 => 15
  | 6 => 21
  | _ => 1
def Sd1_0_cpT_L4 : Nat → List Nat
  | 0 => [70717467131905, 80370465701890, 41890376122368]
  | _ => []
def Sd1_0_cpT_L5 : Nat → List Nat
  | 0 => [8887606181890, 8342239772682, 18140971532292, 5380937744392, 14513619468290, 2463720341510, 7449775046665, 79275950083, 12336908664837, 14832675651585, 11020578521094, 1451631181827, 2397955096581, 8290579972099, 18071257612295, 7744990609410, 13056112918530, 13277865050124, 18137008046084, 10821737054213, 16661606105095, 17109296414722, 16521836953603, 1530275692548, 2811473625095, 6282362421250, 9457992531979, 11041308868617]
  | _ => []
def Sd1_0_cpT_L6 : Nat → List Nat
  | 0 => [5615083388942, 8736248758286, 10804792459268, 1093054103556, 2446825291780, 2496579043332, 2349551124494, 6084398088205, 6574791458829, 7478358900740, 13142229057550, 3376681713669, 899232759812, 3095844421636, 2769166663683, 1248209010701, 5202521030670, 8866657140750, 8326714621966, 10611746930691, 7640478318595, 9970926288900, 13384843788301, 3655114358797, 10300000305154, 5234686623749, 10569045901325, 3410130960388, 7254429925389, 10996904230925, 11071319769092, 3591701725188, 4987995357188, 5062410895364, 8306340659214, 10805938159629, 11589583634437, 2069770403853, 7862207447053, 1268465205252]
  | _ => []
def Sd1_0_cpT : Nat → Nat → List Nat
  | 4 => Sd1_0_cpT_L4
  | 5 => Sd1_0_cpT_L5
  | 6 => Sd1_0_cpT_L6
  | _ => fun _ => []
def Sd1_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3]
  | _ => []
def Sd1_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 3, 5, 7, 10, 11, 15, 19, 19, 19, 22, 23, 28]
  | _ => []
def Sd1_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 6, 6, 9, 11, 12, 12, 14, 15, 18, 18, 20, 23, 25, 27, 31, 32, 37, 39, 40]
  | _ => []
def Sd1_0_cbT : Nat → Nat → List Nat
  | 4 => Sd1_0_cbT_L4
  | 5 => Sd1_0_cbT_L5
  | 6 => Sd1_0_cbT_L6
  | _ => fun _ => []
def Sd1_0_cbAt (s b : Nat) : Nat := (Sd1_0_cbT s (b / 64)).getD (b % 64) 0
def Sd1_0_cpAt (s i : Nat) : Nat := (Sd1_0_cpT s (i / 64)).getD (i % 64) 0
def Sd1_0_cvAt (k : Nat) : Nat :=
  let e := (Sd1_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 6 s ws hint
  | 1 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 2 => checkCutEntry dom_d9_8 roots_d9_8 6 s ws hint
  | 3 => checkCutEntry dom_d17_16 roots_d17_16 5 s ws hint
  | 4 => checkCutEntry dom_d49_48 roots_d49_48 4 s ws hint
  | 5 => checkCutEntry dom_d67_64 roots_d67_64 4 s ws hint
  | _ => false
def Sd1_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_0_cpAt s) (fun k => Sd1_0_checkCutByIdx s ws (Sd1_0_cvAt k)) (h1 / Sd1_0_CM s) 12
    (Sd1_0_cbAt s (h1 % Sd1_0_CM s)) (Sd1_0_cbAt s (h1 % Sd1_0_CM s + 1))
def Sd1_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_0_cutHitH s (hk 0 ws) ws
theorem Sd1_0_cutHitH_sound {u ys} (h : Sd1_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := by
  unfold Sd1_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_0_checkCutByIdx u ys (Sd1_0_cvAt k) = true := hk1
  unfold Sd1_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_64 _ hc
  · contradiction
theorem Sd1_0_cutHit_sound {u ys} (h : Sd1_0_cutHit u ys = true) : ¬ RunD dom_d1_0 Sd1_0_goalM u ys := Sd1_0_cutHitH_sound h
def Sd1_0_symsG : List (List (Nat × Nat)) := []
theorem Sd1_0_symsG_ok : Sd1_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_0 == dom_d1_0) && (applyMoves ms Sd1_0_goalM == Sd1_0_goalM)) = true := by decide +kernel
def Sd1_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_0_xsG : List Nat := []
def Sd1_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_0_symsG cz (hk 0 cz)
def Sd1_0_oriC (zs : List Nat) : List Nat := capply dom_d1_0 Sd1_0_goalM (csel (ckeys Sd1_0_xsG Sd1_0_goalM zs) Sd1_0_netG) zs
def Sd1_0_ori (zs : List Nat) : List Nat := Sd1_0_oriP (Sd1_0_oriC zs)
theorem Sd1_0_ori_ok {u ys} (h : RunD dom_d1_0 Sd1_0_goalM u ys) : RunD dom_d1_0 Sd1_0_goalM u (Sd1_0_ori ys) :=
  pickMin_runD 0 (Sd1_0_oriC ys) (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h) Sd1_0_symsG (Sd1_0_oriC ys) (hk 0 (Sd1_0_oriC ys)) Sd1_0_symsG_ok (capply_runD (csel (ckeys Sd1_0_xsG Sd1_0_goalM ys) Sd1_0_netG) ys h)
def Sd1_0_Z (s : Nat) := bar dom_d1_0 Sd1_0_goalM Sd1_0_pairsG Sd1_0_r1sG Sd1_0_r2sG Sd1_0_mpG Sd1_0_SD Sd1_0_SS Sd1_0_NN Sd1_0_htAt Sd1_0_idxH Sd1_0_ori 0 Sd1_0_pool6G Sd1_0_cutHitH s
theorem Sd1_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 0 i = true := by omega
theorem Sd1_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 1 i = true := by omega
theorem Sd1_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_0_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z3 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z4 : ∀ i, 0 ≤ i → i < 2 → Sd1_0_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z5 : ∀ i, 0 ≤ i → i < 4 → Sd1_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 5) 4 0 = true)
theorem Sd1_0_z6_0 : span (Sd1_0_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_0_z6_1 : span (Sd1_0_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_0_z6_2 : span (Sd1_0_Z 6) 1 8 = true := by decide +kernel
theorem Sd1_0_z6 : ∀ i, 0 ≤ i → i < 9 → Sd1_0_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_0_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_0_z6_1 i (by omega) (by omega) else span_ok Sd1_0_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_z7 : ∀ i, 0 ≤ i → i < 1 → Sd1_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd1_0_Z 7) 1 0 = true)
theorem Sd1_0_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd1_0_NN s, Sd1_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_0_z7 i (Nat.zero_le i) hi
def Sd1_0_RootG (s : Nat) : Bool :=
  scr dom_d1_0 Sd1_0_goalM s Sd1_0_pool6G Sd1_0_xsM || Sd1_0_cutHit s (Sd1_0_ori Sd1_0_xsM) || found Sd1_0_SS Sd1_0_NN Sd1_0_idx s (Sd1_0_ori Sd1_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_0_rootChecked : span Sd1_0_RootG 3 5 = true := by decide +kernel
theorem Sd1_0_proper_failG : ∀ zs ∈ Sd1_0_xsM.sublists, zs ≠ Sd1_0_xsM → unorientedCov Sd1_0_pairsG zs = false := by decide +kernel
theorem Sd1_0_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d1_0 Sd1_0_goalM s Sd1_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_0_rootChecked s hmin (by omega)
  unfold Sd1_0_RootG at hr
  rw [scr_no Sd1_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_0_cutHit_sound hcut (Sd1_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_0_SD_eq (by decide +kernel) Sd1_0_ori_ok Sd1_0_cutHitH_sound Sd1_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_0_ori_ok h))
theorem Sd1_0_noCircuit : Lower dom_d1_0 roots_d1_0 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d1_0 goalT := by
    have h0 : isConstB dom_d1_0 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd1_0_xsM ∧ ws.Perm zs := by
    refine ⟨Sd1_0_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd1_0_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd1_0_xsM
  · subst heq; exact Sd1_0_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd1_0_pairsG (by decide +kernel) hrun'
    have hbad := Sd1_0_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d1_0 : Lower dom_d1_0 roots_d1_0 goalT 8 := Sd1_0_noCircuit

def dom_d15_15 : Nat := (9223512776490647552 * 18446744073709551616 + 9223512776490647552)
set_option maxRecDepth 100000 in
def roots_d15_15 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_15_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (47, 63), (47, 111), (79, 95), (79, 111)]
set_option maxRecDepth 100000 in
def Sd15_15_r1sG : List Nat := [31, 31, 47, 47, 79, 79]
set_option maxRecDepth 100000 in
def Sd15_15_r2sG : List Nat := [63, 95, 63, 111, 95, 111]
def Sd15_15_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_15_pool6G : List Nat := []
def Sd15_15_xsM : List Nat := roots_d15_15.map (· &&& dom_d15_15)
def Sd15_15_goalM : Nat := goalT &&& dom_d15_15
def Sd15_15_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_15_dictT : Nat → List Nat
  | 0 => [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9223512776490647552 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_15_wireAt (i : Nat) : Nat := (Sd15_15_dictT (i / 64)).getD (i % 64) 0
def Sd15_15_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_15_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_15_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_15_stT_L2
  | 3 => Sd15_15_stT_L3
  | _ => fun _ => []
def Sd15_15_SS (s j : Nat) : List Nat := ((Sd15_15_stT s (j / 64)).getD (j % 64) []).map Sd15_15_wireAt
def Sd15_15_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_15_SS s j).map (fun w => (w, projBit Sd15_15_r1sG w, projBit Sd15_15_r2sG w))
theorem Sd15_15_SD_eq (s j : Nat) :
    Sd15_15_SD s j = (Sd15_15_SS s j).map (fun w => (w, projBit Sd15_15_r1sG w, projBit Sd15_15_r2sG w)) := rfl
def Sd15_15_htAt (s i : Nat) : Nat := hk 0 (Sd15_15_SS s i)
def Sd15_15_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_15_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_15_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_15_btT : Nat → Nat → List Nat
  | 2 => Sd15_15_btT_L2
  | 3 => Sd15_15_btT_L3
  | _ => fun _ => []
def Sd15_15_btAt (s b : Nat) : Nat := (Sd15_15_btT s (b / 64)).getD (b % 64) 0
def Sd15_15_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_15_htAt s) (Sd15_15_NN s) h1 4 (Sd15_15_btAt s (h1 % Sd15_15_BM s))
def Sd15_15_idx (s : Nat) (zs : List Nat) : Nat := Sd15_15_idxH s (hk 0 zs)
def Sd15_15_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_15_CM : Nat → Nat
  | _ => 1
def Sd15_15_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_15_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_15_cbAt (s b : Nat) : Nat := (Sd15_15_cbT s (b / 64)).getD (b % 64) 0
def Sd15_15_cpAt (s i : Nat) : Nat := (Sd15_15_cpT s (i / 64)).getD (i % 64) 0
def Sd15_15_cvAt (k : Nat) : Nat :=
  let e := (Sd15_15_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_15_cpAt s) (fun k => Sd15_15_checkCutByIdx s ws (Sd15_15_cvAt k)) (h1 / Sd15_15_CM s) 12
    (Sd15_15_cbAt s (h1 % Sd15_15_CM s)) (Sd15_15_cbAt s (h1 % Sd15_15_CM s + 1))
def Sd15_15_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_15_cutHitH s (hk 0 ws) ws
theorem Sd15_15_cutHitH_sound {u ys} (h : Sd15_15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_15 Sd15_15_goalM u ys := by
  unfold Sd15_15_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_15_checkCutByIdx u ys (Sd15_15_cvAt k) = true := hk1
  unfold Sd15_15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_15_cutHit_sound {u ys} (h : Sd15_15_cutHit u ys = true) : ¬ RunD dom_d15_15 Sd15_15_goalM u ys := Sd15_15_cutHitH_sound h
def Sd15_15_symsG : List (List (Nat × Nat)) := []
theorem Sd15_15_symsG_ok : Sd15_15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_15 == dom_d15_15) && (applyMoves ms Sd15_15_goalM == Sd15_15_goalM)) = true := by decide +kernel
def Sd15_15_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_15_xsG : List Nat := [(9223372039002259456 * 18446744073709551616 + 9223372039002259456), (9223512774343131136 * 18446744073709551616 + 9223512774343131136), (9223512776490647552 * 18446744073709551616 + 0)]
def Sd15_15_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_15_symsG cz (hk 0 cz)
def Sd15_15_oriC (zs : List Nat) : List Nat := capply dom_d15_15 Sd15_15_goalM (csel (ckeys Sd15_15_xsG Sd15_15_goalM zs) Sd15_15_netG) zs
def Sd15_15_ori (zs : List Nat) : List Nat := Sd15_15_oriP (Sd15_15_oriC zs)
theorem Sd15_15_ori_ok {u ys} (h : RunD dom_d15_15 Sd15_15_goalM u ys) : RunD dom_d15_15 Sd15_15_goalM u (Sd15_15_ori ys) :=
  pickMin_runD 0 (Sd15_15_oriC ys) (capply_runD (csel (ckeys Sd15_15_xsG Sd15_15_goalM ys) Sd15_15_netG) ys h) Sd15_15_symsG (Sd15_15_oriC ys) (hk 0 (Sd15_15_oriC ys)) Sd15_15_symsG_ok (capply_runD (csel (ckeys Sd15_15_xsG Sd15_15_goalM ys) Sd15_15_netG) ys h)
def Sd15_15_Z (s : Nat) := bar dom_d15_15 Sd15_15_goalM Sd15_15_pairsG Sd15_15_r1sG Sd15_15_r2sG Sd15_15_mpG Sd15_15_SD Sd15_15_SS Sd15_15_NN Sd15_15_htAt Sd15_15_idxH Sd15_15_ori 0 Sd15_15_pool6G Sd15_15_cutHitH s
theorem Sd15_15_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_15_Z 0 i = true := by omega
theorem Sd15_15_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_15_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_15_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_15_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_15_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_15_Z 3) 1 0 = true)
theorem Sd15_15_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_15_NN s, Sd15_15_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_15_z3 i (Nat.zero_le i) hi
def Sd15_15_RootG (s : Nat) : Bool :=
  scr dom_d15_15 Sd15_15_goalM s Sd15_15_pool6G Sd15_15_xsM || Sd15_15_cutHit s (Sd15_15_ori Sd15_15_xsM) || found Sd15_15_SS Sd15_15_NN Sd15_15_idx s (Sd15_15_ori Sd15_15_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_15_rootChecked : span Sd15_15_RootG 2 2 = true := by decide +kernel
theorem Sd15_15_proper_failG : ∀ zs ∈ Sd15_15_xsM.sublists, zs ≠ Sd15_15_xsM → unorientedCov Sd15_15_pairsG zs = false := by decide +kernel
theorem Sd15_15_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_15 Sd15_15_goalM s Sd15_15_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_15_rootChecked s hmin (by omega)
  unfold Sd15_15_RootG at hr
  rw [scr_no Sd15_15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_15_cutHit_sound hcut (Sd15_15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_15_SD_eq (by decide +kernel) Sd15_15_ori_ok Sd15_15_cutHitH_sound Sd15_15_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_15_ori_ok h))
theorem Sd15_15_noCircuit : Lower dom_d15_15 roots_d15_15 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d15_15 goalT := by
    have h0 : isConstB dom_d15_15 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd15_15_xsM ∧ ws.Perm zs := by
    refine ⟨Sd15_15_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd15_15_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd15_15_xsM
  · subst heq; exact Sd15_15_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd15_15_pairsG (by decide +kernel) hrun'
    have hbad := Sd15_15_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d15_15 : Lower dom_d15_15 roots_d15_15 goalT 4 := Sd15_15_noCircuit

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 87, 95)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 51, 55)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d42_34 : Nat := (57421771422302208 * 18446744073709551616 + 57421771422302208)
set_option maxRecDepth 100000 in
def roots_d42_34 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd42_34_pairsG : List (Nat × Nat) := [(35, 99), (38, 54), (38, 102), (39, 55), (39, 103), (50, 54), (51, 55), (51, 115), (98, 99), (98, 102), (114, 115), (114, 118)]
set_option maxRecDepth 100000 in
def Sd42_34_r1sG : List Nat := [35, 38, 38, 39, 39, 50, 51, 51, 98, 98, 114, 114]
set_option maxRecDepth 100000 in
def Sd42_34_r2sG : List Nat := [99, 54, 102, 55, 103, 54, 55, 115, 99, 102, 115, 118]
def Sd42_34_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd42_34_pool6G : List Nat := []
def Sd42_34_xsM : List Nat := roots_d42_34.map (· &&& dom_d42_34)
def Sd42_34_goalM : Nat := goalT &&& dom_d42_34
def Sd42_34_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd42_34_dictT : Nat → List Nat
  | 0 => [(38281180948201472 * 18446744073709551616 + 38281180948201472), (54044020162166784 * 18446744073709551616 + 54044020162166784), (57420895248973824 * 18446744073709551616 + 57420895248973824), (57421771422302208 * 18446744073709551616 + 0)]
  | _ => []
def Sd42_34_wireAt (i : Nat) : Nat := (Sd42_34_dictT (i / 64)).getD (i % 64) 0
def Sd42_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd42_34_stT : Nat → Nat → List (List Nat)
  | 3 => Sd42_34_stT_L3
  | _ => fun _ => []
def Sd42_34_SS (s j : Nat) : List Nat := ((Sd42_34_stT s (j / 64)).getD (j % 64) []).map Sd42_34_wireAt
def Sd42_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd42_34_SS s j).map (fun w => (w, projBit Sd42_34_r1sG w, projBit Sd42_34_r2sG w))
theorem Sd42_34_SD_eq (s j : Nat) :
    Sd42_34_SD s j = (Sd42_34_SS s j).map (fun w => (w, projBit Sd42_34_r1sG w, projBit Sd42_34_r2sG w)) := rfl
def Sd42_34_htAt (s i : Nat) : Nat := hk 0 (Sd42_34_SS s i)
def Sd42_34_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd42_34_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd42_34_btT : Nat → Nat → List Nat
  | 3 => Sd42_34_btT_L3
  | _ => fun _ => []
def Sd42_34_btAt (s b : Nat) : Nat := (Sd42_34_btT s (b / 64)).getD (b % 64) 0
def Sd42_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd42_34_htAt s) (Sd42_34_NN s) h1 4 (Sd42_34_btAt s (h1 % Sd42_34_BM s))
def Sd42_34_idx (s : Nat) (zs : List Nat) : Nat := Sd42_34_idxH s (hk 0 zs)
def Sd42_34_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd42_34_CM : Nat → Nat
  | _ => 1
def Sd42_34_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd42_34_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd42_34_cbAt (s b : Nat) : Nat := (Sd42_34_cbT s (b / 64)).getD (b % 64) 0
def Sd42_34_cpAt (s i : Nat) : Nat := (Sd42_34_cpT s (i / 64)).getD (i % 64) 0
def Sd42_34_cvAt (k : Nat) : Nat :=
  let e := (Sd42_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd42_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd42_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd42_34_cpAt s) (fun k => Sd42_34_checkCutByIdx s ws (Sd42_34_cvAt k)) (h1 / Sd42_34_CM s) 12
    (Sd42_34_cbAt s (h1 % Sd42_34_CM s)) (Sd42_34_cbAt s (h1 % Sd42_34_CM s + 1))
def Sd42_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd42_34_cutHitH s (hk 0 ws) ws
theorem Sd42_34_cutHitH_sound {u ys} (h : Sd42_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d42_34 Sd42_34_goalM u ys := by
  unfold Sd42_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd42_34_checkCutByIdx u ys (Sd42_34_cvAt k) = true := hk1
  unfold Sd42_34_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd42_34_cutHit_sound {u ys} (h : Sd42_34_cutHit u ys = true) : ¬ RunD dom_d42_34 Sd42_34_goalM u ys := Sd42_34_cutHitH_sound h
def Sd42_34_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), (17361641481138401520, 60)]]
theorem Sd42_34_symsG_ok : Sd42_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d42_34 == dom_d42_34) && (applyMoves ms Sd42_34_goalM == Sd42_34_goalM)) = true := by decide +kernel
def Sd42_34_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd42_34_xsG : List Nat := []
def Sd42_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd42_34_symsG cz (hk 0 cz)
def Sd42_34_oriC (zs : List Nat) : List Nat := capply dom_d42_34 Sd42_34_goalM (csel (ckeys Sd42_34_xsG Sd42_34_goalM zs) Sd42_34_netG) zs
def Sd42_34_ori (zs : List Nat) : List Nat := Sd42_34_oriP (Sd42_34_oriC zs)
theorem Sd42_34_ori_ok {u ys} (h : RunD dom_d42_34 Sd42_34_goalM u ys) : RunD dom_d42_34 Sd42_34_goalM u (Sd42_34_ori ys) :=
  pickMin_runD 0 (Sd42_34_oriC ys) (capply_runD (csel (ckeys Sd42_34_xsG Sd42_34_goalM ys) Sd42_34_netG) ys h) Sd42_34_symsG (Sd42_34_oriC ys) (hk 0 (Sd42_34_oriC ys)) Sd42_34_symsG_ok (capply_runD (csel (ckeys Sd42_34_xsG Sd42_34_goalM ys) Sd42_34_netG) ys h)
def Sd42_34_Z (s : Nat) := bar dom_d42_34 Sd42_34_goalM Sd42_34_pairsG Sd42_34_r1sG Sd42_34_r2sG Sd42_34_mpG Sd42_34_SD Sd42_34_SS Sd42_34_NN Sd42_34_htAt Sd42_34_idxH Sd42_34_ori 0 Sd42_34_pool6G Sd42_34_cutHitH s
theorem Sd42_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd42_34_Z 0 i = true := by omega
theorem Sd42_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd42_34_Z 1 i = true := by omega
theorem Sd42_34_z2 : ∀ i, 0 ≤ i → i < 0 → Sd42_34_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd42_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd42_34_Z 3) 1 0 = true)
theorem Sd42_34_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd42_34_NN s, Sd42_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd42_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd42_34_z3 i (Nat.zero_le i) hi
def Sd42_34_RootG (s : Nat) : Bool :=
  scr dom_d42_34 Sd42_34_goalM s Sd42_34_pool6G Sd42_34_xsM || Sd42_34_cutHit s (Sd42_34_ori Sd42_34_xsM) || found Sd42_34_SS Sd42_34_NN Sd42_34_idx s (Sd42_34_ori Sd42_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd42_34_rootChecked : span Sd42_34_RootG 1 3 = true := by decide +kernel
theorem Sd42_34_proper_failG : ∀ zs ∈ Sd42_34_xsM.sublists, zs ≠ Sd42_34_xsM → unorientedCov Sd42_34_pairsG zs = false := by decide +kernel
theorem Sd42_34_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d42_34 Sd42_34_goalM s Sd42_34_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd42_34_rootChecked s hmin (by omega)
  unfold Sd42_34_RootG at hr
  rw [scr_no Sd42_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd42_34_cutHit_sound hcut (Sd42_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd42_34_SD_eq (by decide +kernel) Sd42_34_ori_ok Sd42_34_cutHitH_sound Sd42_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd42_34_ori_ok h))
theorem Sd42_34_noCircuit : Lower dom_d42_34 roots_d42_34 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d42_34 goalT := by
    have h0 : isConstB dom_d42_34 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd42_34_xsM ∧ ws.Perm zs := by
    refine ⟨Sd42_34_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd42_34_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd42_34_xsM
  · subst heq; exact Sd42_34_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd42_34_pairsG (by decide +kernel) hrun'
    have hbad := Sd42_34_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d42_34 : Lower dom_d42_34 roots_d42_34 goalT 4 := Sd42_34_noCircuit

def dom_d10_2 : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
set_option maxRecDepth 100000 in
def roots_d10_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d10_2 : Lower dom_d10_2 roots_d10_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((57421771422302208 * 18446744073709551616 + 57421771422302208), 22, 54)] (by decide +kernel) (by decide +kernel) low_d42_34

def dom_d19_19 : Nat := (9838113388281462784 * 18446744073709551616 + 9838113388281462784)
set_option maxRecDepth 100000 in
def roots_d19_19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_19_pairsG : List (Nat × Nat) := [(23, 55), (27, 91), (31, 63), (31, 95), (51, 55), (51, 115), (59, 63), (59, 123), (83, 91), (83, 115), (87, 95), (87, 119)]
set_option maxRecDepth 100000 in
def Sd19_19_r1sG : List Nat := [23, 27, 31, 31, 51, 51, 59, 59, 83, 83, 87, 87]
set_option maxRecDepth 100000 in
def Sd19_19_r2sG : List Nat := [55, 91, 63, 95, 55, 115, 63, 123, 91, 115, 95, 119]
def Sd19_19_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_19_pool6G : List Nat := []
def Sd19_19_xsM : List Nat := roots_d19_19.map (· &&& dom_d19_19)
def Sd19_19_goalM : Nat := goalT &&& dom_d19_19
def Sd19_19_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_19_dictT : Nat → List Nat
  | 0 => [(9259400836029612032 * 18446744073709551616 + 9259400836029612032), (9799832791439900672 * 18446744073709551616 + 9799832791439900672), (9838113385990848512 * 18446744073709551616 + 9838113385990848512), (9838113388281462784 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_19_wireAt (i : Nat) : Nat := (Sd19_19_dictT (i / 64)).getD (i % 64) 0
def Sd19_19_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_19_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_19_stT_L3
  | _ => fun _ => []
def Sd19_19_SS (s j : Nat) : List Nat := ((Sd19_19_stT s (j / 64)).getD (j % 64) []).map Sd19_19_wireAt
def Sd19_19_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_19_SS s j).map (fun w => (w, projBit Sd19_19_r1sG w, projBit Sd19_19_r2sG w))
theorem Sd19_19_SD_eq (s j : Nat) :
    Sd19_19_SD s j = (Sd19_19_SS s j).map (fun w => (w, projBit Sd19_19_r1sG w, projBit Sd19_19_r2sG w)) := rfl
def Sd19_19_htAt (s i : Nat) : Nat := hk 0 (Sd19_19_SS s i)
def Sd19_19_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_19_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd19_19_btT : Nat → Nat → List Nat
  | 3 => Sd19_19_btT_L3
  | _ => fun _ => []
def Sd19_19_btAt (s b : Nat) : Nat := (Sd19_19_btT s (b / 64)).getD (b % 64) 0
def Sd19_19_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_19_htAt s) (Sd19_19_NN s) h1 4 (Sd19_19_btAt s (h1 % Sd19_19_BM s))
def Sd19_19_idx (s : Nat) (zs : List Nat) : Nat := Sd19_19_idxH s (hk 0 zs)
def Sd19_19_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_19_CM : Nat → Nat
  | _ => 1
def Sd19_19_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_19_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_19_cbAt (s b : Nat) : Nat := (Sd19_19_cbT s (b / 64)).getD (b % 64) 0
def Sd19_19_cpAt (s i : Nat) : Nat := (Sd19_19_cpT s (i / 64)).getD (i % 64) 0
def Sd19_19_cvAt (k : Nat) : Nat :=
  let e := (Sd19_19_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_19_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_19_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_19_cpAt s) (fun k => Sd19_19_checkCutByIdx s ws (Sd19_19_cvAt k)) (h1 / Sd19_19_CM s) 12
    (Sd19_19_cbAt s (h1 % Sd19_19_CM s)) (Sd19_19_cbAt s (h1 % Sd19_19_CM s + 1))
def Sd19_19_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_19_cutHitH s (hk 0 ws) ws
theorem Sd19_19_cutHitH_sound {u ys} (h : Sd19_19_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_19 Sd19_19_goalM u ys := by
  unfold Sd19_19_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_19_checkCutByIdx u ys (Sd19_19_cvAt k) = true := hk1
  unfold Sd19_19_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_19_cutHit_sound {u ys} (h : Sd19_19_cutHit u ys = true) : ¬ RunD dom_d19_19 Sd19_19_goalM u ys := Sd19_19_cutHitH_sound h
def Sd19_19_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]]
theorem Sd19_19_symsG_ok : Sd19_19_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_19 == dom_d19_19) && (applyMoves ms Sd19_19_goalM == Sd19_19_goalM)) = true := by decide +kernel
def Sd19_19_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_19_xsG : List Nat := []
def Sd19_19_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_19_symsG cz (hk 0 cz)
def Sd19_19_oriC (zs : List Nat) : List Nat := capply dom_d19_19 Sd19_19_goalM (csel (ckeys Sd19_19_xsG Sd19_19_goalM zs) Sd19_19_netG) zs
def Sd19_19_ori (zs : List Nat) : List Nat := Sd19_19_oriP (Sd19_19_oriC zs)
theorem Sd19_19_ori_ok {u ys} (h : RunD dom_d19_19 Sd19_19_goalM u ys) : RunD dom_d19_19 Sd19_19_goalM u (Sd19_19_ori ys) :=
  pickMin_runD 0 (Sd19_19_oriC ys) (capply_runD (csel (ckeys Sd19_19_xsG Sd19_19_goalM ys) Sd19_19_netG) ys h) Sd19_19_symsG (Sd19_19_oriC ys) (hk 0 (Sd19_19_oriC ys)) Sd19_19_symsG_ok (capply_runD (csel (ckeys Sd19_19_xsG Sd19_19_goalM ys) Sd19_19_netG) ys h)
def Sd19_19_Z (s : Nat) := bar dom_d19_19 Sd19_19_goalM Sd19_19_pairsG Sd19_19_r1sG Sd19_19_r2sG Sd19_19_mpG Sd19_19_SD Sd19_19_SS Sd19_19_NN Sd19_19_htAt Sd19_19_idxH Sd19_19_ori 0 Sd19_19_pool6G Sd19_19_cutHitH s
theorem Sd19_19_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_19_Z 0 i = true := by omega
theorem Sd19_19_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_19_Z 1 i = true := by omega
theorem Sd19_19_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_19_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_19_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_19_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_19_Z 3) 1 0 = true)
theorem Sd19_19_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_19_NN s, Sd19_19_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_19_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_19_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_19_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_19_z3 i (Nat.zero_le i) hi
def Sd19_19_RootG (s : Nat) : Bool :=
  scr dom_d19_19 Sd19_19_goalM s Sd19_19_pool6G Sd19_19_xsM || Sd19_19_cutHit s (Sd19_19_ori Sd19_19_xsM) || found Sd19_19_SS Sd19_19_NN Sd19_19_idx s (Sd19_19_ori Sd19_19_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_19_rootChecked : span Sd19_19_RootG 1 3 = true := by decide +kernel
theorem Sd19_19_proper_failG : ∀ zs ∈ Sd19_19_xsM.sublists, zs ≠ Sd19_19_xsM → unorientedCov Sd19_19_pairsG zs = false := by decide +kernel
theorem Sd19_19_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_19 Sd19_19_goalM s Sd19_19_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_19_rootChecked s hmin (by omega)
  unfold Sd19_19_RootG at hr
  rw [scr_no Sd19_19_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_19_cutHit_sound hcut (Sd19_19_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_19_SD_eq (by decide +kernel) Sd19_19_ori_ok Sd19_19_cutHitH_sound Sd19_19_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_19_ori_ok h))
theorem Sd19_19_noCircuit : Lower dom_d19_19 roots_d19_19 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d19_19 goalT := by
    have h0 : isConstB dom_d19_19 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd19_19_xsM ∧ ws.Perm zs := by
    refine ⟨Sd19_19_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd19_19_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd19_19_xsM
  · subst heq; exact Sd19_19_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd19_19_pairsG (by decide +kernel) hrun'
    have hbad := Sd19_19_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d19_19 : Lower dom_d19_19 roots_d19_19 goalT 4 := Sd19_19_noCircuit

def dom_d18_18 : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
set_option maxRecDepth 100000 in
def roots_d18_18 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d18_18 : Lower dom_d18_18 roots_d18_18 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 114, 115)] (by decide +kernel) (by decide +kernel) low_d19_19

def dom_d35_34 : Nat := (4919131751843889152 * 18446744073709551616 + 4919131751843889152)
set_option maxRecDepth 100000 in
def roots_d35_34 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd35_34_pairsG : List (Nat × Nat) := [(38, 54), (38, 102), (42, 106), (46, 62), (46, 110), (50, 54), (58, 62), (58, 122), (98, 102), (98, 106), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd35_34_r1sG : List Nat := [38, 38, 42, 46, 46, 50, 58, 58, 98, 98, 114, 114]
set_option maxRecDepth 100000 in
def Sd35_34_r2sG : List Nat := [54, 102, 106, 62, 110, 54, 62, 122, 102, 106, 118, 122]
def Sd35_34_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd35_34_pool6G : List Nat := []
def Sd35_34_xsM : List Nat := roots_d35_34.map (· &&& dom_d35_34)
def Sd35_34_goalM : Nat := goalT &&& dom_d35_34
def Sd35_34_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd35_34_dictT : Nat → List Nat
  | 0 => [(4629771060558954496 * 18446744073709551616 + 4629771060558954496), (4899991161369788416 * 18446744073709551616 + 4899991161369788416), (4919056692995424256 * 18446744073709551616 + 4919056692995424256), (4919131751843889152 * 18446744073709551616 + 0)]
  | _ => []
def Sd35_34_wireAt (i : Nat) : Nat := (Sd35_34_dictT (i / 64)).getD (i % 64) 0
def Sd35_34_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd35_34_stT : Nat → Nat → List (List Nat)
  | 3 => Sd35_34_stT_L3
  | _ => fun _ => []
def Sd35_34_SS (s j : Nat) : List Nat := ((Sd35_34_stT s (j / 64)).getD (j % 64) []).map Sd35_34_wireAt
def Sd35_34_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd35_34_SS s j).map (fun w => (w, projBit Sd35_34_r1sG w, projBit Sd35_34_r2sG w))
theorem Sd35_34_SD_eq (s j : Nat) :
    Sd35_34_SD s j = (Sd35_34_SS s j).map (fun w => (w, projBit Sd35_34_r1sG w, projBit Sd35_34_r2sG w)) := rfl
def Sd35_34_htAt (s i : Nat) : Nat := hk 0 (Sd35_34_SS s i)
def Sd35_34_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd35_34_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd35_34_btT : Nat → Nat → List Nat
  | 3 => Sd35_34_btT_L3
  | _ => fun _ => []
def Sd35_34_btAt (s b : Nat) : Nat := (Sd35_34_btT s (b / 64)).getD (b % 64) 0
def Sd35_34_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd35_34_htAt s) (Sd35_34_NN s) h1 4 (Sd35_34_btAt s (h1 % Sd35_34_BM s))
def Sd35_34_idx (s : Nat) (zs : List Nat) : Nat := Sd35_34_idxH s (hk 0 zs)
def Sd35_34_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd35_34_CM : Nat → Nat
  | _ => 1
def Sd35_34_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_34_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd35_34_cbAt (s b : Nat) : Nat := (Sd35_34_cbT s (b / 64)).getD (b % 64) 0
def Sd35_34_cpAt (s i : Nat) : Nat := (Sd35_34_cpT s (i / 64)).getD (i % 64) 0
def Sd35_34_cvAt (k : Nat) : Nat :=
  let e := (Sd35_34_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd35_34_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd35_34_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd35_34_cpAt s) (fun k => Sd35_34_checkCutByIdx s ws (Sd35_34_cvAt k)) (h1 / Sd35_34_CM s) 12
    (Sd35_34_cbAt s (h1 % Sd35_34_CM s)) (Sd35_34_cbAt s (h1 % Sd35_34_CM s + 1))
def Sd35_34_cutHit (s : Nat) (ws : List Nat) : Bool := Sd35_34_cutHitH s (hk 0 ws) ws
theorem Sd35_34_cutHitH_sound {u ys} (h : Sd35_34_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d35_34 Sd35_34_goalM u ys := by
  unfold Sd35_34_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd35_34_checkCutByIdx u ys (Sd35_34_cvAt k) = true := hk1
  unfold Sd35_34_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd35_34_cutHit_sound {u ys} (h : Sd35_34_cutHit u ys = true) : ¬ RunD dom_d35_34 Sd35_34_goalM u ys := Sd35_34_cutHitH_sound h
def Sd35_34_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]]
theorem Sd35_34_symsG_ok : Sd35_34_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d35_34 == dom_d35_34) && (applyMoves ms Sd35_34_goalM == Sd35_34_goalM)) = true := by decide +kernel
def Sd35_34_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd35_34_xsG : List Nat := []
def Sd35_34_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd35_34_symsG cz (hk 0 cz)
def Sd35_34_oriC (zs : List Nat) : List Nat := capply dom_d35_34 Sd35_34_goalM (csel (ckeys Sd35_34_xsG Sd35_34_goalM zs) Sd35_34_netG) zs
def Sd35_34_ori (zs : List Nat) : List Nat := Sd35_34_oriP (Sd35_34_oriC zs)
theorem Sd35_34_ori_ok {u ys} (h : RunD dom_d35_34 Sd35_34_goalM u ys) : RunD dom_d35_34 Sd35_34_goalM u (Sd35_34_ori ys) :=
  pickMin_runD 0 (Sd35_34_oriC ys) (capply_runD (csel (ckeys Sd35_34_xsG Sd35_34_goalM ys) Sd35_34_netG) ys h) Sd35_34_symsG (Sd35_34_oriC ys) (hk 0 (Sd35_34_oriC ys)) Sd35_34_symsG_ok (capply_runD (csel (ckeys Sd35_34_xsG Sd35_34_goalM ys) Sd35_34_netG) ys h)
def Sd35_34_Z (s : Nat) := bar dom_d35_34 Sd35_34_goalM Sd35_34_pairsG Sd35_34_r1sG Sd35_34_r2sG Sd35_34_mpG Sd35_34_SD Sd35_34_SS Sd35_34_NN Sd35_34_htAt Sd35_34_idxH Sd35_34_ori 0 Sd35_34_pool6G Sd35_34_cutHitH s
theorem Sd35_34_z0 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 0 i = true := by omega
theorem Sd35_34_z1 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 1 i = true := by omega
theorem Sd35_34_z2 : ∀ i, 0 ≤ i → i < 0 → Sd35_34_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_z3 : ∀ i, 0 ≤ i → i < 1 → Sd35_34_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd35_34_Z 3) 1 0 = true)
theorem Sd35_34_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd35_34_NN s, Sd35_34_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd35_34_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd35_34_z3 i (Nat.zero_le i) hi
def Sd35_34_RootG (s : Nat) : Bool :=
  scr dom_d35_34 Sd35_34_goalM s Sd35_34_pool6G Sd35_34_xsM || Sd35_34_cutHit s (Sd35_34_ori Sd35_34_xsM) || found Sd35_34_SS Sd35_34_NN Sd35_34_idx s (Sd35_34_ori Sd35_34_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd35_34_rootChecked : span Sd35_34_RootG 1 3 = true := by decide +kernel
theorem Sd35_34_proper_failG : ∀ zs ∈ Sd35_34_xsM.sublists, zs ≠ Sd35_34_xsM → unorientedCov Sd35_34_pairsG zs = false := by decide +kernel
theorem Sd35_34_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d35_34 Sd35_34_goalM s Sd35_34_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd35_34_rootChecked s hmin (by omega)
  unfold Sd35_34_RootG at hr
  rw [scr_no Sd35_34_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd35_34_cutHit_sound hcut (Sd35_34_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd35_34_SD_eq (by decide +kernel) Sd35_34_ori_ok Sd35_34_cutHitH_sound Sd35_34_checked s hs _ hf.1 (Run.perm hf.2 (Sd35_34_ori_ok h))
theorem Sd35_34_noCircuit : Lower dom_d35_34 roots_d35_34 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d35_34 goalT := by
    have h0 : isConstB dom_d35_34 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd35_34_xsM ∧ ws.Perm zs := by
    refine ⟨Sd35_34_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd35_34_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd35_34_xsM
  · subst heq; exact Sd35_34_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd35_34_pairsG (by decide +kernel) hrun'
    have hbad := Sd35_34_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d35_34 : Lower dom_d35_34 roots_d35_34 goalT 4 := Sd35_34_noCircuit

def dom_d34_34 : Nat := (14757395255531667456 * 18446744073709551616 + 14757395255531667456)
set_option maxRecDepth 100000 in
def roots_d34_34 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d34_34 : Lower dom_d34_34 roots_d34_34 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263503687778304 * 18446744073709551616 + 9838263503687778304), 98, 99)] (by decide +kernel) (by decide +kernel) low_d35_34

def dom_d70_66 : Nat := (868082074056920076 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_66 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd70_66_pairsG : List (Nat × Nat) := [(67, 99), (74, 90), (74, 106), (75, 91), (75, 107), (82, 90), (83, 91), (83, 115), (98, 99), (98, 106), (114, 115), (114, 122)]
set_option maxRecDepth 100000 in
def Sd70_66_r1sG : List Nat := [67, 74, 74, 75, 75, 82, 83, 83, 98, 98, 114, 114]
set_option maxRecDepth 100000 in
def Sd70_66_r2sG : List Nat := [99, 90, 106, 91, 107, 90, 91, 115, 99, 106, 115, 122]
def Sd70_66_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd70_66_pool6G : List Nat := []
def Sd70_66_xsM : List Nat := roots_d70_66.map (· &&& dom_d70_66)
def Sd70_66_goalM : Nat := goalT &&& dom_d70_66
def Sd70_66_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd70_66_dictT : Nat → List Nat
  | 0 => [(578721382704613384 * 18446744073709551616 + 0), (864704322795998208 * 18446744073709551616 + 0), (868068828377776128 * 18446744073709551616 + 0), (868082073854803968 * 18446744073709551616 + 0)]
  | _ => []
def Sd70_66_wireAt (i : Nat) : Nat := (Sd70_66_dictT (i / 64)).getD (i % 64) 0
def Sd70_66_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd70_66_stT : Nat → Nat → List (List Nat)
  | 3 => Sd70_66_stT_L3
  | _ => fun _ => []
def Sd70_66_SS (s j : Nat) : List Nat := ((Sd70_66_stT s (j / 64)).getD (j % 64) []).map Sd70_66_wireAt
def Sd70_66_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd70_66_SS s j).map (fun w => (w, projBit Sd70_66_r1sG w, projBit Sd70_66_r2sG w))
theorem Sd70_66_SD_eq (s j : Nat) :
    Sd70_66_SD s j = (Sd70_66_SS s j).map (fun w => (w, projBit Sd70_66_r1sG w, projBit Sd70_66_r2sG w)) := rfl
def Sd70_66_htAt (s i : Nat) : Nat := hk 0 (Sd70_66_SS s i)
def Sd70_66_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd70_66_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd70_66_btT : Nat → Nat → List Nat
  | 3 => Sd70_66_btT_L3
  | _ => fun _ => []
def Sd70_66_btAt (s b : Nat) : Nat := (Sd70_66_btT s (b / 64)).getD (b % 64) 0
def Sd70_66_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd70_66_htAt s) (Sd70_66_NN s) h1 4 (Sd70_66_btAt s (h1 % Sd70_66_BM s))
def Sd70_66_idx (s : Nat) (zs : List Nat) : Nat := Sd70_66_idxH s (hk 0 zs)
def Sd70_66_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd70_66_CM : Nat → Nat
  | _ => 1
def Sd70_66_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd70_66_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd70_66_cbAt (s b : Nat) : Nat := (Sd70_66_cbT s (b / 64)).getD (b % 64) 0
def Sd70_66_cpAt (s i : Nat) : Nat := (Sd70_66_cpT s (i / 64)).getD (i % 64) 0
def Sd70_66_cvAt (k : Nat) : Nat :=
  let e := (Sd70_66_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd70_66_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd70_66_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd70_66_cpAt s) (fun k => Sd70_66_checkCutByIdx s ws (Sd70_66_cvAt k)) (h1 / Sd70_66_CM s) 12
    (Sd70_66_cbAt s (h1 % Sd70_66_CM s)) (Sd70_66_cbAt s (h1 % Sd70_66_CM s + 1))
def Sd70_66_cutHit (s : Nat) (ws : List Nat) : Bool := Sd70_66_cutHitH s (hk 0 ws) ws
theorem Sd70_66_cutHitH_sound {u ys} (h : Sd70_66_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d70_66 Sd70_66_goalM u ys := by
  unfold Sd70_66_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd70_66_checkCutByIdx u ys (Sd70_66_cvAt k) = true := hk1
  unfold Sd70_66_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd70_66_cutHit_sound {u ys} (h : Sd70_66_cutHit u ys = true) : ¬ RunD dom_d70_66 Sd70_66_goalM u ys := Sd70_66_cutHitH_sound h
def Sd70_66_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd70_66_symsG_ok : Sd70_66_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d70_66 == dom_d70_66) && (applyMoves ms Sd70_66_goalM == Sd70_66_goalM)) = true := by decide +kernel
def Sd70_66_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd70_66_xsG : List Nat := []
def Sd70_66_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd70_66_symsG cz (hk 0 cz)
def Sd70_66_oriC (zs : List Nat) : List Nat := capply dom_d70_66 Sd70_66_goalM (csel (ckeys Sd70_66_xsG Sd70_66_goalM zs) Sd70_66_netG) zs
def Sd70_66_ori (zs : List Nat) : List Nat := Sd70_66_oriP (Sd70_66_oriC zs)
theorem Sd70_66_ori_ok {u ys} (h : RunD dom_d70_66 Sd70_66_goalM u ys) : RunD dom_d70_66 Sd70_66_goalM u (Sd70_66_ori ys) :=
  pickMin_runD 0 (Sd70_66_oriC ys) (capply_runD (csel (ckeys Sd70_66_xsG Sd70_66_goalM ys) Sd70_66_netG) ys h) Sd70_66_symsG (Sd70_66_oriC ys) (hk 0 (Sd70_66_oriC ys)) Sd70_66_symsG_ok (capply_runD (csel (ckeys Sd70_66_xsG Sd70_66_goalM ys) Sd70_66_netG) ys h)
def Sd70_66_Z (s : Nat) := bar dom_d70_66 Sd70_66_goalM Sd70_66_pairsG Sd70_66_r1sG Sd70_66_r2sG Sd70_66_mpG Sd70_66_SD Sd70_66_SS Sd70_66_NN Sd70_66_htAt Sd70_66_idxH Sd70_66_ori 0 Sd70_66_pool6G Sd70_66_cutHitH s
theorem Sd70_66_z0 : ∀ i, 0 ≤ i → i < 0 → Sd70_66_Z 0 i = true := by omega
theorem Sd70_66_z1 : ∀ i, 0 ≤ i → i < 0 → Sd70_66_Z 1 i = true := by omega
theorem Sd70_66_z2 : ∀ i, 0 ≤ i → i < 0 → Sd70_66_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd70_66_z3 : ∀ i, 0 ≤ i → i < 1 → Sd70_66_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd70_66_Z 3) 1 0 = true)
theorem Sd70_66_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd70_66_NN s, Sd70_66_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd70_66_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_66_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_66_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_66_z3 i (Nat.zero_le i) hi
def Sd70_66_RootG (s : Nat) : Bool :=
  scr dom_d70_66 Sd70_66_goalM s Sd70_66_pool6G Sd70_66_xsM || Sd70_66_cutHit s (Sd70_66_ori Sd70_66_xsM) || found Sd70_66_SS Sd70_66_NN Sd70_66_idx s (Sd70_66_ori Sd70_66_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd70_66_rootChecked : span Sd70_66_RootG 1 3 = true := by decide +kernel
theorem Sd70_66_proper_failG : ∀ zs ∈ Sd70_66_xsM.sublists, zs ≠ Sd70_66_xsM → unorientedCov Sd70_66_pairsG zs = false := by decide +kernel
theorem Sd70_66_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d70_66 Sd70_66_goalM s Sd70_66_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd70_66_rootChecked s hmin (by omega)
  unfold Sd70_66_RootG at hr
  rw [scr_no Sd70_66_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd70_66_cutHit_sound hcut (Sd70_66_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd70_66_SD_eq (by decide +kernel) Sd70_66_ori_ok Sd70_66_cutHitH_sound Sd70_66_checked s hs _ hf.1 (Run.perm hf.2 (Sd70_66_ori_ok h))
theorem Sd70_66_noCircuit : Lower dom_d70_66 roots_d70_66 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d70_66 goalT := by
    have h0 : isConstB dom_d70_66 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd70_66_xsM ∧ ws.Perm zs := by
    refine ⟨Sd70_66_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd70_66_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd70_66_xsM
  · subst heq; exact Sd70_66_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd70_66_pairsG (by decide +kernel) hrun'
    have hbad := Sd70_66_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d70_66 : Lower dom_d70_66 roots_d70_66 goalT 4 := Sd70_66_noCircuit

def dom_d2_2 : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
set_option maxRecDepth 100000 in
def roots_d2_2 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd2_2_pairsG : List (Nat × Nat) := [(22, 54), (23, 55), (26, 90), (27, 91), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (38, 54), (38, 102), (39, 55), (39, 103), (42, 106), (43, 107), (46, 62), (46, 110), (47, 63), (47, 111), (50, 54), (51, 55), (51, 115), (58, 62), (58, 122), (59, 63), (59, 123), (67, 99), (70, 102), (71, 103), (74, 90), (74, 106), (75, 91), (75, 107), (78, 94), (78, 110), (79, 95), (79, 111), (82, 90), (83, 91), (83, 115), (86, 94), (86, 118), (87, 95), (87, 119), (98, 99), (98, 102), (98, 106), (114, 115), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd2_2_r1sG : List Nat := [22, 23, 26, 27, 30, 30, 31, 31, 35, 38, 38, 39, 39, 42, 43, 46, 46, 47, 47, 50, 51, 51, 58, 58, 59, 59, 67, 70, 71, 74, 74, 75, 75, 78, 78, 79, 79, 82, 83, 83, 86, 86, 87, 87, 98, 98, 98, 114, 114, 114]
set_option maxRecDepth 100000 in
def Sd2_2_r2sG : List Nat := [54, 55, 90, 91, 62, 94, 63, 95, 99, 54, 102, 55, 103, 106, 107, 62, 110, 63, 111, 54, 55, 115, 62, 122, 63, 123, 99, 102, 103, 90, 106, 91, 107, 94, 110, 95, 111, 90, 91, 115, 94, 118, 95, 119, 99, 102, 106, 115, 118, 122]
def Sd2_2_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd2_2_pool6G : List Nat := []
def Sd2_2_xsM : List Nat := roots_d2_2.map (· &&& dom_d2_2)
def Sd2_2_goalM : Nat := goalT &&& dom_d2_2
def Sd2_2_NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def Sd2_2_dictT : Nat → List Nat
  | 0 => [14757395258967641292, (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (14699973487531969536 * 18446744073709551616 + 14699973487531969536), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (14757395255531667456 * 18446744073709551616 + 14757395255531667456), (225176545447116 * 18446744073709551616 + 225176545447116), (14757395258967641292 * 18446744073709551616 + 0), (13889313181676863488 * 18446744073709551616 + 13889313181676863488), (14757170082422194176 * 18446744073709551616 + 0), (14757395255531667456 * 18446744073709551616 + 0)]
  | _ => []
def Sd2_2_wireAt (i : Nat) : Nat := (Sd2_2_dictT (i / 64)).getD (i % 64) 0
def Sd2_2_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 1, 2, 3, 5, 7], [1, 8, 3, 4, 5, 7], [1, 2, 3, 9, 4, 5, 7], [1, 2, 3, 4, 10, 5, 7]]
  | _ => []
def Sd2_2_stT_L7 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5, 7]]
  | _ => []
def Sd2_2_stT : Nat → Nat → List (List Nat)
  | 6 => Sd2_2_stT_L6
  | 7 => Sd2_2_stT_L7
  | _ => fun _ => []
def Sd2_2_SS (s j : Nat) : List Nat := ((Sd2_2_stT s (j / 64)).getD (j % 64) []).map Sd2_2_wireAt
def Sd2_2_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd2_2_SS s j).map (fun w => (w, projBit Sd2_2_r1sG w, projBit Sd2_2_r2sG w))
theorem Sd2_2_SD_eq (s j : Nat) :
    Sd2_2_SD s j = (Sd2_2_SS s j).map (fun w => (w, projBit Sd2_2_r1sG w, projBit Sd2_2_r2sG w)) := rfl
def Sd2_2_htAt (s i : Nat) : Nat := hk 0 (Sd2_2_SS s i)
def Sd2_2_BM : Nat → Nat
  | 6 => 8
  | 7 => 2
  | _ => 1
def Sd2_2_btT_L6 : Nat → List Nat
  | 0 => [0, 2, 3, 3, 3, 3, 3, 3]
  | _ => []
def Sd2_2_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd2_2_btT : Nat → Nat → List Nat
  | 6 => Sd2_2_btT_L6
  | 7 => Sd2_2_btT_L7
  | _ => fun _ => []
def Sd2_2_btAt (s b : Nat) : Nat := (Sd2_2_btT s (b / 64)).getD (b % 64) 0
def Sd2_2_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd2_2_htAt s) (Sd2_2_NN s) h1 4 (Sd2_2_btAt s (h1 % Sd2_2_BM s))
def Sd2_2_idx (s : Nat) (zs : List Nat) : Nat := Sd2_2_idxH s (hk 0 zs)
def Sd2_2_hdT : Nat → List (Nat × Nat)
  | 0 => [(786688, 0), (524548, 0), (7, 0), (1065217, 0), (0, 0), (5, 0), (6, 0), (786689, 0), (1, 0), (4, 0), (2, 0), (3, 0)]
  | _ => []
def Sd2_2_CM : Nat → Nat
  | 5 => 7
  | 6 => 13
  | _ => 1
def Sd2_2_cpT_L5 : Nat → List Nat
  | 0 => [34352701308934, 14593719402501, 22632182644736, 35224421531655, 3785957441537, 10302910824451, 15486746361861, 30242654322690, 3923399737346, 17334529687556, 3779999367168, 11738925301764]
  | _ => []
def Sd2_2_cpT_L6 : Nat → List Nat
  | 0 => [424913207305, 6869502197764, 1465449971722, 18137927778308, 6068967702533, 12350738857995, 1610872848390, 1905777573897, 17089457029131, 10694126141444, 17776518889478, 14591526240260, 156609544200, 450748284932, 2056430092292, 9333977513988, 18715290828805, 21279199854596, 16520630435850, 1296539320330, 6730470588420, 2341303222283, 5585270603787, 6039382261770, 13311902482436]
  | _ => []
def Sd2_2_cpT : Nat → Nat → List Nat
  | 5 => Sd2_2_cpT_L5
  | 6 => Sd2_2_cpT_L6
  | _ => fun _ => []
def Sd2_2_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 4, 5, 8, 10, 12]
  | _ => []
def Sd2_2_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 6, 6, 9, 11, 12, 17, 18, 19, 21, 23, 25]
  | _ => []
def Sd2_2_cbT : Nat → Nat → List Nat
  | 5 => Sd2_2_cbT_L5
  | 6 => Sd2_2_cbT_L6
  | _ => fun _ => []
def Sd2_2_cbAt (s b : Nat) : Nat := (Sd2_2_cbT s (b / 64)).getD (b % 64) 0
def Sd2_2_cpAt (s i : Nat) : Nat := (Sd2_2_cpT s (i / 64)).getD (i % 64) 0
def Sd2_2_cvAt (k : Nat) : Nat :=
  let e := (Sd2_2_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd2_2_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d3_2 roots_d3_2 6 s ws hint
  | 1 => checkCutEntry dom_d3_3 roots_d3_3 6 s ws hint
  | 2 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 3 => checkCutEntry dom_d10_2 roots_d10_2 5 s ws hint
  | 4 => checkCutEntry dom_d11_10 roots_d11_10 5 s ws hint
  | 5 => checkCutEntry dom_d18_18 roots_d18_18 5 s ws hint
  | 6 => checkCutEntry dom_d34_34 roots_d34_34 5 s ws hint
  | 7 => checkCutEntry dom_d70_66 roots_d70_66 4 s ws hint
  | _ => false
def Sd2_2_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd2_2_cpAt s) (fun k => Sd2_2_checkCutByIdx s ws (Sd2_2_cvAt k)) (h1 / Sd2_2_CM s) 12
    (Sd2_2_cbAt s (h1 % Sd2_2_CM s)) (Sd2_2_cbAt s (h1 % Sd2_2_CM s + 1))
def Sd2_2_cutHit (s : Nat) (ws : List Nat) : Bool := Sd2_2_cutHitH s (hk 0 ws) ws
theorem Sd2_2_cutHitH_sound {u ys} (h : Sd2_2_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d2_2 Sd2_2_goalM u ys := by
  unfold Sd2_2_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd2_2_checkCutByIdx u ys (Sd2_2_cvAt k) = true := hk1
  unfold Sd2_2_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d10_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_10 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d34_34 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_66 _ hc
  · contradiction
theorem Sd2_2_cutHit_sound {u ys} (h : Sd2_2_cutHit u ys = true) : ¬ RunD dom_d2_2 Sd2_2_goalM u ys := Sd2_2_cutHitH_sound h
def Sd2_2_symsG : List (List (Nat × Nat)) := [[((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (18446744069414584320, 32)]]
theorem Sd2_2_symsG_ok : Sd2_2_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d2_2 == dom_d2_2) && (applyMoves ms Sd2_2_goalM == Sd2_2_goalM)) = true := by decide +kernel
def Sd2_2_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd2_2_xsG : List Nat := []
def Sd2_2_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd2_2_symsG cz (hk 0 cz)
def Sd2_2_oriC (zs : List Nat) : List Nat := capply dom_d2_2 Sd2_2_goalM (csel (ckeys Sd2_2_xsG Sd2_2_goalM zs) Sd2_2_netG) zs
def Sd2_2_ori (zs : List Nat) : List Nat := Sd2_2_oriP (Sd2_2_oriC zs)
theorem Sd2_2_ori_ok {u ys} (h : RunD dom_d2_2 Sd2_2_goalM u ys) : RunD dom_d2_2 Sd2_2_goalM u (Sd2_2_ori ys) :=
  pickMin_runD 0 (Sd2_2_oriC ys) (capply_runD (csel (ckeys Sd2_2_xsG Sd2_2_goalM ys) Sd2_2_netG) ys h) Sd2_2_symsG (Sd2_2_oriC ys) (hk 0 (Sd2_2_oriC ys)) Sd2_2_symsG_ok (capply_runD (csel (ckeys Sd2_2_xsG Sd2_2_goalM ys) Sd2_2_netG) ys h)
def Sd2_2_Z (s : Nat) := bar dom_d2_2 Sd2_2_goalM Sd2_2_pairsG Sd2_2_r1sG Sd2_2_r2sG Sd2_2_mpG Sd2_2_SD Sd2_2_SS Sd2_2_NN Sd2_2_htAt Sd2_2_idxH Sd2_2_ori 0 Sd2_2_pool6G Sd2_2_cutHitH s
theorem Sd2_2_z0 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 0 i = true := by omega
theorem Sd2_2_z1 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 1 i = true := by omega
theorem Sd2_2_z2 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 2 i = true := by omega
theorem Sd2_2_z3 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 3 i = true := by omega
theorem Sd2_2_z4 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 4 i = true := by omega
theorem Sd2_2_z5 : ∀ i, 0 ≤ i → i < 0 → Sd2_2_Z 5 i = true := by omega
theorem Sd2_2_z6_0 : span (Sd2_2_Z 6) 4 0 = true := by decide +kernel
theorem Sd2_2_z6_1 : span (Sd2_2_Z 6) 1 4 = true := by decide +kernel
theorem Sd2_2_z6 : ∀ i, 0 ≤ i → i < 5 → Sd2_2_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd2_2_z6_0 i (by omega) (by omega) else span_ok Sd2_2_z6_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_z7 : ∀ i, 0 ≤ i → i < 1 → Sd2_2_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd2_2_Z 7) 1 0 = true)
theorem Sd2_2_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd2_2_NN s, Sd2_2_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd2_2_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd2_2_z7 i (Nat.zero_le i) hi
def Sd2_2_RootG (s : Nat) : Bool :=
  scr dom_d2_2 Sd2_2_goalM s Sd2_2_pool6G Sd2_2_xsM || Sd2_2_cutHit s (Sd2_2_ori Sd2_2_xsM) || found Sd2_2_SS Sd2_2_NN Sd2_2_idx s (Sd2_2_ori Sd2_2_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd2_2_rootChecked : span Sd2_2_RootG 3 5 = true := by decide +kernel
theorem Sd2_2_proper_failG : ∀ zs ∈ Sd2_2_xsM.sublists, zs ≠ Sd2_2_xsM → unorientedCov Sd2_2_pairsG zs = false := by decide +kernel
theorem Sd2_2_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d2_2 Sd2_2_goalM s Sd2_2_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd2_2_rootChecked s hmin (by omega)
  unfold Sd2_2_RootG at hr
  rw [scr_no Sd2_2_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd2_2_cutHit_sound hcut (Sd2_2_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd2_2_SD_eq (by decide +kernel) Sd2_2_ori_ok Sd2_2_cutHitH_sound Sd2_2_checked s hs _ hf.1 (Run.perm hf.2 (Sd2_2_ori_ok h))
theorem Sd2_2_noCircuit : Lower dom_d2_2 roots_d2_2 goalT 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d2_2 goalT := by
    have h0 : isConstB dom_d2_2 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd2_2_xsM ∧ ws.Perm zs := by
    refine ⟨Sd2_2_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd2_2_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd2_2_xsM
  · subst heq; exact Sd2_2_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd2_2_pairsG (by decide +kernel) hrun'
    have hbad := Sd2_2_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d2_2 : Lower dom_d2_2 roots_d2_2 goalT 8 := Sd2_2_noCircuit

def dom_d13_12 : Nat := (5764695485306654720 * 18446744073709551616 + 5764695485306654720)
set_option maxRecDepth 100000 in
def roots_d13_12 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_12 : Lower dom_d13_12 roots_d13_12 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4611756388245323776 * 18446744073709551616 + 4611756388245323776), 60, 62)] (by decide +kernel) (by decide +kernel) low_d15_14

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838113388281462784 * 18446744073709551616 + 9838113388281462784), 53, 55)] (by decide +kernel) (by decide +kernel) low_d19_19

def dom_d48_48 : Nat := (18446462598732840960 * 18446744073709551616 + 18446462598732840960)
set_option maxRecDepth 100000 in
def roots_d48_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d48_48 : Lower dom_d48_48 roots_d48_48 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297641732488560640 * 18446744073709551616 + 12297641732488560640), 112, 113)] (by decide +kernel) (by decide +kernel) low_d49_48

def dom_d56_48 : Nat := (71776119061217280 * 18446744073709551616 + 71776119061217280)
set_option maxRecDepth 100000 in
def roots_d56_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def Sd56_48_pairsG : List (Nat × Nat) := [(49, 113), (50, 54), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (112, 113), (112, 116), (114, 115), (114, 118)]
set_option maxRecDepth 100000 in
def Sd56_48_r1sG : List Nat := [49, 50, 51, 51, 52, 52, 53, 53, 112, 112, 114, 114]
set_option maxRecDepth 100000 in
def Sd56_48_r2sG : List Nat := [113, 54, 55, 115, 54, 116, 55, 117, 113, 116, 115, 118]
def Sd56_48_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd56_48_pool6G : List Nat := []
def Sd56_48_xsM : List Nat := roots_d56_48.map (· &&& dom_d56_48)
def Sd56_48_goalM : Nat := goalT &&& dom_d56_48
def Sd56_48_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd56_48_dictT : Nat → List Nat
  | 0 => [(47850746040811520 * 18446744073709551616 + 47850746040811520), (57420895248973824 * 18446744073709551616 + 57420895248973824), (67553994410557440 * 18446744073709551616 + 67553994410557440), (71776119061217280 * 18446744073709551616 + 0)]
  | _ => []
def Sd56_48_wireAt (i : Nat) : Nat := (Sd56_48_dictT (i / 64)).getD (i % 64) 0
def Sd56_48_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd56_48_stT : Nat → Nat → List (List Nat)
  | 3 => Sd56_48_stT_L3
  | _ => fun _ => []
def Sd56_48_SS (s j : Nat) : List Nat := ((Sd56_48_stT s (j / 64)).getD (j % 64) []).map Sd56_48_wireAt
def Sd56_48_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd56_48_SS s j).map (fun w => (w, projBit Sd56_48_r1sG w, projBit Sd56_48_r2sG w))
theorem Sd56_48_SD_eq (s j : Nat) :
    Sd56_48_SD s j = (Sd56_48_SS s j).map (fun w => (w, projBit Sd56_48_r1sG w, projBit Sd56_48_r2sG w)) := rfl
def Sd56_48_htAt (s i : Nat) : Nat := hk 0 (Sd56_48_SS s i)
def Sd56_48_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd56_48_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd56_48_btT : Nat → Nat → List Nat
  | 3 => Sd56_48_btT_L3
  | _ => fun _ => []
def Sd56_48_btAt (s b : Nat) : Nat := (Sd56_48_btT s (b / 64)).getD (b % 64) 0
def Sd56_48_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd56_48_htAt s) (Sd56_48_NN s) h1 4 (Sd56_48_btAt s (h1 % Sd56_48_BM s))
def Sd56_48_idx (s : Nat) (zs : List Nat) : Nat := Sd56_48_idxH s (hk 0 zs)
def Sd56_48_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd56_48_CM : Nat → Nat
  | _ => 1
def Sd56_48_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd56_48_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd56_48_cbAt (s b : Nat) : Nat := (Sd56_48_cbT s (b / 64)).getD (b % 64) 0
def Sd56_48_cpAt (s i : Nat) : Nat := (Sd56_48_cpT s (i / 64)).getD (i % 64) 0
def Sd56_48_cvAt (k : Nat) : Nat :=
  let e := (Sd56_48_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd56_48_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd56_48_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd56_48_cpAt s) (fun k => Sd56_48_checkCutByIdx s ws (Sd56_48_cvAt k)) (h1 / Sd56_48_CM s) 12
    (Sd56_48_cbAt s (h1 % Sd56_48_CM s)) (Sd56_48_cbAt s (h1 % Sd56_48_CM s + 1))
def Sd56_48_cutHit (s : Nat) (ws : List Nat) : Bool := Sd56_48_cutHitH s (hk 0 ws) ws
theorem Sd56_48_cutHitH_sound {u ys} (h : Sd56_48_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d56_48 Sd56_48_goalM u ys := by
  unfold Sd56_48_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd56_48_checkCutByIdx u ys (Sd56_48_cvAt k) = true := hk1
  unfold Sd56_48_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd56_48_cutHit_sound {u ys} (h : Sd56_48_cutHit u ys = true) : ¬ RunD dom_d56_48 Sd56_48_goalM u ys := Sd56_48_cutHitH_sound h
def Sd56_48_symsG : List (List (Nat × Nat)) := [[((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (17361641481138401520, 60)]]
theorem Sd56_48_symsG_ok : Sd56_48_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d56_48 == dom_d56_48) && (applyMoves ms Sd56_48_goalM == Sd56_48_goalM)) = true := by decide +kernel
def Sd56_48_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd56_48_xsG : List Nat := []
def Sd56_48_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd56_48_symsG cz (hk 0 cz)
def Sd56_48_oriC (zs : List Nat) : List Nat := capply dom_d56_48 Sd56_48_goalM (csel (ckeys Sd56_48_xsG Sd56_48_goalM zs) Sd56_48_netG) zs
def Sd56_48_ori (zs : List Nat) : List Nat := Sd56_48_oriP (Sd56_48_oriC zs)
theorem Sd56_48_ori_ok {u ys} (h : RunD dom_d56_48 Sd56_48_goalM u ys) : RunD dom_d56_48 Sd56_48_goalM u (Sd56_48_ori ys) :=
  pickMin_runD 0 (Sd56_48_oriC ys) (capply_runD (csel (ckeys Sd56_48_xsG Sd56_48_goalM ys) Sd56_48_netG) ys h) Sd56_48_symsG (Sd56_48_oriC ys) (hk 0 (Sd56_48_oriC ys)) Sd56_48_symsG_ok (capply_runD (csel (ckeys Sd56_48_xsG Sd56_48_goalM ys) Sd56_48_netG) ys h)
def Sd56_48_Z (s : Nat) := bar dom_d56_48 Sd56_48_goalM Sd56_48_pairsG Sd56_48_r1sG Sd56_48_r2sG Sd56_48_mpG Sd56_48_SD Sd56_48_SS Sd56_48_NN Sd56_48_htAt Sd56_48_idxH Sd56_48_ori 0 Sd56_48_pool6G Sd56_48_cutHitH s
theorem Sd56_48_z0 : ∀ i, 0 ≤ i → i < 0 → Sd56_48_Z 0 i = true := by omega
theorem Sd56_48_z1 : ∀ i, 0 ≤ i → i < 0 → Sd56_48_Z 1 i = true := by omega
theorem Sd56_48_z2 : ∀ i, 0 ≤ i → i < 0 → Sd56_48_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_48_z3 : ∀ i, 0 ≤ i → i < 1 → Sd56_48_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd56_48_Z 3) 1 0 = true)
theorem Sd56_48_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd56_48_NN s, Sd56_48_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd56_48_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_48_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_48_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd56_48_z3 i (Nat.zero_le i) hi
def Sd56_48_RootG (s : Nat) : Bool :=
  scr dom_d56_48 Sd56_48_goalM s Sd56_48_pool6G Sd56_48_xsM || Sd56_48_cutHit s (Sd56_48_ori Sd56_48_xsM) || found Sd56_48_SS Sd56_48_NN Sd56_48_idx s (Sd56_48_ori Sd56_48_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd56_48_rootChecked : span Sd56_48_RootG 1 3 = true := by decide +kernel
theorem Sd56_48_proper_failG : ∀ zs ∈ Sd56_48_xsM.sublists, zs ≠ Sd56_48_xsM → unorientedCov Sd56_48_pairsG zs = false := by decide +kernel
theorem Sd56_48_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d56_48 Sd56_48_goalM s Sd56_48_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd56_48_rootChecked s hmin (by omega)
  unfold Sd56_48_RootG at hr
  rw [scr_no Sd56_48_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd56_48_cutHit_sound hcut (Sd56_48_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd56_48_SD_eq (by decide +kernel) Sd56_48_ori_ok Sd56_48_cutHitH_sound Sd56_48_checked s hs _ hf.1 (Run.perm hf.2 (Sd56_48_ori_ok h))
theorem Sd56_48_noCircuit : Lower dom_d56_48 roots_d56_48 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d56_48 goalT := by
    have h0 : isConstB dom_d56_48 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd56_48_xsM ∧ ws.Perm zs := by
    refine ⟨Sd56_48_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd56_48_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd56_48_xsM
  · subst heq; exact Sd56_48_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd56_48_pairsG (by decide +kernel) hrun'
    have hbad := Sd56_48_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d56_48 : Lower dom_d56_48 roots_d56_48 goalT 4 := Sd56_48_noCircuit

def dom_d24_16 : Nat := (71776119077928960 * 18446744073709551616 + 71776119077928960)
set_option maxRecDepth 100000 in
def roots_d24_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d24_16 : Lower dom_d24_16 roots_d24_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((71776119061217280 * 18446744073709551616 + 71776119061217280), 22, 54)] (by decide +kernel) (by decide +kernel) low_d56_48

def dom_d16_16 : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
set_option maxRecDepth 100000 in
def roots_d16_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd16_16_pairsG : List (Nat × Nat) := [(22, 54), (23, 55), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (49, 113), (50, 54), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (80, 88), (81, 89), (81, 113), (82, 90), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (112, 113), (112, 116), (112, 120), (114, 115), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def Sd16_16_r1sG : List Nat := [22, 23, 24, 25, 26, 27, 28, 29, 30, 30, 31, 31, 49, 50, 51, 51, 52, 52, 53, 53, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 80, 81, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 112, 112, 112, 114, 114, 114]
set_option maxRecDepth 100000 in
def Sd16_16_r2sG : List Nat := [54, 55, 88, 89, 90, 91, 92, 93, 62, 94, 63, 95, 113, 54, 55, 115, 54, 116, 55, 117, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 88, 89, 113, 90, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 113, 116, 120, 115, 118, 122]
def Sd16_16_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd16_16_pool6G : List Nat := []
def Sd16_16_xsM : List Nat := roots_d16_16.map (· &&& dom_d16_16)
def Sd16_16_goalM : Nat := goalT &&& dom_d16_16
def Sd16_16_NN : Nat → Nat
  | 6 => 1
  | _ => 0
def Sd16_16_dictT : Nat → List Nat
  | 0 => [(12297641735351828480 * 18446744073709551616 + 12297641735351828480), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (18446462603027742720 * 18446744073709551616 + 0)]
  | _ => []
def Sd16_16_wireAt (i : Nat) : Nat := (Sd16_16_dictT (i / 64)).getD (i % 64) 0
def Sd16_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5]]
  | _ => []
def Sd16_16_stT : Nat → Nat → List (List Nat)
  | 6 => Sd16_16_stT_L6
  | _ => fun _ => []
def Sd16_16_SS (s j : Nat) : List Nat := ((Sd16_16_stT s (j / 64)).getD (j % 64) []).map Sd16_16_wireAt
def Sd16_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd16_16_SS s j).map (fun w => (w, projBit Sd16_16_r1sG w, projBit Sd16_16_r2sG w))
theorem Sd16_16_SD_eq (s j : Nat) :
    Sd16_16_SD s j = (Sd16_16_SS s j).map (fun w => (w, projBit Sd16_16_r1sG w, projBit Sd16_16_r2sG w)) := rfl
def Sd16_16_htAt (s i : Nat) : Nat := hk 0 (Sd16_16_SS s i)
def Sd16_16_BM : Nat → Nat
  | 6 => 2
  | _ => 1
def Sd16_16_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd16_16_btT : Nat → Nat → List Nat
  | 6 => Sd16_16_btT_L6
  | _ => fun _ => []
def Sd16_16_btAt (s b : Nat) : Nat := (Sd16_16_btT s (b / 64)).getD (b % 64) 0
def Sd16_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd16_16_htAt s) (Sd16_16_NN s) h1 4 (Sd16_16_btAt s (h1 % Sd16_16_BM s))
def Sd16_16_idx (s : Nat) (zs : List Nat) : Nat := Sd16_16_idxH s (hk 0 zs)
def Sd16_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (3, 0), (4, 0), (1, 0), (5, 0), (2, 0)]
  | _ => []
def Sd16_16_CM : Nat → Nat
  | 5 => 6
  | _ => 1
def Sd16_16_cpT_L5 : Nat → List Nat
  | 0 => [42072949063684, 6743598235649, 8259623845890, 619456430080, 37507946840064, 44669797990405, 30274212003843, 16761844596739, 35287938433025, 39646360371200]
  | _ => []
def Sd16_16_cpT : Nat → Nat → List Nat
  | 5 => Sd16_16_cpT_L5
  | _ => fun _ => []
def Sd16_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 6, 7, 10]
  | _ => []
def Sd16_16_cbT : Nat → Nat → List Nat
  | 5 => Sd16_16_cbT_L5
  | _ => fun _ => []
def Sd16_16_cbAt (s b : Nat) : Nat := (Sd16_16_cbT s (b / 64)).getD (b % 64) 0
def Sd16_16_cpAt (s i : Nat) : Nat := (Sd16_16_cpT s (i / 64)).getD (i % 64) 0
def Sd16_16_cvAt (k : Nat) : Nat :=
  let e := (Sd16_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd16_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d17_16 roots_d17_16 5 s ws hint
  | 1 => checkCutEntry dom_d17_17 roots_d17_17 5 s ws hint
  | 2 => checkCutEntry dom_d21_20 roots_d21_20 4 s ws hint
  | 3 => checkCutEntry dom_d48_48 roots_d48_48 5 s ws hint
  | 4 => checkCutEntry dom_d18_18 roots_d18_18 5 s ws hint
  | 5 => checkCutEntry dom_d24_16 roots_d24_16 5 s ws hint
  | _ => false
def Sd16_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd16_16_cpAt s) (fun k => Sd16_16_checkCutByIdx s ws (Sd16_16_cvAt k)) (h1 / Sd16_16_CM s) 12
    (Sd16_16_cbAt s (h1 % Sd16_16_CM s)) (Sd16_16_cbAt s (h1 % Sd16_16_CM s + 1))
def Sd16_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd16_16_cutHitH s (hk 0 ws) ws
theorem Sd16_16_cutHitH_sound {u ys} (h : Sd16_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d16_16 Sd16_16_goalM u ys := by
  unfold Sd16_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd16_16_checkCutByIdx u ys (Sd16_16_cvAt k) = true := hk1
  unfold Sd16_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_20 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d48_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d18_18 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d24_16 _ hc
  · contradiction
theorem Sd16_16_cutHit_sound {u ys} (h : Sd16_16_cutHit u ys = true) : ¬ RunD dom_d16_16 Sd16_16_goalM u ys := Sd16_16_cutHitH_sound h
def Sd16_16_symsG : List (List (Nat × Nat)) := []
theorem Sd16_16_symsG_ok : Sd16_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d16_16 == dom_d16_16) && (applyMoves ms Sd16_16_goalM == Sd16_16_goalM)) = true := by decide +kernel
def Sd16_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd16_16_xsG : List Nat := []
def Sd16_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd16_16_symsG cz (hk 0 cz)
def Sd16_16_oriC (zs : List Nat) : List Nat := capply dom_d16_16 Sd16_16_goalM (csel (ckeys Sd16_16_xsG Sd16_16_goalM zs) Sd16_16_netG) zs
def Sd16_16_ori (zs : List Nat) : List Nat := Sd16_16_oriP (Sd16_16_oriC zs)
theorem Sd16_16_ori_ok {u ys} (h : RunD dom_d16_16 Sd16_16_goalM u ys) : RunD dom_d16_16 Sd16_16_goalM u (Sd16_16_ori ys) :=
  pickMin_runD 0 (Sd16_16_oriC ys) (capply_runD (csel (ckeys Sd16_16_xsG Sd16_16_goalM ys) Sd16_16_netG) ys h) Sd16_16_symsG (Sd16_16_oriC ys) (hk 0 (Sd16_16_oriC ys)) Sd16_16_symsG_ok (capply_runD (csel (ckeys Sd16_16_xsG Sd16_16_goalM ys) Sd16_16_netG) ys h)
def Sd16_16_Z (s : Nat) := bar dom_d16_16 Sd16_16_goalM Sd16_16_pairsG Sd16_16_r1sG Sd16_16_r2sG Sd16_16_mpG Sd16_16_SD Sd16_16_SS Sd16_16_NN Sd16_16_htAt Sd16_16_idxH Sd16_16_ori 0 Sd16_16_pool6G Sd16_16_cutHitH s
theorem Sd16_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 0 i = true := by omega
theorem Sd16_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 1 i = true := by omega
theorem Sd16_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 2 i = true := by omega
theorem Sd16_16_z3 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 3 i = true := by omega
theorem Sd16_16_z4 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 4 i = true := by omega
theorem Sd16_16_z5 : ∀ i, 0 ≤ i → i < 0 → Sd16_16_Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd16_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd16_16_Z 6) 1 0 = true)
theorem Sd16_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd16_16_NN s, Sd16_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd16_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd16_16_z6 i (Nat.zero_le i) hi
def Sd16_16_RootG (s : Nat) : Bool :=
  scr dom_d16_16 Sd16_16_goalM s Sd16_16_pool6G Sd16_16_xsM || Sd16_16_cutHit s (Sd16_16_ori Sd16_16_xsM) || found Sd16_16_SS Sd16_16_NN Sd16_16_idx s (Sd16_16_ori Sd16_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd16_16_rootChecked : span Sd16_16_RootG 2 5 = true := by decide +kernel
theorem Sd16_16_proper_failG : ∀ zs ∈ Sd16_16_xsM.sublists, zs ≠ Sd16_16_xsM → unorientedCov Sd16_16_pairsG zs = false := by decide +kernel
theorem Sd16_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d16_16 Sd16_16_goalM s Sd16_16_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd16_16_rootChecked s hmin (by omega)
  unfold Sd16_16_RootG at hr
  rw [scr_no Sd16_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd16_16_cutHit_sound hcut (Sd16_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd16_16_SD_eq (by decide +kernel) Sd16_16_ori_ok Sd16_16_cutHitH_sound Sd16_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd16_16_ori_ok h))
theorem Sd16_16_noCircuit : Lower dom_d16_16 roots_d16_16 goalT 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d16_16 goalT := by
    have h0 : isConstB dom_d16_16 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd16_16_xsM ∧ ws.Perm zs := by
    refine ⟨Sd16_16_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd16_16_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd16_16_xsM
  · subst heq; exact Sd16_16_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd16_16_pairsG (by decide +kernel) hrun'
    have hbad := Sd16_16_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d16_16 : Lower dom_d16_16 roots_d16_16 goalT 7 := Sd16_16_noCircuit

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 53, 55)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d3_0 : Nat := (1229782938247303441 * 18446744073709551616 + 1229782938247303441)
set_option maxRecDepth 100000 in
def roots_d3_0 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_0 : Lower dom_d3_0 roots_d3_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1229782938247303441 * 18446744073709551616 + 0), 24, 88)] (by decide +kernel) (by decide +kernel) low_d67_64

def dom_d2_0 : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
set_option maxRecDepth 100000 in
def roots_d2_0 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d2_0 : Lower dom_d2_0 roots_d2_0 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 96, 97)] (by decide +kernel) (by decide +kernel) low_d3_0

def dom_d66_64 : Nat := (3689348814741910323 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d66_64 : Lower dom_d66_64 roots_d66_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459565876494606882 * 18446744073709551616 + 0), 96, 97)] (by decide +kernel) (by decide +kernel) low_d67_64

def dom_d70_64 : Nat := (217020518514230019 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_64 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd70_64_pairsG : List (Nat × Nat) := [(65, 97), (72, 88), (72, 104), (73, 89), (73, 105), (80, 88), (81, 89), (81, 113), (96, 97), (96, 104), (112, 113), (112, 120)]
set_option maxRecDepth 100000 in
def Sd70_64_r1sG : List Nat := [65, 72, 72, 73, 73, 80, 81, 81, 96, 96, 112, 112]
set_option maxRecDepth 100000 in
def Sd70_64_r2sG : List Nat := [97, 88, 104, 89, 105, 88, 89, 113, 97, 104, 113, 120]
def Sd70_64_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd70_64_pool6G : List Nat := []
def Sd70_64_xsM : List Nat := roots_d70_64.map (· &&& dom_d70_64)
def Sd70_64_goalM : Nat := goalT &&& dom_d70_64
def Sd70_64_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd70_64_dictT : Nat → List Nat
  | 0 => [(144680345676153346 * 18446744073709551616 + 0), (216176080698999552 * 18446744073709551616 + 0), (217017207094444032 * 18446744073709551616 + 0), (217020518463700992 * 18446744073709551616 + 0)]
  | _ => []
def Sd70_64_wireAt (i : Nat) : Nat := (Sd70_64_dictT (i / 64)).getD (i % 64) 0
def Sd70_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd70_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd70_64_stT_L3
  | _ => fun _ => []
def Sd70_64_SS (s j : Nat) : List Nat := ((Sd70_64_stT s (j / 64)).getD (j % 64) []).map Sd70_64_wireAt
def Sd70_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd70_64_SS s j).map (fun w => (w, projBit Sd70_64_r1sG w, projBit Sd70_64_r2sG w))
theorem Sd70_64_SD_eq (s j : Nat) :
    Sd70_64_SD s j = (Sd70_64_SS s j).map (fun w => (w, projBit Sd70_64_r1sG w, projBit Sd70_64_r2sG w)) := rfl
def Sd70_64_htAt (s i : Nat) : Nat := hk 0 (Sd70_64_SS s i)
def Sd70_64_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd70_64_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd70_64_btT : Nat → Nat → List Nat
  | 3 => Sd70_64_btT_L3
  | _ => fun _ => []
def Sd70_64_btAt (s b : Nat) : Nat := (Sd70_64_btT s (b / 64)).getD (b % 64) 0
def Sd70_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd70_64_htAt s) (Sd70_64_NN s) h1 4 (Sd70_64_btAt s (h1 % Sd70_64_BM s))
def Sd70_64_idx (s : Nat) (zs : List Nat) : Nat := Sd70_64_idxH s (hk 0 zs)
def Sd70_64_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd70_64_CM : Nat → Nat
  | _ => 1
def Sd70_64_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd70_64_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd70_64_cbAt (s b : Nat) : Nat := (Sd70_64_cbT s (b / 64)).getD (b % 64) 0
def Sd70_64_cpAt (s i : Nat) : Nat := (Sd70_64_cpT s (i / 64)).getD (i % 64) 0
def Sd70_64_cvAt (k : Nat) : Nat :=
  let e := (Sd70_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd70_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd70_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd70_64_cpAt s) (fun k => Sd70_64_checkCutByIdx s ws (Sd70_64_cvAt k)) (h1 / Sd70_64_CM s) 12
    (Sd70_64_cbAt s (h1 % Sd70_64_CM s)) (Sd70_64_cbAt s (h1 % Sd70_64_CM s + 1))
def Sd70_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd70_64_cutHitH s (hk 0 ws) ws
theorem Sd70_64_cutHitH_sound {u ys} (h : Sd70_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d70_64 Sd70_64_goalM u ys := by
  unfold Sd70_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd70_64_checkCutByIdx u ys (Sd70_64_cvAt k) = true := hk1
  unfold Sd70_64_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd70_64_cutHit_sound {u ys} (h : Sd70_64_cutHit u ys = true) : ¬ RunD dom_d70_64 Sd70_64_goalM u ys := Sd70_64_cutHitH_sound h
def Sd70_64_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd70_64_symsG_ok : Sd70_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d70_64 == dom_d70_64) && (applyMoves ms Sd70_64_goalM == Sd70_64_goalM)) = true := by decide +kernel
def Sd70_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd70_64_xsG : List Nat := []
def Sd70_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd70_64_symsG cz (hk 0 cz)
def Sd70_64_oriC (zs : List Nat) : List Nat := capply dom_d70_64 Sd70_64_goalM (csel (ckeys Sd70_64_xsG Sd70_64_goalM zs) Sd70_64_netG) zs
def Sd70_64_ori (zs : List Nat) : List Nat := Sd70_64_oriP (Sd70_64_oriC zs)
theorem Sd70_64_ori_ok {u ys} (h : RunD dom_d70_64 Sd70_64_goalM u ys) : RunD dom_d70_64 Sd70_64_goalM u (Sd70_64_ori ys) :=
  pickMin_runD 0 (Sd70_64_oriC ys) (capply_runD (csel (ckeys Sd70_64_xsG Sd70_64_goalM ys) Sd70_64_netG) ys h) Sd70_64_symsG (Sd70_64_oriC ys) (hk 0 (Sd70_64_oriC ys)) Sd70_64_symsG_ok (capply_runD (csel (ckeys Sd70_64_xsG Sd70_64_goalM ys) Sd70_64_netG) ys h)
def Sd70_64_Z (s : Nat) := bar dom_d70_64 Sd70_64_goalM Sd70_64_pairsG Sd70_64_r1sG Sd70_64_r2sG Sd70_64_mpG Sd70_64_SD Sd70_64_SS Sd70_64_NN Sd70_64_htAt Sd70_64_idxH Sd70_64_ori 0 Sd70_64_pool6G Sd70_64_cutHitH s
theorem Sd70_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd70_64_Z 0 i = true := by omega
theorem Sd70_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd70_64_Z 1 i = true := by omega
theorem Sd70_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd70_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd70_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd70_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd70_64_Z 3) 1 0 = true)
theorem Sd70_64_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd70_64_NN s, Sd70_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd70_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd70_64_z3 i (Nat.zero_le i) hi
def Sd70_64_RootG (s : Nat) : Bool :=
  scr dom_d70_64 Sd70_64_goalM s Sd70_64_pool6G Sd70_64_xsM || Sd70_64_cutHit s (Sd70_64_ori Sd70_64_xsM) || found Sd70_64_SS Sd70_64_NN Sd70_64_idx s (Sd70_64_ori Sd70_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd70_64_rootChecked : span Sd70_64_RootG 1 3 = true := by decide +kernel
theorem Sd70_64_proper_failG : ∀ zs ∈ Sd70_64_xsM.sublists, zs ≠ Sd70_64_xsM → unorientedCov Sd70_64_pairsG zs = false := by decide +kernel
theorem Sd70_64_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d70_64 Sd70_64_goalM s Sd70_64_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd70_64_rootChecked s hmin (by omega)
  unfold Sd70_64_RootG at hr
  rw [scr_no Sd70_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd70_64_cutHit_sound hcut (Sd70_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd70_64_SD_eq (by decide +kernel) Sd70_64_ori_ok Sd70_64_cutHitH_sound Sd70_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd70_64_ori_ok h))
theorem Sd70_64_noCircuit : Lower dom_d70_64 roots_d70_64 goalT 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_d70_64 goalT := by
    have h0 : isConstB dom_d70_64 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist Sd70_64_xsM ∧ ws.Perm zs := by
    refine ⟨Sd70_64_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : Sd70_64_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = Sd70_64_xsM
  · subst heq; exact Sd70_64_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) Sd70_64_pairsG (by decide +kernel) hrun'
    have hbad := Sd70_64_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_d70_64 : Lower dom_d70_64 roots_d70_64 goalT 4 := Sd70_64_noCircuit

def dom_d6_0 : Nat := (217020518514230019 * 18446744073709551616 + 217020518514230019)
set_option maxRecDepth 100000 in
def roots_d6_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d6_0 : Lower dom_d6_0 roots_d6_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((217020518514230019 * 18446744073709551616 + 0), 24, 88)] (by decide +kernel) (by decide +kernel) low_d70_64

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def S127_pairsG : List (Nat × Nat) := [(22, 54), (23, 55), (24, 88), (25, 89), (26, 90), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (35, 99), (36, 100), (38, 54), (39, 55), (46, 62), (47, 63), (50, 54), (51, 55), (52, 54), (53, 55), (58, 62), (59, 63), (60, 62), (61, 63), (65, 97), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (72, 104), (73, 89), (74, 90), (75, 91), (76, 92), (77, 93), (78, 94), (79, 95), (80, 88), (81, 89), (82, 90), (83, 91), (84, 92), (85, 93), (86, 94), (87, 95), (96, 97), (96, 100), (96, 104), (98, 99), (98, 102), (98, 106), (112, 113), (112, 116), (112, 120), (114, 115), (114, 118), (114, 122)]
set_option maxRecDepth 100000 in
def S127_r1sG : List Nat := [22, 23, 24, 25, 26, 27, 28, 29, 30, 30, 31, 31, 33, 35, 36, 38, 39, 46, 47, 50, 51, 52, 53, 58, 59, 60, 61, 65, 67, 68, 69, 70, 71, 72, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 96, 96, 96, 98, 98, 98, 112, 112, 112, 114, 114, 114]
set_option maxRecDepth 100000 in
def S127_r2sG : List Nat := [54, 55, 88, 89, 90, 91, 92, 93, 62, 94, 63, 95, 97, 99, 100, 54, 55, 62, 63, 54, 55, 54, 55, 62, 63, 62, 63, 97, 99, 100, 101, 102, 103, 88, 104, 89, 90, 91, 92, 93, 94, 95, 88, 89, 90, 91, 92, 93, 94, 95, 97, 100, 104, 99, 102, 106, 113, 116, 120, 115, 118, 122]
def S127_mpG : Nat := 2 ^ 62 - 1
set_option maxRecDepth 100000 in
def S127_pool6G : List Nat := [96015426807395, 94889507520344, 46429626000232, 55238454703457, 87223426444086, 38703181949025, 66216372362077, 50745900757345, 9036868902488, 55238537604150, 57304752348276, 66320036485240, 62995080885849, 38857464443233, 50780813678698, 21240062698849, 40991693813351, 30980594752108, 95915934706012, 81622216956248, 54010075773528, 61886709907051, 90414220012120, 125521884755800, 64967007954787, 33188610666852]
def S127_xsM : List Nat := roots_127.map (· &&& dom_127)
def S127_goalM : Nat := goalT &&& dom_127
def S127_NN : Nat → Nat
  | 4 => 6
  | 5 => 26
  | 6 => 57
  | 7 => 111
  | 8 => 24
  | 9 => 1
  | _ => 0
def S127_dictT : Nat → List Nat
  | 0 => [(14757395258967641292 * 18446744073709551616 + 14757395258967641292), (18442521884617670400 * 18446744073709551616 + 17361641477096079360), (18445336677345591210 * 18446744073709551616 + 0), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (13889313184910721216 * 18446744073709551616 + 13889313184910721216), (18085043205308416000 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 0), (18445336673056194560 * 18446744073709551616 + 18085043205308416000), (18446744073709551615 * 18446744073709551616 + 0), (18085043205308416000 * 18446744073709551616 + 18085043205308416000), (18446744069414584320 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12297829382473034410), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446744073709486080 * 18446744073709551616 + 14757170078986272768), (18445336677345591210 * 18446744073709551616 + 17361641477096079360), (18446744073709486080 * 18446744073709551616 + 18446462603027742720), (18446744073709551615 * 18446744073709551616 + 14757395255531667456), (18445336677345591210 * 18446744073709551616 + 18085043208171727530), (18446744069414584320 * 18446744073709551616 + 14757170078986272768), (18446462603027742720 * 18446744073709551616 + 14757170078986272768), (17361641477096079360 * 18446744073709551616 + 17361641477096079360), (18422818331321958400 * 18446744073709551616 + 0), (14757170082422194176 * 18446744073709551616 + 14757170082422194176), (18374686483949813760 * 18446744073709551616 + 18374686483949813760), (18422818335611355050 * 18446744073709551616 + 0), (18085043208171727530 * 18446744073709551616 + 18085043208171727530), (18446744073709551615 * 18446744073709551616 + 13889313181676863488), (13889101254044418048 * 18446744073709551616 + 13889101254044418048), (18085043209519168250 * 18446744073709551616 + 18085043209519168250), (18442521884617670400 * 18446744073709551616 + 18442521884617670400), (18446744073709486080 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 14757170082422194176), (18446462603027742720 * 18446744073709551616 + 0), (17361641481138401520 * 18446744073709551616 + 13889101254044418048), (14757395255531667456 * 18446744073709551616 + 14757395255531667456), (18085043209519168250 * 18446744073709551616 + 0), (18442240478360371200 * 18446744073709551616 + 17361376563513262080), (18446462598732840960 * 18446744073709551616 + 18446462598732840960), (18446462603027742720 * 18446744073709551616 + 18446462598732840960), (18422818335611355050 * 18446744073709551616 + 18422818335611355050), (13889313181676863488 * 18446744073709551616 + 13889313181676863488), (18446744073709551615 * 18446744073709551616 + 14757170078986272768), 18446744073709551615, (281470681808895 * 18446744073709551616 + 281470681808895), (17361376567555522560 * 18446744073709551616 + 17361376567555522560), (4294967295 * 18446744073709551616 + 4294967295), (17361641481138401520 * 18446744073709551616 + 13889313181676863488), (18422818331321958400 * 18446744073709551616 + 18422818331321958400), (71777214294589695 * 18446744073709551616 + 18446744073709551615), 14757395258967641292, (1085102592571150095 * 18446744073709551616 + 1085102592571150095), (71777214294589695 * 18446744073709551616 + 71777214294589695), (3689573991287357439 * 18446744073709551616 + 3689573991287357439), (1085102596613472255 * 18446744073709551616 + 1085102596613472255), (17361641481391046655 * 18446744073709551616 + 17361641481391046655), (18422818335611355050 * 18446744073709551616 + 12297829382473034410), (17361641481138401520 * 18446744073709551616 + 0), (14757395258967641292 * 18446744073709551616 + 14757395255531667456), (14757170078986272768 * 18446744073709551616 + 14757170078986272768), (12297829382473034410 * 18446744073709551616 + 18446744073709551615), (18442521884633399280 * 18446744073709551616 + 17361641481138401520), (3689348818177884159 * 18446744073709551616 + 3689348818177884159)]
  | 1 => [(18446744073709551615 * 18446744073709551616 + 18374966855136706560), (12297829383904690175 * 18446744073709551616 + 12297829383904690175), (18446744073709551615 * 18446744073709551616 + 18446744069414584320), (18374966859414961920 * 18446744073709551616 + 18446744073709551615), (17361641481138401520 * 18446744073709551616 + 17361641477096079360), (18374966859414961920 * 18446744073709551616 + 18374966855136706560), (18374966855136706560 * 18446744073709551616 + 18374966855136706560)]
  | _ => []
def S127_wireAt (i : Nat) : Nat := (S127_dictT (i / 64)).getD (i % 64) 0
def S127_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 7, 3, 4], [0, 1, 8, 3, 9], [5, 10, 7, 3, 11], [12, 13, 14, 15], [0, 14, 16, 3, 11]]
  | _ => []
def S127_stT_L5 : Nat → List (List Nat)
  | 0 => [[12, 13, 14, 11, 17, 18], [0, 1, 19, 3, 4, 9], [5, 6, 14, 3, 4, 9], [12, 0, 1, 3, 11], [0, 14, 16, 3, 4, 9], [12, 13, 7, 3, 20], [12, 13, 14, 21, 11], [0, 22, 14, 23, 3, 9], [24, 13, 25, 26, 4, 9], [27, 14, 3, 4, 28], [29, 10, 14, 3, 4, 9], [5, 10, 14, 3, 11, 9], [5, 30, 7, 3, 11, 4], [12, 31, 3, 4, 28], [12, 13, 14, 32, 33], [0, 13, 6, 7, 3, 4], [12, 13, 14, 34, 20], [12, 35, 25, 14, 4, 9], [30, 14, 3, 4, 28], [36, 13, 14, 26, 3, 11], [12, 13, 25, 14, 20, 9], [0, 22, 14, 26, 3, 11], [0, 13, 10, 7, 3, 11], [5, 10, 7, 3, 4, 9], [5, 37, 7, 3, 4], [12, 0, 38, 1, 4, 9]]
  | _ => []
def S127_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 13, 30, 7, 3, 11, 4], [12, 36, 13, 14, 34, 3, 11], [12, 13, 14, 34, 4, 33], [5, 30, 14, 34, 3, 4, 9], [12, 24, 13, 14, 34, 11, 4], [12, 13, 7, 3, 4, 33], [5, 30, 14, 3, 11, 4, 9], [12, 0, 13, 14, 39, 34, 11], [0, 13, 25, 26, 3, 4, 9], [0, 13, 10, 7, 3, 4, 9], [0, 13, 37, 7, 3, 4], [12, 0, 13, 14, 40, 11], [12, 13, 14, 3, 20, 4, 9], [5, 30, 14, 39, 3, 4, 9], [24, 13, 25, 41, 4, 9], [12, 13, 14, 21, 4, 9], [12, 13, 14, 3, 20, 9], [42, 27, 14, 3, 4, 9], [12, 42, 31, 3, 4, 9], [12, 13, 14, 21, 3, 4, 9], [12, 22, 14, 3, 4, 28], [12, 13, 14, 3, 4, 43], [44, 5, 30, 14, 3, 4], [0, 13, 6, 14, 3, 4, 9], [12, 13, 14, 3, 11, 18], [45, 5, 30, 14, 4, 9], [12, 24, 13, 14, 32, 9], [0, 22, 14, 26, 3, 4, 9], [0, 46, 10, 14, 3, 4, 9], [12, 5, 13, 7, 3, 11, 4], [0, 13, 10, 14, 3, 11, 9], [5, 37, 14, 3, 4, 9], [24, 13, 10, 14, 3, 4, 9], [12, 13, 14, 3, 4, 28], [36, 13, 14, 26, 3, 4, 9], [12, 13, 25, 14, 4, 9, 33], [5, 10, 14, 3, 4, 9], [42, 30, 14, 3, 4, 9], [29, 30, 14, 3, 4, 9], [12, 0, 1, 3, 4, 9], [24, 13, 14, 41, 34, 4, 9], [12, 0, 22, 7, 3, 11], [12, 35, 14, 3, 4, 9], [47, 5, 30, 14, 3, 4, 9], [36, 13, 14, 41, 3, 11, 9], [24, 13, 14, 26, 3, 4, 9], [0, 13, 14, 23, 3, 4, 9], [12, 0, 22, 14, 11, 17, 9], [47, 5, 30, 14, 3, 9], [0, 22, 14, 41, 3, 11, 9], [12, 36, 13, 7, 3, 11], [12, 48, 14, 3, 4, 9], [5, 30, 7, 3, 4, 9], [12, 36, 13, 14, 11, 17, 9], [0, 22, 14, 49, 3, 9], [12, 0, 22, 14, 34, 3, 11], [0, 13, 14, 26, 3, 11, 4]]
  | _ => []
def S127_stT_L7 : Nat → List (List Nat)
  | 0 => [[50, 12, 0, 13, 3, 4, 9], [51, 12, 13, 14, 3, 4, 9], [12, 36, 13, 7, 3, 4, 9], [12, 5, 13, 7, 3, 4, 9], [0, 22, 14, 41, 3, 4, 9], [47, 45, 12, 0, 13, 14, 9], [12, 0, 13, 7, 3, 11, 4, 9], [44, 0, 13, 30, 14, 3, 4], [12, 0, 22, 31, 3, 4, 9], [47, 52, 12, 0, 14, 3, 9], [12, 36, 13, 14, 34, 3, 4, 9], [12, 5, 13, 14, 34, 3, 4, 9], [5, 30, 14, 3, 4, 9], [0, 13, 14, 26, 3, 4, 9], [12, 0, 22, 7, 3, 4, 9], [12, 0, 22, 14, 34, 3, 4, 9], [45, 53, 12, 0, 13, 4, 9], [12, 0, 13, 14, 40, 4, 9], [53, 12, 24, 13, 3, 4, 9], [12, 24, 13, 14, 3, 11, 4, 9], [0, 13, 25, 41, 3, 4, 9], [54, 12, 13, 14, 3, 4, 9], [45, 12, 36, 13, 14, 4, 9], [45, 12, 5, 13, 14, 4, 9], [55, 12, 0, 14, 3, 4, 9], [52, 12, 36, 14, 3, 4, 9], [45, 12, 0, 22, 14, 4, 9], [12, 0, 13, 14, 3, 32, 9], [12, 24, 22, 14, 3, 4, 9], [12, 0, 13, 14, 11, 4, 17, 9], [47, 12, 0, 56, 14, 3, 9], [0, 13, 30, 7, 3, 4, 9], [0, 13, 30, 14, 34, 3, 4, 9], [12, 0, 13, 14, 39, 3, 11, 9], [12, 42, 22, 14, 3, 4, 9], [47, 53, 12, 0, 13, 3, 9], [0, 22, 27, 14, 3, 4, 9], [47, 12, 36, 13, 14, 3, 9], [47, 12, 5, 13, 14, 3, 9], [45, 0, 13, 30, 14, 4, 9], [24, 13, 30, 14, 3, 4, 9], [12, 5, 13, 14, 39, 3, 4, 9], [12, 36, 13, 14, 3, 11, 9], [0, 13, 7, 57, 3, 4, 9], [12, 5, 58, 14, 3, 4, 9], [47, 12, 0, 22, 14, 3, 9], [0, 13, 10, 14, 3, 4, 9], [12, 0, 22, 14, 3, 11, 9], [12, 59, 13, 14, 3, 4, 9], [53, 12, 36, 13, 3, 4, 9], [0, 13, 37, 14, 3, 4, 9], [47, 12, 5, 13, 14, 3, 4, 9], [44, 0, 13, 14, 41, 3, 4], [12, 13, 14, 3, 4, 9, 33], [12, 36, 13, 14, 3, 11, 4, 9], [12, 5, 13, 14, 3, 11, 4, 9], [12, 36, 22, 14, 3, 4, 9], [12, 5, 22, 14, 3, 4, 9], [12, 29, 13, 14, 3, 4, 9], [53, 12, 0, 22, 3, 4, 9], [12, 0, 22, 14, 3, 11, 4, 9], [47, 0, 13, 30, 14, 3, 9], [44, 12, 0, 13, 7, 3, 4], [0, 13, 30, 14, 39, 3, 4, 9]]
  | 1 => [[12, 24, 13, 14, 34, 4, 9], [12, 60, 13, 14, 3, 4, 9], [36, 13, 30, 14, 3, 4, 9], [47, 0, 13, 30, 14, 3, 4, 9], [44, 61, 0, 13, 14, 3, 4], [0, 13, 7, 41, 3, 4, 9], [12, 24, 13, 25, 14, 4, 9], [0, 13, 30, 14, 3, 11, 4, 9], [44, 45, 12, 0, 13, 14, 4], [0, 13, 14, 41, 34, 3, 4, 9], [44, 12, 24, 13, 14, 3, 4], [44, 52, 12, 0, 14, 3, 4], [12, 0, 7, 62, 3, 4, 9], [0, 22, 30, 14, 3, 4, 9], [12, 13, 14, 3, 4, 9, 18], [63, 12, 13, 14, 3, 4, 9], [45, 0, 13, 14, 41, 4, 9], [24, 13, 14, 41, 3, 4, 9], [12, 0, 13, 14, 3, 4, 64], [12, 0, 13, 7, 34, 3, 4, 9], [12, 42, 13, 14, 3, 4, 9], [45, 12, 0, 13, 7, 4, 9], [47, 65, 0, 13, 14, 3, 9], [12, 0, 13, 14, 39, 34, 4, 9], [12, 0, 13, 14, 3, 11, 66], [12, 24, 13, 7, 3, 4, 9], [44, 47, 12, 0, 13, 14, 3], [52, 12, 0, 7, 3, 4, 9], [0, 46, 30, 14, 3, 4, 9], [12, 0, 13, 7, 3, 11, 4], [47, 0, 13, 14, 41, 3, 9], [44, 53, 12, 0, 13, 3, 4], [52, 12, 24, 14, 3, 4, 9], [44, 12, 36, 13, 14, 3, 4], [44, 12, 5, 13, 14, 3, 4], [44, 12, 0, 13, 67, 3, 4], [12, 0, 13, 14, 34, 3, 11, 4], [45, 52, 12, 0, 14, 4, 9], [0, 13, 14, 49, 3, 4, 9], [44, 12, 0, 22, 14, 3, 4], [51, 44, 12, 13, 14, 3, 4], [47, 12, 0, 13, 7, 3, 9], [36, 13, 14, 41, 3, 4, 9], [0, 13, 14, 41, 3, 11, 4, 9], [12, 0, 68, 14, 3, 4, 9], [12, 0, 13, 69, 3, 4, 9], [47, 12, 24, 13, 14, 3, 9]]
  | _ => []
def S127_stT_L8 : Nat → List (List Nat)
  | 0 => [[12, 0, 13, 7, 14, 3, 4, 9], [44, 12, 0, 13, 14, 3, 4, 9], [53, 12, 0, 13, 3, 4, 9], [12, 0, 46, 13, 14, 3, 4, 9], [12, 0, 22, 14, 3, 4, 9], [12, 0, 13, 7, 3, 4, 9], [47, 12, 0, 13, 14, 3, 4, 9], [12, 5, 13, 14, 3, 4, 9], [12, 0, 13, 14, 34, 3, 4, 9], [45, 12, 0, 13, 14, 4, 9], [12, 24, 13, 14, 3, 4, 9], [47, 12, 0, 13, 14, 3, 9], [12, 36, 13, 14, 3, 4, 9], [12, 0, 13, 14, 3, 11, 4, 9], [0, 13, 14, 41, 3, 4, 9], [12, 0, 13, 14, 3, 4, 9, 66], [52, 12, 0, 14, 3, 4, 9], [12, 0, 58, 13, 14, 3, 4, 9], [44, 12, 0, 13, 14, 3, 4], [12, 0, 13, 70, 14, 3, 4, 9], [12, 0, 13, 25, 14, 3, 4, 9], [12, 0, 22, 13, 14, 3, 4, 9], [0, 13, 30, 14, 3, 4, 9], [12, 0, 13, 14, 39, 3, 4, 9]]
  | _ => []
def S127_stT_L9 : Nat → List (List Nat)
  | 0 => [[12, 0, 13, 14, 3, 4, 9]]
  | _ => []
def S127_stT : Nat → Nat → List (List Nat)
  | 4 => S127_stT_L4
  | 5 => S127_stT_L5
  | 6 => S127_stT_L6
  | 7 => S127_stT_L7
  | 8 => S127_stT_L8
  | 9 => S127_stT_L9
  | _ => fun _ => []
def S127_SS (s j : Nat) : List Nat := ((S127_stT s (j / 64)).getD (j % 64) []).map S127_wireAt
def S127_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w))
theorem S127_SD_eq (s j : Nat) :
    S127_SD s j = (S127_SS s j).map (fun w => (w, projBit S127_r1sG w, projBit S127_r2sG w)) := rfl
def S127_htAt (s i : Nat) : Nat := hk 0 (S127_SS s i)
def S127_BM : Nat → Nat
  | 4 => 10
  | 5 => 43
  | 6 => 86
  | 7 => 167
  | 8 => 37
  | 9 => 2
  | _ => 1
def S127_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 3, 5, 5, 5, 6]
  | _ => []
def S127_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 3, 4, 4, 4, 5, 5, 8, 8, 8, 9, 10, 13, 15, 15, 15, 17, 19, 20, 20, 20, 21, 21, 21, 21, 22, 22, 24, 24, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25]
  | _ => []
def S127_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 4, 5, 5, 5, 6, 6, 6, 8, 9, 9, 10, 10, 12, 13, 13, 14, 14, 16, 17, 17, 18, 18, 19, 19, 21, 21, 22, 24, 24, 25, 26, 26, 27, 27, 27, 29, 29, 29, 31, 31, 33, 33, 33, 34, 35, 36, 36, 36, 37, 37, 37, 37, 37, 38, 38, 40, 41, 43]
  | 1 => [45, 45, 45, 46, 47, 49, 49, 50, 51, 51, 52, 52, 53, 53, 55, 56, 56, 56, 56, 56, 56, 56]
  | _ => []
def S127_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 5, 6, 6, 7, 9, 10, 10, 10, 13, 13, 14, 14, 15, 15, 15, 17, 19, 22, 24, 24, 24, 25, 26, 26, 26, 27, 29, 30, 30, 30, 30, 30, 30, 30, 31, 32, 32, 32, 34, 35, 35, 35, 36, 36, 36, 39, 39, 39, 40, 41, 43, 44, 46, 47, 47, 47, 47, 49, 49, 50]
  | 1 => [51, 51, 52, 52, 53, 54, 54, 56, 56, 58, 58, 58, 58, 60, 61, 62, 62, 63, 63, 63, 64, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 66, 69, 69, 69, 70, 71, 73, 75, 75, 75, 76, 76, 76, 76, 76, 78, 79, 81, 82, 83, 84, 84, 84, 84, 84, 84, 84, 84, 84, 85, 86, 90, 90]
  | 2 => [91, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 95, 95, 95, 96, 97, 97, 99, 101, 101, 101, 102, 102, 103, 106, 106, 106, 106, 107, 107, 107, 107, 107, 109, 109, 110, 110, 110, 111]
  | _ => []
def S127_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 5, 7, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 11, 12, 13, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 22, 22]
  | _ => []
def S127_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def S127_btT : Nat → Nat → List Nat
  | 4 => S127_btT_L4
  | 5 => S127_btT_L5
  | 6 => S127_btT_L6
  | 7 => S127_btT_L7
  | 8 => S127_btT_L8
  | 9 => S127_btT_L9
  | _ => fun _ => []
def S127_btAt (s b : Nat) : Nat := (S127_btT s (b / 64)).getD (b % 64) 0
def S127_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (S127_htAt s) (S127_NN s) h1 4 (S127_btAt s (h1 % S127_BM s))
def S127_idx (s : Nat) (zs : List Nat) : Nat := S127_idxH s (hk 0 zs)
def S127_hdT : Nat → List (Nat × Nat)
  | 0 => [(266505, 0), (786695, 0), (1220312318724, 0), (12, 0), (1495459201796, 0), (2032913122052, 0), (2323668308116480, 0), (1065218, 0), (11, 0), (5, 0), (541606404, 0), (1981390275329, 0), (1994312647424, 0), (1679053316, 0), (3, 0), (1364509188, 0), (9, 0), (1377059328, 0), (7, 0), (807173, 0), (1666515457, 0), (262403, 0), (1448100356, 0), (1393574404, 0), (10, 0), (1443631620, 0), (2032896328448, 0), (786701, 0), (1444485808897, 0), (13, 0), (1977133040384, 0), (540930, 0), (1499750236928, 0), (1174934020, 0), (1942773039872, 0), (1410192380673, 0), (1220312843009, 0), (1444485808896, 0), (1500018705152, 0), (2032896328449, 0), (1645498884, 0), (1499750253312, 0), (786690, 0), (1495190749953, 0), (266504, 0), (4, 0), (1444485792512, 0), (1398047233, 0), (1981390275328, 0), (810582532, 0), (1942773302016, 0), (658741674752, 0), (1081604, 0), (1410630145, 0), (1393590788, 0), (1981390258944, 0), (1447821824, 0), (1375998465, 0), (1376797185, 0), (528644, 0), (1632928257, 0), (0, 0), (1360132, 0), (1, 0)]
  | 1 => [(906232320, 0), (2, 0), (1331460, 0), (542409217, 0), (1443369473, 0), (790788, 0), (1616151041, 0), (1091568128, 0), (1410335232, 0), (1364225, 0), (1090781696, 0), (1065220, 0), (1376780800, 0), (1393295872, 0), (1375994368, 0), (642793985, 0), (6, 0), (1448083968, 0), (266497, 0), (1048832, 0), (524546, 0), (262400, 0), (1091305984, 0), (1065222, 0), (542147076, 0), (1410351617, 0), (1376518656, 0), (373367296, 0), (1666515456, 0), (1628471812, 0), (1615872513, 0), (541884929, 0), (1359217152, 0), (1662325249, 0), (1380609, 0), (1175192064, 0), (1632928256, 0), (1376513, 0), (1343745, 0), (1376797184, 0), (1628770817, 0), (1065217, 0), (839647744, 0), (1645548033, 0), (528641, 0), (1134852, 0), (1174671873, 0), (642793984, 0), (540932, 0), (273433089, 0), (1108361732, 0), (1107837444, 0), (554172930, 0), (1662325248, 0), (1360129, 0), (1443107329, 0), (1410351616, 0), (786688, 0), (1628770816, 0), (1327360, 0), (1410630144, 0), (273695233, 0), (524550, 0), (1174667776, 0)]
  | 2 => [(1645548032, 0), (1611993600, 0), (542130689, 0), (1380612, 0), (1343744, 0), (8, 0), (1615888900, 0), (1611678208, 0), (1174934017, 0), (100753920, 0), (1065216, 0), (1097985, 0), (24832, 0), (41217, 0), (57600, 0), (90368, 0), (819456, 0), (1376512, 0), (41216, 0), (803072, 0), (1327361, 0), (90369, 0), (1097984, 0), (24833, 0), (73984, 0), (57601, 0), (1360128, 0), (819457, 0), (73985, 0), (1380608, 0), (1081601, 0), (524547, 0), (803073, 0), (1081600, 0)]
  | _ => []
def S127_CM : Nat → Nat
  | 4 => 8
  | 5 => 81
  | 6 => 191
  | 7 => 209
  | 8 => 22
  | _ => 1
def S127_cpT_L4 : Nat → List Nat
  | 0 => [32419884367879, 15760698114051, 31304044838918, 9702012354561, 22911682543620, 26090590765056, 27945563258885, 29832032681986, 3276788137985, 9636697538561, 30204946219011, 668693102592, 12214718824450, 2680883642368]
  | _ => []
def S127_cpT_L5 : Nat → List Nat
  | 0 => [1258079453193, 836423188492, 854425075744, 186721107975, 3242953998339, 967450165257, 1709451706371, 1982517805056, 3083004739584, 1187179003939, 770188705792, 2023591051272, 2144707543084, 2345006596105, 184109957131, 1539686662160, 1946912620573, 1843498254376, 854756425737, 2667520524338, 2856979267598, 1923852140554, 3333966462977, 1991973339154, 606563598339, 714771791881, 3251310886966, 3266600501303, 2657990213646, 667099398172, 1429393047561, 2650744356890, 2787339927560, 2863384821769, 2901721874473, 2832627793972, 813953318943, 2522992148488, 2023410630699, 1250236694536, 1306477920264, 3008093683720, 2866923896885, 578518646809, 1734383697920, 2987786043400, 1909455257608, 2203638300719, 1692934930471, 2188846170158, 1816835653664, 3185784979472, 1255390773256, 2493246144560, 2218231660553, 1671871528979, 2331656519698, 3266138865664, 1795421831203, 2522631634993, 549665505303, 1712767172617, 1945542459434, 2309736824840]
  | 1 => [3085832355858, 253739335694, 2670752563209, 161739440137, 393692971024, 691684114461, 1544256094216, 1713649614856, 1016321867810, 2100898758672, 2214431686664, 3450523746313, 3017073950727, 1415491813413, 2797427884083, 832396197912, 1201217339399, 1781717008392, 2181252644864, 2429728194594, 2669675675656, 277097676816, 469678489620, 1444877303817, 2151571128365, 3127986356226, 3319145431062, 1408100073485, 2650882179091, 686615822337, 2874697449473, 2898016534540, 14240710656, 441367986184, 250193182733, 459369873427, 1408137429028, 2605898596370, 268195069967, 916972765192, 1116050489377, 3132991668240, 589150945306, 745423044616, 1668402315280, 2059591483400, 2342749601810, 907612782616, 3364119052297, 200211496972, 539014856726, 1851417427987, 739152429063, 2620112502802, 1601849327651, 3019768135689, 183870488586, 381761421329, 493391183893, 920244846625, 1933118537728, 3026063196169, 2492485468160, 974705262601]
  | 2 => [2033155964931, 438481715218, 2312733851667, 3294791139337, 1592479907856, 1752271945736, 13141934088, 2026894524425, 505255559176, 2342965608464, 2581355298844, 577689944082, 1483326357542, 2043072938003, 658631753755, 1939311231017, 3445083602953, 742878150672, 763365818398, 1847942709264, 411922923528, 794238189592, 2246413778953, 569194774552, 1666148859937, 2176772145182, 806024380424, 3079321550857, 507593687056, 2082323955720, 131479502855, 2624572817424]
  | _ => []
def S127_cpT_L6 : Nat → List Nat
  | 0 => [65785561096, 306926649352, 123999813695, 690949586953, 228054401086, 319413813256, 370792136728, 398923923474, 522878844959, 740783161407, 120005787716, 440105041988, 238540161105, 269738639444, 827949776912, 1078055272456, 42933420092, 1020978462785, 1117154050113, 1434834829444, 323456598025, 922679509118, 238356398089, 208143319047, 328847196250, 458182754407, 649478602768, 951047815182, 1277414015097, 1406749573258, 608906182664, 1045858353168, 217557827663, 300761940054, 621393346568, 78922842121, 536594874475, 1227218288648, 1290236067849, 1406007509090, 1457385832581, 568993054729, 904205303824, 1062293602369, 920359338053, 983173038211, 1069797474328, 940620120139, 197987729473, 720328261648, 874474700816, 278895460359, 379365294132, 675512975369, 875801346111, 1295224602723, 618546659335, 869414731899, 80236576830, 631033823240, 39664156731, 92727672897, 457290153993, 613406146635]
  | 1 => [702885658631, 52151320628, 702482808902, 709418876993, 972383977475, 91671953472, 508663234569, 611271245824, 62976884754, 891324596289, 508725559305, 168352153673, 416927383560, 1284864933897, 148823539720, 278159097864, 352340213853, 673333641329, 161310703625, 380399648821, 120738283544, 487340834922, 273446142037, 763988148340, 460549587048, 748999868425, 131181838352, 343033970780, 1125367152648, 81650843711, 162079047752, 513317011521, 591579054089, 880576823305, 958382932097, 751597977678, 1468925149303, 569571606536, 774505889909, 928652329087, 921133318153, 1256152432773, 464014344245, 444928622644, 823681875982, 1370270793865, 201014706184, 286258233358, 1054555504664, 86639443976, 470998319172, 688670048265, 1372128739337, 43593891848, 172929449992, 1208958058505, 1383767670802, 1429868642307, 757089370133, 759439884297, 818341937272, 925773660169, 500003766281, 272020668488]
  | 2 => [532274348046, 1086743511146, 998698516498, 1032468955201, 1307802992760, 379589230690, 100916789315, 545736753260, 603031076925, 1302656581719, 449124827236, 621204799548, 913792434233, 914044551212, 638126915593, 926279598138, 885707178109, 110008664129, 411033141297, 373244756033, 229963006032, 562475827216, 623749234799, 694158884873, 4315414584, 625826660464, 942786281600, 1398234808344, 252106571818, 656870932498, 812563365904, 1356547948680, 466265047054, 529923702808, 832933462025, 962269020169, 1058507390990, 302010073096, 1417744613496, 389470552093, 449640792165, 839752876041, 178414157824, 612653072436, 1456117317639, 486960201773, 175122350089, 313524355134, 132569432080, 272951935035, 470460989496, 947292274697, 91997011976, 577892712467, 675645620285, 906719854613, 1161526247438, 47812706337, 156103540781, 285439098932, 334808744027, 365516619871, 420936286307, 741567692816]
  | 3 => [808562786423, 104484175880, 919207018505, 1048527503460, 180696186889, 1418334371849, 1425915772935, 361075376222, 956897886217, 1234457329673, 1388603768848, 488040235009, 1268494958676, 1361238556753, 499539640395, 418725756937, 459954978834, 51800375357, 133344329752, 508437987335, 1012932542528, 1298450939918, 172325666891, 270586413074, 629993504821, 866740994170, 1104805167118, 613703548935, 701090562062, 1278293377032, 1221378572295, 1237720956936, 837457739796, 122208059461, 1120872562696, 1069863665720, 1390495072272, 315899838473, 990142660740, 954975584272, 566949969929, 671989891088, 986148634756, 186747060300, 281485049865, 832721846393, 870205751420, 1042285723701, 1180280029264, 240912629784, 455567605862, 1320686125121, 158661804103, 253399793673, 789191524470, 868503846919, 231367442441, 360703000585, 1416812822536, 573862576237, 668943384690, 751655452681, 1359666806908, 1360471982096]
  | 4 => [203282186249, 239939747850, 675926376513, 427496177693, 816329523295, 821253046338, 926279860248, 67681255442, 656282812529, 1245316907017, 1330839486493, 365667287064, 1351327875081, 1007863463954, 713089155080, 293271699457, 668072804361, 704392200199, 1203135447130, 1332471005287, 930412429328, 889840009224, 1175050190934, 786149736524, 1391373975604, 1430317105211, 1469608427644, 211907248144, 902327173128, 1274596687978, 664516886590, 892893462538, 116904689672, 485844058175, 1363724599408, 356531240976, 1316208836665, 1265472438286, 156347990025, 367998271584, 239854092370, 1382055673915, 839032766465, 1022241538058, 996336336963, 1090695462921, 1299718012937, 189527097421, 1472883982352, 327431422039, 1261571932168, 1322185916430, 1326692433929, 1432311562324, 968251080834, 1345978826768, 1444798726168, 124211363910, 1169271619593, 1387617321023, 1277548363910, 1137298243668, 1235786596366, 606126080008]
  | 5 => [486950240337, 199167574094, 525868138504, 618613243913, 1172736376841, 1210979188855, 1302071934985, 870361006098, 1039381364745, 1434246840328, 171082317898, 297062039615, 1002744381521, 1349086740525, 355495837765, 681363898483, 138644226112, 459275632656, 605030645870, 616147714057, 328535769177, 653732151305, 1406573936654, 1410693070857, 324573659144, 503765205094, 718048722960, 785573937217, 18372821049, 463192784978, 518279069704, 788929773645, 100072161346, 368314417249, 30859984954, 168023687184, 475679948905, 538568097801, 369061593142, 328489173080, 679808925712, 1315749560455, 261025562707, 86445391886, 136775139344, 381611409424, 1014739959822, 1004773113864, 112658743317, 462426800193, 500896432136, 607527043081, 386406088728, 412150464601, 1146308919368, 1241046908944, 409417482249, 1253740642313, 798570250318, 347499003920]
  | _ => []
def S127_cpT_L7 : Nat → List Nat
  | 0 => [492745588838, 742411796545, 1320846950532, 496816029817, 1029611716761, 1253867323437, 160344440916, 332409143305, 720905961537, 1082915422329, 759924588662, 1093625249913, 1177692405769, 23900520588, 570515259401, 1287169638482, 473852542983, 1305309675595, 471387996184, 1138008653907, 1138391253008, 225888108609, 416874365070, 311157784585, 542377640081, 1118669176915, 806677774345, 972015927310, 1033856876558, 322268823698, 696654889023, 892047589532, 1267870466169, 1296068640786, 481157644309, 1063435501584, 1084700753929, 183532191884, 388340908112, 732266168334, 111297757286, 1253409685518, 64963281028, 375180951561, 595435978761, 601829408910, 398185201744, 214773792831, 332142280858, 643513057364, 1143490150462, 210347360265, 475562246158, 557410025486, 290673524781, 655576989852, 1276471607305, 931835347005, 154798718990, 207980003403, 313085395077, 557830963221, 1305366626349, 962327740574]
  | 1 => [464265281688, 305973559361, 1148987506753, 1261261684781, 1201112023178, 711524941926, 1211821850762, 1229482950665, 970372087832, 58354499593, 333002833965, 1155204972558, 1248583155817, 11637358731, 528942563373, 1287252869127, 140448301203, 790963355672, 834841346072, 731910045705, 940485247108, 1031255031870, 611006677016, 800865189940, 863954010244, 865050361988, 262924861505, 844614533252, 221031301252, 915424346121, 622527053848, 626565775462, 731060961322, 1131133010074, 1312606322796, 767195545685, 865233731602, 1237171437650, 1305889603664, 321109033022, 438892494862, 329989488724, 873900867593, 217149669441, 761709658177, 764064956461, 994528198672, 15834284140, 297090154649, 1029569577092, 95071109265, 214537273386, 247199498373, 1256812445776, 1263256010904, 408870125620, 1059292774416, 1078264266813, 676027564046, 1145833586749, 231922860165, 1175758372909, 825732825153, 1266576654416]
  | 2 => [1316954046473, 854994845741, 750297940033, 418488188946, 472893292613, 667498643470, 675812409500, 1307538554894, 397458407483, 740050731022, 1287102726290, 451199434761, 470961815685, 494291386500, 1214133370925, 242600509449, 518793855060, 664615845902, 174240956425, 907827675276, 5923274768, 1032089239707, 199518781542, 994219458661, 1132608552969, 492278775869, 1333536161953, 10935664661, 369207148609, 71307952230, 515222601742, 560786702344, 1083917533286, 467079135337, 1218583789633, 1310093082729, 439787716622, 101648236624, 607918555145, 37801820301, 378074628105, 457006317575, 1164252217445, 1323887099949, 1263014248513, 1307508670585, 1324130828312, 531102302316, 1143389814868, 455667417170, 882701303860, 1294371389447, 104601485444, 796622192761, 887391977517, 604306931856, 720090955897, 10669981759, 484194254999, 721187307641, 193250328585, 663715250192, 700751478905, 285019668488]
  | 3 => [1297989894153, 85631303785, 356747837542, 39296827530, 54049898638, 732741042278, 1191080427676, 347937636470, 755844710483, 997639913604, 177245978669, 704729251972, 885706522745, 149654470764, 578343075992, 74219585618, 1072781525057, 152339873941, 610878816265, 719941992560, 1326201307145, 954609827996, 228493361161, 987099430926, 553069838477, 523635589141, 685858488425, 146210226256, 763298119832, 32688046089, 66582872082, 350428332153, 36203200526, 549671403581, 577573879873, 1111230578753, 71932248129, 613577851019, 914946195521, 1261586415681, 762271301646, 923684438081, 461028589613, 1005588578356, 749881655404, 838287556746, 999462273175, 806621544464, 1304169218200, 32611369092, 96711213065, 221694001161, 416923648045, 674446770258, 818948079754, 547474112592, 600899321961, 1023617073166, 482595635214, 1325609582657, 143279521940, 309348663327, 618214719549, 1020708061229]
  | 4 => [1100427755680, 407160750145, 497506648073, 1021213671526, 1069611745349, 1250174697537, 125287530642, 313143263316, 386724921484, 1324247744614, 994176860219, 378290962534, 823425957970, 1127159496749, 481790066820, 592171761678, 654249164902, 1100587991085, 181423505473, 261284364302, 303199879248, 664922488940, 567626629185, 41241935881, 185849479233, 589487603794, 165413650517, 185795543190, 176123478101, 667607892117, 525442023485, 571679965324, 346844364949, 36906926143, 257572274251, 345397002342, 1086537203721, 336824172553, 603396309006, 826584465554, 1335989895301, 560866197625, 54870540431, 350368694357, 957441900553, 504563171342, 715076927512, 795895922753, 1061430689834, 535120248856, 725445705744, 924278259858, 239825584271, 527831007241, 708591157323, 932060069953, 1069474840590, 66281275400, 633441746953, 975748595871, 1007840264294, 1116010053792, 283251900430, 484924719202]
  | 5 => [611296542785, 641788477503, 615703248905, 727557734518, 407104323593, 431339864129, 981244968968, 984786272406, 599143415822, 775981367440, 1148222308484, 1196593053798, 257629225005, 254103060545, 523708530753, 620102287515, 56527421584, 304207429639, 750920466441, 679726415886, 1226778411140, 495363031105, 729644335169, 1040671244333, 1237488238724, 88098275440, 604291530766, 840238366736, 419928145985, 514487943291, 1316660445296, 117629190168, 1149359423573, 143471476868, 307441827925, 334531264650, 1070632861797, 1274249543782, 951026384976, 1130019946581, 688227745939, 992743063617, 1155033858150, 667455848513, 330525245485, 40495218790, 257183645710, 337927012473, 625020633102, 60838117421, 312444190765, 768810745988, 1038816313487, 514343633049, 1343354962041, 154062815315, 718052786319, 164772642899, 80953540671, 665117130885, 1222317178981, 140447776900, 755300040766, 787376046087]
  | 6 => [1081525665813, 750977417225, 192961118217, 459533254677, 680263090190, 215518609560, 434536513598, 448980058128, 642850554001, 1139655573565, 701693952014, 339017859155, 673593425929, 2007826446, 352829898761, 476865822729, 599063527545, 645300879507, 856133140637, 1223619969087, 1304621416500, 846192115777, 775608664127, 934826344456, 263241269257, 1298581291113, 754869665800, 1004359254137, 208044032151, 456123613322, 747949195282, 926775115790]
  | _ => []
def S127_cpT_L8 : Nat → List Nat
  | 0 => [9867203641407, 10524032303165, 10183492239421, 12079748939841, 737021001793, 8500831911999, 897059913793, 7303573143613, 8975814688831, 6192383655981, 972466749501, 2736698032142, 10247106592831, 12578882584639, 1076543815743, 4613439291453, 8943506751549, 9806929068093, 4419298918461, 8151599480893, 12471049781311, 2347835719743, 3061553823758, 9499586199613, 3356500885567, 8624363077697, 3090388877373, 4991699583037, 5330070667325, 2127726051342, 2610828148799, 3875533684801, 4603023917117, 6692677484607, 10660365729806, 11085206454335, 6176371834941, 12240313778221, 2333157228558, 8049856086077, 523558125613, 1091229057085, 3154947735615]
  | _ => []
def S127_cpT : Nat → Nat → List Nat
  | 4 => S127_cpT_L4
  | 5 => S127_cpT_L5
  | 6 => S127_cpT_L6
  | 7 => S127_cpT_L7
  | 8 => S127_cpT_L8
  | _ => fun _ => []
def S127_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 8, 11, 12, 13, 14, 14]
  | _ => []
def S127_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 5, 5, 5, 9, 10, 14, 15, 17, 18, 18, 21, 23, 24, 28, 29, 35, 36, 38, 39, 41, 42, 42, 43, 46, 48, 50, 52, 54, 55, 58, 60, 65, 67, 68, 68, 70, 72, 76, 77, 79, 84, 85, 91, 93, 96, 97, 98, 102, 105, 106, 109, 111, 112, 113, 113, 116, 116, 118, 120, 123]
  | 1 => [126, 127, 128, 129, 132, 134, 136, 139, 142, 145, 148, 150, 151, 154, 155, 156, 158, 160]
  | _ => []
def S127_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 4, 10, 12, 16, 16, 17, 20, 22, 23, 30, 32, 32, 35, 35, 37, 37, 41, 42, 44, 47, 48, 51, 56, 58, 58, 60, 65, 65, 69, 70, 72, 74, 75, 78, 78, 82, 82, 84, 85, 86, 86, 88, 90, 93, 96, 99, 100, 101, 104, 105, 106, 107, 110, 111, 113, 117, 122, 122, 125, 126, 127, 127]
  | 1 => [130, 133, 133, 134, 134, 138, 142, 142, 144, 145, 147, 148, 148, 151, 152, 156, 160, 165, 165, 167, 170, 172, 173, 174, 176, 180, 185, 193, 195, 196, 196, 198, 199, 199, 203, 206, 206, 207, 209, 209, 211, 212, 214, 219, 222, 224, 225, 227, 229, 231, 232, 235, 241, 244, 244, 248, 251, 256, 256, 258, 258, 259, 259, 259]
  | 2 => [263, 265, 266, 267, 269, 270, 271, 276, 276, 277, 279, 283, 286, 288, 288, 290, 290, 291, 293, 294, 296, 296, 297, 298, 300, 303, 305, 310, 311, 313, 315, 315, 315, 315, 316, 317, 319, 320, 321, 327, 327, 330, 333, 334, 336, 340, 344, 344, 348, 352, 354, 358, 358, 359, 362, 363, 367, 368, 372, 372, 376, 378, 379, 380]
  | _ => []
def S127_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 6, 8, 10, 13, 14, 16, 18, 21, 23, 26, 29, 31, 34, 35, 37, 40, 42, 44, 46, 46, 47, 49, 50, 51, 54, 57, 58, 62, 63, 64, 65, 68, 68, 69, 72, 73, 75, 75, 77, 80, 83, 86, 89, 90, 92, 94, 99, 99, 103, 103, 104, 105, 107, 111, 114, 119, 121, 122, 124, 126, 126, 129]
  | 1 => [130, 131, 135, 136, 139, 143, 146, 148, 150, 153, 155, 156, 157, 161, 164, 165, 167, 169, 169, 172, 175, 175, 176, 177, 180, 183, 185, 188, 191, 192, 193, 195, 199, 202, 204, 204, 204, 204, 205, 206, 207, 209, 209, 210, 213, 214, 216, 217, 218, 219, 221, 224, 227, 228, 232, 234, 236, 239, 241, 247, 247, 250, 252, 257]
  | 2 => [262, 266, 267, 270, 274, 278, 279, 282, 284, 286, 286, 288, 289, 291, 293, 297, 298, 299, 300, 301, 301, 301, 301, 302, 305, 305, 308, 313, 314, 318, 322, 324, 327, 328, 332, 333, 336, 336, 339, 341, 345, 348, 351, 353, 358, 360, 360, 363, 364, 365, 369, 369, 373, 374, 375, 377, 378, 380, 381, 385, 386, 389, 393, 394]
  | 3 => [395, 396, 396, 396, 396, 397, 397, 398, 399, 403, 405, 405, 406, 408, 410, 411, 412, 416]
  | _ => []
def S127_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 6, 9, 9, 10, 14, 18, 19, 21, 22, 23, 24, 24, 26, 26, 29, 36, 38, 40, 43]
  | _ => []
def S127_cbT : Nat → Nat → List Nat
  | 4 => S127_cbT_L4
  | 5 => S127_cbT_L5
  | 6 => S127_cbT_L6
  | 7 => S127_cbT_L7
  | 8 => S127_cbT_L8
  | _ => fun _ => []
def S127_cbAt (s b : Nat) : Nat := (S127_cbT s (b / 64)).getD (b % 64) 0
def S127_cpAt (s i : Nat) : Nat := (S127_cpT s (i / 64)).getD (i % 64) 0
def S127_cvAt (k : Nat) : Nat :=
  let e := (S127_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def S127_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d1_0 roots_d1_0 8 s ws hint
  | 1 => checkCutEntry dom_d2_2 roots_d2_2 8 s ws hint
  | 2 => checkCutEntry dom_d5_4 roots_d5_4 6 s ws hint
  | 3 => checkCutEntry dom_d13_12 roots_d13_12 5 s ws hint
  | 4 => checkCutEntry dom_d16_16 roots_d16_16 7 s ws hint
  | 5 => checkCutEntry dom_d56_48 roots_d56_48 4 s ws hint
  | 6 => checkCutEntry dom_d5_5 roots_d5_5 6 s ws hint
  | 7 => checkCutEntry dom_d7_6 roots_d7_6 5 s ws hint
  | 8 => checkCutEntry dom_d2_0 roots_d2_0 6 s ws hint
  | 9 => checkCutEntry dom_d66_64 roots_d66_64 5 s ws hint
  | 10 => checkCutEntry dom_d6_0 roots_d6_0 5 s ws hint
  | 11 => checkCutEntry dom_d70_64 roots_d70_64 4 s ws hint
  | 12 => checkCutEntry dom_d19_19 roots_d19_19 4 s ws hint
  | 13 => checkCutEntry dom_d42_34 roots_d42_34 4 s ws hint
  | _ => false
def S127_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (S127_cpAt s) (fun k => S127_checkCutByIdx s ws (S127_cvAt k)) (h1 / S127_CM s) 12
    (S127_cbAt s (h1 % S127_CM s)) (S127_cbAt s (h1 % S127_CM s + 1))
def S127_cutHit (s : Nat) (ws : List Nat) : Bool := S127_cutHitH s (hk 0 ws) ws
theorem S127_cutHitH_sound {u ys} (h : S127_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 S127_goalM u ys := by
  unfold S127_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : S127_checkCutByIdx u ys (S127_cvAt k) = true := hk1
  unfold S127_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d1_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_4 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_12 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d16_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d56_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_6 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d2_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d42_34 _ hc
  · contradiction
theorem S127_cutHit_sound {u ys} (h : S127_cutHit u ys = true) : ¬ RunD dom_127 S127_goalM u ys := S127_cutHitH_sound h
def S127_symsG : List (List (Nat × Nat)) := []
theorem S127_symsG_ok : S127_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms S127_goalM == S127_goalM)) = true := by decide +kernel
def S127_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def S127_xsG : List Nat := []
def S127_oriP (cz : List Nat) : List Nat := pickMin 0 cz S127_symsG cz (hk 0 cz)
def S127_oriC (zs : List Nat) : List Nat := capply dom_127 S127_goalM (csel (ckeys S127_xsG S127_goalM zs) S127_netG) zs
def S127_ori (zs : List Nat) : List Nat := S127_oriP (S127_oriC zs)
theorem S127_ori_ok {u ys} (h : RunD dom_127 S127_goalM u ys) : RunD dom_127 S127_goalM u (S127_ori ys) :=
  pickMin_runD 0 (S127_oriC ys) (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h) S127_symsG (S127_oriC ys) (hk 0 (S127_oriC ys)) S127_symsG_ok (capply_runD (csel (ckeys S127_xsG S127_goalM ys) S127_netG) ys h)
def S127_Z (s : Nat) := bar dom_127 S127_goalM S127_pairsG S127_r1sG S127_r2sG S127_mpG S127_SD S127_SS S127_NN S127_htAt S127_idxH S127_ori 0 S127_pool6G S127_cutHitH s
theorem S127_z0 : ∀ i, 0 ≤ i → i < 0 → S127_Z 0 i = true := by omega
theorem S127_z1 : ∀ i, 0 ≤ i → i < 0 → S127_Z 1 i = true := by omega
theorem S127_z2 : ∀ i, 0 ≤ i → i < 0 → S127_Z 2 i = true := by omega
theorem S127_z3 : ∀ i, 0 ≤ i → i < 0 → S127_Z 3 i = true := by omega
theorem S127_z4_0 : span (S127_Z 4) 4 0 = true := by decide +kernel
theorem S127_z4_1 : span (S127_Z 4) 2 4 = true := by decide +kernel
theorem S127_z4 : ∀ i, 0 ≤ i → i < 6 → S127_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok S127_z4_0 i (by omega) (by omega) else span_ok S127_z4_1 i (by omega) (by omega))
theorem S127_z5_0 : span (S127_Z 5) 4 0 = true := by decide +kernel
theorem S127_z5_1 : span (S127_Z 5) 4 4 = true := by decide +kernel
theorem S127_z5_2 : span (S127_Z 5) 4 8 = true := by decide +kernel
theorem S127_z5_3 : span (S127_Z 5) 4 12 = true := by decide +kernel
theorem S127_z5_4 : span (S127_Z 5) 4 16 = true := by decide +kernel
theorem S127_z5_5 : span (S127_Z 5) 4 20 = true := by decide +kernel
theorem S127_z5_6 : span (S127_Z 5) 2 24 = true := by decide +kernel
theorem S127_z5 : ∀ i, 0 ≤ i → i < 26 → S127_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z5_1 i (by omega) (by omega) else span_ok S127_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok S127_z5_3 i (by omega) (by omega) else span_ok S127_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok S127_z5_5 i (by omega) (by omega) else span_ok S127_z5_6 i (by omega) (by omega))))
theorem S127_z6_0 : span (S127_Z 6) 4 0 = true := by decide +kernel
theorem S127_z6_1 : span (S127_Z 6) 4 4 = true := by decide +kernel
theorem S127_z6_2 : span (S127_Z 6) 4 8 = true := by decide +kernel
theorem S127_z6_3 : span (S127_Z 6) 4 12 = true := by decide +kernel
theorem S127_z6_4 : span (S127_Z 6) 4 16 = true := by decide +kernel
theorem S127_z6_5 : span (S127_Z 6) 4 20 = true := by decide +kernel
theorem S127_z6_6 : span (S127_Z 6) 4 24 = true := by decide +kernel
theorem S127_z6_7 : span (S127_Z 6) 4 28 = true := by decide +kernel
theorem S127_z6_8 : span (S127_Z 6) 4 32 = true := by decide +kernel
theorem S127_z6_9 : span (S127_Z 6) 4 36 = true := by decide +kernel
theorem S127_z6_10 : span (S127_Z 6) 4 40 = true := by decide +kernel
theorem S127_z6_11 : span (S127_Z 6) 4 44 = true := by decide +kernel
theorem S127_z6_12 : span (S127_Z 6) 4 48 = true := by decide +kernel
theorem S127_z6_13 : span (S127_Z 6) 4 52 = true := by decide +kernel
theorem S127_z6_14 : span (S127_Z 6) 1 56 = true := by decide +kernel
theorem S127_z6 : ∀ i, 0 ≤ i → i < 57 → S127_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 28 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok S127_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok S127_z6_1 i (by omega) (by omega) else span_ok S127_z6_2 i (by omega) (by omega))) else (if h2 : i < 20 then (if h3 : i < 16 then span_ok S127_z6_3 i (by omega) (by omega) else span_ok S127_z6_4 i (by omega) (by omega)) else (if h3 : i < 24 then span_ok S127_z6_5 i (by omega) (by omega) else span_ok S127_z6_6 i (by omega) (by omega)))) else (if h1 : i < 44 then (if h2 : i < 36 then (if h3 : i < 32 then span_ok S127_z6_7 i (by omega) (by omega) else span_ok S127_z6_8 i (by omega) (by omega)) else (if h3 : i < 40 then span_ok S127_z6_9 i (by omega) (by omega) else span_ok S127_z6_10 i (by omega) (by omega))) else (if h2 : i < 52 then (if h3 : i < 48 then span_ok S127_z6_11 i (by omega) (by omega) else span_ok S127_z6_12 i (by omega) (by omega)) else (if h3 : i < 56 then span_ok S127_z6_13 i (by omega) (by omega) else span_ok S127_z6_14 i (by omega) (by omega)))))
theorem S127_z7_0 : span (S127_Z 7) 4 0 = true := by decide +kernel
theorem S127_z7_1 : span (S127_Z 7) 4 4 = true := by decide +kernel
theorem S127_z7_2 : span (S127_Z 7) 4 8 = true := by decide +kernel
theorem S127_z7_3 : span (S127_Z 7) 4 12 = true := by decide +kernel
theorem S127_z7_4 : span (S127_Z 7) 4 16 = true := by decide +kernel
theorem S127_z7_5 : span (S127_Z 7) 4 20 = true := by decide +kernel
theorem S127_z7_6 : span (S127_Z 7) 4 24 = true := by decide +kernel
theorem S127_z7_7 : span (S127_Z 7) 4 28 = true := by decide +kernel
theorem S127_z7_8 : span (S127_Z 7) 4 32 = true := by decide +kernel
theorem S127_z7_9 : span (S127_Z 7) 4 36 = true := by decide +kernel
theorem S127_z7_10 : span (S127_Z 7) 4 40 = true := by decide +kernel
theorem S127_z7_11 : span (S127_Z 7) 4 44 = true := by decide +kernel
theorem S127_z7_12 : span (S127_Z 7) 4 48 = true := by decide +kernel
theorem S127_z7_13 : span (S127_Z 7) 4 52 = true := by decide +kernel
theorem S127_z7_14 : span (S127_Z 7) 4 56 = true := by decide +kernel
theorem S127_z7_15 : span (S127_Z 7) 4 60 = true := by decide +kernel
theorem S127_z7_16 : span (S127_Z 7) 4 64 = true := by decide +kernel
theorem S127_z7_17 : span (S127_Z 7) 4 68 = true := by decide +kernel
theorem S127_z7_18 : span (S127_Z 7) 4 72 = true := by decide +kernel
theorem S127_z7_19 : span (S127_Z 7) 4 76 = true := by decide +kernel
theorem S127_z7_20 : span (S127_Z 7) 4 80 = true := by decide +kernel
theorem S127_z7_21 : span (S127_Z 7) 4 84 = true := by decide +kernel
theorem S127_z7_22 : span (S127_Z 7) 4 88 = true := by decide +kernel
theorem S127_z7_23 : span (S127_Z 7) 4 92 = true := by decide +kernel
theorem S127_z7_24 : span (S127_Z 7) 4 96 = true := by decide +kernel
theorem S127_z7_25 : span (S127_Z 7) 4 100 = true := by decide +kernel
theorem S127_z7_26 : span (S127_Z 7) 4 104 = true := by decide +kernel
theorem S127_z7_27 : span (S127_Z 7) 3 108 = true := by decide +kernel
theorem S127_z7 : ∀ i, 0 ≤ i → i < 111 → S127_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok S127_z7_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok S127_z7_1 i (by omega) (by omega) else span_ok S127_z7_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok S127_z7_3 i (by omega) (by omega) else span_ok S127_z7_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok S127_z7_5 i (by omega) (by omega) else span_ok S127_z7_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok S127_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok S127_z7_8 i (by omega) (by omega) else span_ok S127_z7_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok S127_z7_10 i (by omega) (by omega) else span_ok S127_z7_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok S127_z7_12 i (by omega) (by omega) else span_ok S127_z7_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok S127_z7_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok S127_z7_15 i (by omega) (by omega) else span_ok S127_z7_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok S127_z7_17 i (by omega) (by omega) else span_ok S127_z7_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok S127_z7_19 i (by omega) (by omega) else span_ok S127_z7_20 i (by omega) (by omega)))) else (if h2 : i < 96 then (if h3 : i < 88 then span_ok S127_z7_21 i (by omega) (by omega) else (if h4 : i < 92 then span_ok S127_z7_22 i (by omega) (by omega) else span_ok S127_z7_23 i (by omega) (by omega))) else (if h3 : i < 104 then (if h4 : i < 100 then span_ok S127_z7_24 i (by omega) (by omega) else span_ok S127_z7_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok S127_z7_26 i (by omega) (by omega) else span_ok S127_z7_27 i (by omega) (by omega))))))
theorem S127_z8_0 : span (S127_Z 8) 4 0 = true := by decide +kernel
theorem S127_z8_1 : span (S127_Z 8) 4 4 = true := by decide +kernel
theorem S127_z8_2 : span (S127_Z 8) 4 8 = true := by decide +kernel
theorem S127_z8_3 : span (S127_Z 8) 4 12 = true := by decide +kernel
theorem S127_z8_4 : span (S127_Z 8) 4 16 = true := by decide +kernel
theorem S127_z8_5 : span (S127_Z 8) 4 20 = true := by decide +kernel
theorem S127_z8 : ∀ i, 0 ≤ i → i < 24 → S127_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok S127_z8_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok S127_z8_1 i (by omega) (by omega) else span_ok S127_z8_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok S127_z8_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok S127_z8_4 i (by omega) (by omega) else span_ok S127_z8_5 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_z9 : ∀ i, 0 ≤ i → i < 1 → S127_Z 9 i = true :=
  span_ok (by decide +kernel : span (S127_Z 9) 1 0 = true)
theorem S127_checked (s : Nat) (hs : s ≤ 9) : ∀ i < S127_NN s, S127_Z s i = true := by
  interval_cases s
  · exact fun i hi => S127_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S127_z9 i (Nat.zero_le i) hi
def S127_RootG (s : Nat) : Bool :=
  scr dom_127 S127_goalM s S127_pool6G S127_xsM || S127_cutHit s (S127_ori S127_xsM) || found S127_SS S127_NN S127_idx s (S127_ori S127_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S127_rootChecked : span S127_RootG 4 6 = true := by decide +kernel
theorem S127_proper_failG : ∀ zs ∈ S127_xsM.sublists, zs ≠ S127_xsM → unorientedCov S127_pairsG zs = false := by decide +kernel
theorem S127_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_127 S127_goalM s S127_xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok S127_rootChecked s hmin (by omega)
  unfold S127_RootG at hr
  rw [scr_no S127_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S127_cutHit_sound hcut (S127_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S127_SD_eq (by decide +kernel) S127_ori_ok S127_cutHitH_sound S127_checked s hs _ hf.1 (Run.perm hf.2 (S127_ori_ok h))
theorem S127_noCircuit : Lower dom_127 roots_127 goalT 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goalT := by
    have h0 : isConstB dom_127 goalT = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S127_xsM ∧ ws.Perm zs := by
    refine ⟨S127_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S127_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S127_xsM
  · subst heq; exact S127_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S127_pairsG (by decide +kernel) hrun'
    have hbad := S127_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
theorem low_127 : Lower dom_127 roots_127 goalT 10 := S127_noCircuit

def pt7 (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val
theorem roots_127_bits : ∀ r : Fin 128, roots_127.map (·.testBit r.val) = List.ofFn (pt7 r.val) := by decide +kernel
theorem dom_127_lt : ∀ r : Fin 128, dom_127.testBit r.val = true := by decide +kernel
theorem lower_to_circuitN (f : (Fin 7 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 128, T.testBit r.val = f (pt7 r.val))
    (hncT : ¬ IsConst dom_127 T)
    (hlow : Lower dom_127 roots_127 T lb) :
    ∀ t : ℕ, HasCircuitSize 7 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = T &&& dom_127 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 128
    · rw [dom_127_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [roots_127_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt7 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : dom_127.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have hrw : dom_127 < 2 ^ 128 := by decide
        exact lt_of_lt_of_le hrw (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = T &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

theorem hTN : ∀ r : Fin 128, goalT.testBit r.val = fn (pt7 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 10 ≤ t :=
  lower_to_circuitN fn goalT 10 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100122__k10_aux

theorem PEqualNP.Outside.V_meta_100122__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256405040195491757978023164488187904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340256405040195491757978023164488187904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100122__k10_aux.upper, PEqualNP.Outside.V_meta_100122__k10_aux.lower⟩
