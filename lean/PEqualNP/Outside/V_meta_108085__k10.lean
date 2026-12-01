import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108085__k10_aux

def tabT : ℕ := 0xffffffa0ece00000 * 2 ^ 64 + 0x0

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

theorem noCircuit_gen {dom goal cap : Nat} {roots : List Nat} {pairs : List (Nat × Nat)}
    (hd : dom &&& mask256 = dom) (h0 : isConstB dom goal = false)
    (hnd : (roots.map (· &&& dom)).Nodup)
    (hp : pairs.all (fun p => dom.testBit p.1 && dom.testBit p.2 && !(goal &&& dom).testBit p.1 &&
      (goal &&& dom).testBit p.2) = true)
    (hproper : ∀ zs ∈ (roots.map (· &&& dom)).sublists, zs ≠ roots.map (· &&& dom) →
      unorientedCov pairs zs = false)
    (hfull : ∀ s, s ≤ cap → RunD dom (goal &&& dom) s (roots.map (· &&& dom)) → False) :
    Lower dom roots goal (cap + 1) := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd', hws_sub, hrun⟩ := reach_to_run hd hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist (roots.map (· &&& dom)) ∧ ws.Perm zs := by
    refine ⟨(roots.map (· &&& dom)).filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd' (List.Nodup.filter _ hnd)).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = roots.map (· &&& dom)
  · subst heq; exact hfull s (by omega) hrun'
  · have hcov := unorientedCov_ok hd pairs hp hrun'
    have hbad := hproper zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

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

def dom_d75_65 : Nat := (9570295239278626 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_65 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd75_65_pairsG : List (Nat × Nat) := [(69, 85), (69, 101), (81, 85), (81, 113), (97, 101), (97, 113)]
set_option maxRecDepth 100000 in
def Sd75_65_r1sG : List Nat := [69, 69, 81, 81, 97, 97]
set_option maxRecDepth 100000 in
def Sd75_65_r2sG : List Nat := [85, 101, 85, 113, 101, 113]
def Sd75_65_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd75_65_pool6G : List Nat := []
def Sd75_65_xsM : List Nat := roots_d75_65.map (· &&& dom_d75_65)
def Sd75_65_goalM : Nat := goalT &&& dom_d75_65
def Sd75_65_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd75_65_dictT : Nat → List Nat
  | 0 => [(9007336695791648 * 18446744073709551616 + 0), (9570149210390528 * 18446744073709551616 + 0), (9570295237050368 * 18446744073709551616 + 0)]
  | _ => []
def Sd75_65_wireAt (i : Nat) : Nat := (Sd75_65_dictT (i / 64)).getD (i % 64) 0
def Sd75_65_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_65_stT : Nat → Nat → List (List Nat)
  | 2 => Sd75_65_stT_L2
  | 3 => Sd75_65_stT_L3
  | _ => fun _ => []
def Sd75_65_SS (s j : Nat) : List Nat := ((Sd75_65_stT s (j / 64)).getD (j % 64) []).map Sd75_65_wireAt
def Sd75_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd75_65_SS s j).map (fun w => (w, projBit Sd75_65_r1sG w, projBit Sd75_65_r2sG w))
theorem Sd75_65_SD_eq (s j : Nat) :
    Sd75_65_SD s j = (Sd75_65_SS s j).map (fun w => (w, projBit Sd75_65_r1sG w, projBit Sd75_65_r2sG w)) := rfl
def Sd75_65_htAt (s i : Nat) : Nat := hk 0 (Sd75_65_SS s i)
def Sd75_65_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd75_65_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd75_65_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd75_65_btT : Nat → Nat → List Nat
  | 2 => Sd75_65_btT_L2
  | 3 => Sd75_65_btT_L3
  | _ => fun _ => []
def Sd75_65_btAt (s b : Nat) : Nat := (Sd75_65_btT s (b / 64)).getD (b % 64) 0
def Sd75_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd75_65_htAt s) (Sd75_65_NN s) h1 4 (Sd75_65_btAt s (h1 % Sd75_65_BM s))
def Sd75_65_idx (s : Nat) (zs : List Nat) : Nat := Sd75_65_idxH s (hk 0 zs)
def Sd75_65_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd75_65_CM : Nat → Nat
  | _ => 1
def Sd75_65_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_65_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_65_cbAt (s b : Nat) : Nat := (Sd75_65_cbT s (b / 64)).getD (b % 64) 0
def Sd75_65_cpAt (s i : Nat) : Nat := (Sd75_65_cpT s (i / 64)).getD (i % 64) 0
def Sd75_65_cvAt (k : Nat) : Nat :=
  let e := (Sd75_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd75_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd75_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd75_65_cpAt s) (fun k => Sd75_65_checkCutByIdx s ws (Sd75_65_cvAt k)) (h1 / Sd75_65_CM s) 12
    (Sd75_65_cbAt s (h1 % Sd75_65_CM s)) (Sd75_65_cbAt s (h1 % Sd75_65_CM s + 1))
def Sd75_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd75_65_cutHitH s (hk 0 ws) ws
theorem Sd75_65_cutHitH_sound {u ys} (h : Sd75_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d75_65 Sd75_65_goalM u ys := by
  unfold Sd75_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd75_65_checkCutByIdx u ys (Sd75_65_cvAt k) = true := hk1
  unfold Sd75_65_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd75_65_cutHit_sound {u ys} (h : Sd75_65_cutHit u ys = true) : ¬ RunD dom_d75_65 Sd75_65_goalM u ys := Sd75_65_cutHitH_sound h
def Sd75_65_symsG : List (List (Nat × Nat)) := []
theorem Sd75_65_symsG_ok : Sd75_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d75_65 == dom_d75_65) && (applyMoves ms Sd75_65_goalM == Sd75_65_goalM)) = true := by decide +kernel
def Sd75_65_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd75_65_xsG : List Nat := [(9007336695791648 * 18446744073709551616 + 0), (9570149210390528 * 18446744073709551616 + 0), (9570295237050368 * 18446744073709551616 + 0)]
def Sd75_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd75_65_symsG cz (hk 0 cz)
def Sd75_65_oriC (zs : List Nat) : List Nat := capply dom_d75_65 Sd75_65_goalM (csel (ckeys Sd75_65_xsG Sd75_65_goalM zs) Sd75_65_netG) zs
def Sd75_65_ori (zs : List Nat) : List Nat := Sd75_65_oriP (Sd75_65_oriC zs)
theorem Sd75_65_ori_ok {u ys} (h : RunD dom_d75_65 Sd75_65_goalM u ys) : RunD dom_d75_65 Sd75_65_goalM u (Sd75_65_ori ys) :=
  pickMin_runD 0 (Sd75_65_oriC ys) (capply_runD (csel (ckeys Sd75_65_xsG Sd75_65_goalM ys) Sd75_65_netG) ys h) Sd75_65_symsG (Sd75_65_oriC ys) (hk 0 (Sd75_65_oriC ys)) Sd75_65_symsG_ok (capply_runD (csel (ckeys Sd75_65_xsG Sd75_65_goalM ys) Sd75_65_netG) ys h)
def Sd75_65_Z (s : Nat) := bar dom_d75_65 Sd75_65_goalM Sd75_65_pairsG Sd75_65_r1sG Sd75_65_r2sG Sd75_65_mpG Sd75_65_SD Sd75_65_SS Sd75_65_NN Sd75_65_htAt Sd75_65_idxH Sd75_65_ori 0 Sd75_65_pool6G Sd75_65_cutHitH s
theorem Sd75_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd75_65_Z 0 i = true := by omega
theorem Sd75_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd75_65_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_65_z2 : ∀ i, 0 ≤ i → i < 1 → Sd75_65_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd75_65_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_65_z3 : ∀ i, 0 ≤ i → i < 1 → Sd75_65_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd75_65_Z 3) 1 0 = true)
theorem Sd75_65_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd75_65_NN s, Sd75_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd75_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_65_z3 i (Nat.zero_le i) hi
def Sd75_65_RootG (s : Nat) : Bool :=
  scr dom_d75_65 Sd75_65_goalM s Sd75_65_pool6G Sd75_65_xsM || Sd75_65_cutHit s (Sd75_65_ori Sd75_65_xsM) || found Sd75_65_SS Sd75_65_NN Sd75_65_idx s (Sd75_65_ori Sd75_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_65_rootChecked : span Sd75_65_RootG 2 2 = true := by decide +kernel
theorem Sd75_65_proper_failG : ∀ zs ∈ Sd75_65_xsM.sublists, zs ≠ Sd75_65_xsM → unorientedCov Sd75_65_pairsG zs = false := by decide +kernel
theorem Sd75_65_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d75_65 Sd75_65_goalM s Sd75_65_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd75_65_rootChecked s hmin (by omega)
  unfold Sd75_65_RootG at hr
  rw [scr_no Sd75_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd75_65_cutHit_sound hcut (Sd75_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd75_65_SD_eq (by decide +kernel) Sd75_65_ori_ok Sd75_65_cutHitH_sound Sd75_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd75_65_ori_ok h))
theorem Sd75_65_noCircuit : Lower dom_d75_65 roots_d75_65 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd75_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd75_65_proper_failG Sd75_65_noRunFull
theorem low_d75_65 : Lower dom_d75_65 roots_d75_65 goalT 4 := Sd75_65_noCircuit

def dom_d67_65 : Nat := (2459565876494606882 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_65 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_65 : Lower dom_d67_65 roots_d67_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 0), 97, 105)] (by decide +kernel) (by decide +kernel) low_d75_65

def dom_d71_67 : Nat := (578721382704613384 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_67 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd71_67_pairsG : List (Nat × Nat) := [(75, 91), (75, 107), (83, 91), (83, 115), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd71_67_r1sG : List Nat := [75, 75, 83, 83, 99, 99]
set_option maxRecDepth 100000 in
def Sd71_67_r2sG : List Nat := [91, 107, 91, 115, 107, 115]
def Sd71_67_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd71_67_pool6G : List Nat := []
def Sd71_67_xsM : List Nat := roots_d71_67.map (· &&& dom_d71_67)
def Sd71_67_goalM : Nat := goalT &&& dom_d71_67
def Sd71_67_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd71_67_dictT : Nat → List Nat
  | 0 => [(576469548530665472 * 18446744073709551616 + 0), (578712552251850752 * 18446744073709551616 + 0), (578721382569869312 * 18446744073709551616 + 0)]
  | _ => []
def Sd71_67_wireAt (i : Nat) : Nat := (Sd71_67_dictT (i / 64)).getD (i % 64) 0
def Sd71_67_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_67_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd71_67_stT : Nat → Nat → List (List Nat)
  | 2 => Sd71_67_stT_L2
  | 3 => Sd71_67_stT_L3
  | _ => fun _ => []
def Sd71_67_SS (s j : Nat) : List Nat := ((Sd71_67_stT s (j / 64)).getD (j % 64) []).map Sd71_67_wireAt
def Sd71_67_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd71_67_SS s j).map (fun w => (w, projBit Sd71_67_r1sG w, projBit Sd71_67_r2sG w))
theorem Sd71_67_SD_eq (s j : Nat) :
    Sd71_67_SD s j = (Sd71_67_SS s j).map (fun w => (w, projBit Sd71_67_r1sG w, projBit Sd71_67_r2sG w)) := rfl
def Sd71_67_htAt (s i : Nat) : Nat := hk 0 (Sd71_67_SS s i)
def Sd71_67_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd71_67_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd71_67_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd71_67_btT : Nat → Nat → List Nat
  | 2 => Sd71_67_btT_L2
  | 3 => Sd71_67_btT_L3
  | _ => fun _ => []
def Sd71_67_btAt (s b : Nat) : Nat := (Sd71_67_btT s (b / 64)).getD (b % 64) 0
def Sd71_67_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd71_67_htAt s) (Sd71_67_NN s) h1 4 (Sd71_67_btAt s (h1 % Sd71_67_BM s))
def Sd71_67_idx (s : Nat) (zs : List Nat) : Nat := Sd71_67_idxH s (hk 0 zs)
def Sd71_67_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd71_67_CM : Nat → Nat
  | _ => 1
def Sd71_67_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_67_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd71_67_cbAt (s b : Nat) : Nat := (Sd71_67_cbT s (b / 64)).getD (b % 64) 0
def Sd71_67_cpAt (s i : Nat) : Nat := (Sd71_67_cpT s (i / 64)).getD (i % 64) 0
def Sd71_67_cvAt (k : Nat) : Nat :=
  let e := (Sd71_67_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd71_67_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd71_67_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd71_67_cpAt s) (fun k => Sd71_67_checkCutByIdx s ws (Sd71_67_cvAt k)) (h1 / Sd71_67_CM s) 12
    (Sd71_67_cbAt s (h1 % Sd71_67_CM s)) (Sd71_67_cbAt s (h1 % Sd71_67_CM s + 1))
def Sd71_67_cutHit (s : Nat) (ws : List Nat) : Bool := Sd71_67_cutHitH s (hk 0 ws) ws
theorem Sd71_67_cutHitH_sound {u ys} (h : Sd71_67_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d71_67 Sd71_67_goalM u ys := by
  unfold Sd71_67_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd71_67_checkCutByIdx u ys (Sd71_67_cvAt k) = true := hk1
  unfold Sd71_67_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd71_67_cutHit_sound {u ys} (h : Sd71_67_cutHit u ys = true) : ¬ RunD dom_d71_67 Sd71_67_goalM u ys := Sd71_67_cutHitH_sound h
def Sd71_67_symsG : List (List (Nat × Nat)) := []
theorem Sd71_67_symsG_ok : Sd71_67_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d71_67 == dom_d71_67) && (applyMoves ms Sd71_67_goalM == Sd71_67_goalM)) = true := by decide +kernel
def Sd71_67_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd71_67_xsG : List Nat := [(576469548530665472 * 18446744073709551616 + 0), (578712552251850752 * 18446744073709551616 + 0), (578721382569869312 * 18446744073709551616 + 0)]
def Sd71_67_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd71_67_symsG cz (hk 0 cz)
def Sd71_67_oriC (zs : List Nat) : List Nat := capply dom_d71_67 Sd71_67_goalM (csel (ckeys Sd71_67_xsG Sd71_67_goalM zs) Sd71_67_netG) zs
def Sd71_67_ori (zs : List Nat) : List Nat := Sd71_67_oriP (Sd71_67_oriC zs)
theorem Sd71_67_ori_ok {u ys} (h : RunD dom_d71_67 Sd71_67_goalM u ys) : RunD dom_d71_67 Sd71_67_goalM u (Sd71_67_ori ys) :=
  pickMin_runD 0 (Sd71_67_oriC ys) (capply_runD (csel (ckeys Sd71_67_xsG Sd71_67_goalM ys) Sd71_67_netG) ys h) Sd71_67_symsG (Sd71_67_oriC ys) (hk 0 (Sd71_67_oriC ys)) Sd71_67_symsG_ok (capply_runD (csel (ckeys Sd71_67_xsG Sd71_67_goalM ys) Sd71_67_netG) ys h)
def Sd71_67_Z (s : Nat) := bar dom_d71_67 Sd71_67_goalM Sd71_67_pairsG Sd71_67_r1sG Sd71_67_r2sG Sd71_67_mpG Sd71_67_SD Sd71_67_SS Sd71_67_NN Sd71_67_htAt Sd71_67_idxH Sd71_67_ori 0 Sd71_67_pool6G Sd71_67_cutHitH s
theorem Sd71_67_z0 : ∀ i, 0 ≤ i → i < 0 → Sd71_67_Z 0 i = true := by omega
theorem Sd71_67_z1 : ∀ i, 0 ≤ i → i < 0 → Sd71_67_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_67_z2 : ∀ i, 0 ≤ i → i < 1 → Sd71_67_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd71_67_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_67_z3 : ∀ i, 0 ≤ i → i < 1 → Sd71_67_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd71_67_Z 3) 1 0 = true)
theorem Sd71_67_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd71_67_NN s, Sd71_67_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd71_67_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_67_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_67_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd71_67_z3 i (Nat.zero_le i) hi
def Sd71_67_RootG (s : Nat) : Bool :=
  scr dom_d71_67 Sd71_67_goalM s Sd71_67_pool6G Sd71_67_xsM || Sd71_67_cutHit s (Sd71_67_ori Sd71_67_xsM) || found Sd71_67_SS Sd71_67_NN Sd71_67_idx s (Sd71_67_ori Sd71_67_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd71_67_rootChecked : span Sd71_67_RootG 2 2 = true := by decide +kernel
theorem Sd71_67_proper_failG : ∀ zs ∈ Sd71_67_xsM.sublists, zs ≠ Sd71_67_xsM → unorientedCov Sd71_67_pairsG zs = false := by decide +kernel
theorem Sd71_67_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d71_67 Sd71_67_goalM s Sd71_67_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd71_67_rootChecked s hmin (by omega)
  unfold Sd71_67_RootG at hr
  rw [scr_no Sd71_67_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd71_67_cutHit_sound hcut (Sd71_67_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd71_67_SD_eq (by decide +kernel) Sd71_67_ori_ok Sd71_67_cutHitH_sound Sd71_67_checked s hs _ hf.1 (Run.perm hf.2 (Sd71_67_ori_ok h))
theorem Sd71_67_noCircuit : Lower dom_d71_67 roots_d71_67 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd71_67_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd71_67_proper_failG Sd71_67_noRunFull
theorem low_d71_67 : Lower dom_d71_67 roots_d71_67 goalT 4 := Sd71_67_noCircuit

def dom_d67_67 : Nat := (9838263505978427528 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_67 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_67 : Lower dom_d67_67 roots_d67_67 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 0), 83, 87)] (by decide +kernel) (by decide +kernel) low_d71_67

def dom_d69_65 : Nat := (723401728380766730 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_65 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_65 : Lower dom_d69_65 roots_d69_65 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578721382704613384 * 18446744073709551616 + 0), 89, 91)] (by decide +kernel) (by decide +kernel) low_d71_67

def dom_d65_65 : Nat := (12297829382473034410 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd65_65_pairsG : List (Nat × Nat) := [(69, 85), (69, 101), (71, 87), (71, 103), (73, 105), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 85), (81, 113), (83, 87), (83, 91), (83, 115), (89, 91), (89, 93), (89, 121), (97, 101), (97, 105), (97, 113), (99, 103), (99, 107), (99, 115)]
set_option maxRecDepth 100000 in
def Sd65_65_r1sG : List Nat := [69, 69, 71, 71, 73, 75, 75, 77, 77, 79, 79, 81, 81, 83, 83, 83, 89, 89, 89, 97, 97, 97, 99, 99, 99]
set_option maxRecDepth 100000 in
def Sd65_65_r2sG : List Nat := [85, 101, 87, 103, 105, 91, 107, 93, 109, 95, 111, 85, 113, 87, 91, 115, 91, 93, 121, 101, 105, 113, 103, 107, 115]
def Sd65_65_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd65_65_pool6G : List Nat := []
def Sd65_65_xsM : List Nat := roots_d65_65.map (· &&& dom_d65_65)
def Sd65_65_goalM : Nat := goalT &&& dom_d65_65
def Sd65_65_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd65_65_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 0), (12249977906276641280 * 18446744073709551616 + 0), (12297818344238653600 * 18446744073709551616 + 0), (12297829382472990720 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 0), (12297641732488560640 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 0), (12297828652317452800 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 0), (2863311530 * 18446744073709551616 + 0), (187647121205930 * 18446744073709551616 + 0)]
  | _ => []
def Sd65_65_wireAt (i : Nat) : Nat := (Sd65_65_dictT (i / 64)).getD (i % 64) 0
def Sd65_65_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd65_65_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 4, 1, 5, 3], [0, 4, 6, 7, 8], [0, 1, 6, 2, 8]]
  | _ => []
def Sd65_65_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 4, 1, 6, 8], [0, 4, 1, 5, 6, 8], [0, 4, 1, 6, 8, 3], [9, 0, 4, 1, 6], [10, 0, 4, 1, 8], [10, 0, 4, 1, 6, 8]]
  | _ => []
def Sd65_65_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 4, 1, 6, 8]]
  | _ => []
def Sd65_65_stT : Nat → Nat → List (List Nat)
  | 3 => Sd65_65_stT_L3
  | 4 => Sd65_65_stT_L4
  | 5 => Sd65_65_stT_L5
  | 6 => Sd65_65_stT_L6
  | _ => fun _ => []
def Sd65_65_SS (s j : Nat) : List Nat := ((Sd65_65_stT s (j / 64)).getD (j % 64) []).map Sd65_65_wireAt
def Sd65_65_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd65_65_SS s j).map (fun w => (w, projBit Sd65_65_r1sG w, projBit Sd65_65_r2sG w))
theorem Sd65_65_SD_eq (s j : Nat) :
    Sd65_65_SD s j = (Sd65_65_SS s j).map (fun w => (w, projBit Sd65_65_r1sG w, projBit Sd65_65_r2sG w)) := rfl
def Sd65_65_htAt (s i : Nat) : Nat := hk 0 (Sd65_65_SS s i)
def Sd65_65_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd65_65_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd65_65_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 3]
  | _ => []
def Sd65_65_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 4, 4, 5, 6, 6]
  | _ => []
def Sd65_65_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd65_65_btT : Nat → Nat → List Nat
  | 3 => Sd65_65_btT_L3
  | 4 => Sd65_65_btT_L4
  | 5 => Sd65_65_btT_L5
  | 6 => Sd65_65_btT_L6
  | _ => fun _ => []
def Sd65_65_btAt (s b : Nat) : Nat := (Sd65_65_btT s (b / 64)).getD (b % 64) 0
def Sd65_65_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd65_65_htAt s) (Sd65_65_NN s) h1 4 (Sd65_65_btAt s (h1 % Sd65_65_BM s))
def Sd65_65_idx (s : Nat) (zs : List Nat) : Nat := Sd65_65_idxH s (hk 0 zs)
def Sd65_65_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd65_65_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd65_65_cpT_L4 : Nat → List Nat
  | 0 => [27441167663104, 2391005528064, 9035067555840, 15240891924481, 56363752357889, 59703794991106, 64345884196867]
  | _ => []
def Sd65_65_cpT_L5 : Nat → List Nat
  | 0 => [1087864766467, 3035385888768, 7023053045762, 11375320039426, 16031856197632, 17393756209155, 6867974225923, 8790384312323, 12444697165825, 16166314573826, 5828265574402, 8949710848002, 10118848905216, 6531689873408, 15837445685249, 597751365632, 17378157854722, 1534727356418, 5015673831424, 9924438392832, 16443168522242, 3583409258496, 8437926920192, 5079082467331, 14592201654272, 16694852583424, 2944166068224, 6290925748227, 8679194361856, 15904063815682]
  | _ => []
def Sd65_65_cpT : Nat → Nat → List Nat
  | 4 => Sd65_65_cpT_L4
  | 5 => Sd65_65_cpT_L5
  | _ => fun _ => []
def Sd65_65_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 7]
  | _ => []
def Sd65_65_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 9, 10, 13, 15, 17, 19, 21, 23, 26, 27, 27, 29, 30]
  | _ => []
def Sd65_65_cbT : Nat → Nat → List Nat
  | 4 => Sd65_65_cbT_L4
  | 5 => Sd65_65_cbT_L5
  | _ => fun _ => []
def Sd65_65_cbAt (s b : Nat) : Nat := (Sd65_65_cbT s (b / 64)).getD (b % 64) 0
def Sd65_65_cpAt (s i : Nat) : Nat := (Sd65_65_cpT s (i / 64)).getD (i % 64) 0
def Sd65_65_cvAt (k : Nat) : Nat :=
  let e := (Sd65_65_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd65_65_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d67_65 roots_d67_65 5 s ws hint
  | 1 => checkCutEntry dom_d67_67 roots_d67_67 5 s ws hint
  | 2 => checkCutEntry dom_d69_65 roots_d69_65 5 s ws hint
  | 3 => checkCutEntry dom_d75_65 roots_d75_65 4 s ws hint
  | _ => false
def Sd65_65_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd65_65_cpAt s) (fun k => Sd65_65_checkCutByIdx s ws (Sd65_65_cvAt k)) (h1 / Sd65_65_CM s) 12
    (Sd65_65_cbAt s (h1 % Sd65_65_CM s)) (Sd65_65_cbAt s (h1 % Sd65_65_CM s + 1))
def Sd65_65_cutHit (s : Nat) (ws : List Nat) : Bool := Sd65_65_cutHitH s (hk 0 ws) ws
theorem Sd65_65_cutHitH_sound {u ys} (h : Sd65_65_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d65_65 Sd65_65_goalM u ys := by
  unfold Sd65_65_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd65_65_checkCutByIdx u ys (Sd65_65_cvAt k) = true := hk1
  unfold Sd65_65_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_67 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_65 _ hc
  · contradiction
theorem Sd65_65_cutHit_sound {u ys} (h : Sd65_65_cutHit u ys = true) : ¬ RunD dom_d65_65 Sd65_65_goalM u ys := Sd65_65_cutHitH_sound h
def Sd65_65_symsG : List (List (Nat × Nat)) := []
theorem Sd65_65_symsG_ok : Sd65_65_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d65_65 == dom_d65_65) && (applyMoves ms Sd65_65_goalM == Sd65_65_goalM)) = true := by decide +kernel
def Sd65_65_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd65_65_xsG : List Nat := []
def Sd65_65_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd65_65_symsG cz (hk 0 cz)
def Sd65_65_oriC (zs : List Nat) : List Nat := capply dom_d65_65 Sd65_65_goalM (csel (ckeys Sd65_65_xsG Sd65_65_goalM zs) Sd65_65_netG) zs
def Sd65_65_ori (zs : List Nat) : List Nat := Sd65_65_oriP (Sd65_65_oriC zs)
theorem Sd65_65_ori_ok {u ys} (h : RunD dom_d65_65 Sd65_65_goalM u ys) : RunD dom_d65_65 Sd65_65_goalM u (Sd65_65_ori ys) :=
  pickMin_runD 0 (Sd65_65_oriC ys) (capply_runD (csel (ckeys Sd65_65_xsG Sd65_65_goalM ys) Sd65_65_netG) ys h) Sd65_65_symsG (Sd65_65_oriC ys) (hk 0 (Sd65_65_oriC ys)) Sd65_65_symsG_ok (capply_runD (csel (ckeys Sd65_65_xsG Sd65_65_goalM ys) Sd65_65_netG) ys h)
def Sd65_65_Z (s : Nat) := bar dom_d65_65 Sd65_65_goalM Sd65_65_pairsG Sd65_65_r1sG Sd65_65_r2sG Sd65_65_mpG Sd65_65_SD Sd65_65_SS Sd65_65_NN Sd65_65_htAt Sd65_65_idxH Sd65_65_ori 0 Sd65_65_pool6G Sd65_65_cutHitH s
theorem Sd65_65_z0 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 0 i = true := by omega
theorem Sd65_65_z1 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 1 i = true := by omega
theorem Sd65_65_z2 : ∀ i, 0 ≤ i → i < 0 → Sd65_65_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_z3 : ∀ i, 0 ≤ i → i < 1 → Sd65_65_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd65_65_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_z4 : ∀ i, 0 ≤ i → i < 3 → Sd65_65_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd65_65_Z 4) 3 0 = true)
theorem Sd65_65_z5_0 : span (Sd65_65_Z 5) 4 0 = true := by decide +kernel
theorem Sd65_65_z5_1 : span (Sd65_65_Z 5) 2 4 = true := by decide +kernel
theorem Sd65_65_z5 : ∀ i, 0 ≤ i → i < 6 → Sd65_65_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd65_65_z5_0 i (by omega) (by omega) else span_ok Sd65_65_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_z6 : ∀ i, 0 ≤ i → i < 1 → Sd65_65_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd65_65_Z 6) 1 0 = true)
theorem Sd65_65_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd65_65_NN s, Sd65_65_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd65_65_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd65_65_z6 i (Nat.zero_le i) hi
def Sd65_65_RootG (s : Nat) : Bool :=
  scr dom_d65_65 Sd65_65_goalM s Sd65_65_pool6G Sd65_65_xsM || Sd65_65_cutHit s (Sd65_65_ori Sd65_65_xsM) || found Sd65_65_SS Sd65_65_NN Sd65_65_idx s (Sd65_65_ori Sd65_65_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd65_65_rootChecked : span Sd65_65_RootG 3 4 = true := by decide +kernel
theorem Sd65_65_proper_failG : ∀ zs ∈ Sd65_65_xsM.sublists, zs ≠ Sd65_65_xsM → unorientedCov Sd65_65_pairsG zs = false := by decide +kernel
theorem Sd65_65_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d65_65 Sd65_65_goalM s Sd65_65_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd65_65_rootChecked s hmin (by omega)
  unfold Sd65_65_RootG at hr
  rw [scr_no Sd65_65_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd65_65_cutHit_sound hcut (Sd65_65_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd65_65_SD_eq (by decide +kernel) Sd65_65_ori_ok Sd65_65_cutHitH_sound Sd65_65_checked s hs _ hf.1 (Run.perm hf.2 (Sd65_65_ori_ok h))
theorem Sd65_65_noCircuit : Lower dom_d65_65 roots_d65_65 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd65_65_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd65_65_proper_failG Sd65_65_noRunFull
theorem low_d65_65 : Lower dom_d65_65 roots_d65_65 goalT 7 := Sd65_65_noCircuit

def dom_d66_66 : Nat := (14757395258967641292 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d66_66 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d66_66 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d66_66 : Lower dom_d65_65 roots_d65_65 (applyMoves isoMv_d66_66 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d65_65
theorem low_d66_66 : Lower dom_d66_66 roots_d66_66 goalT 7 :=
  lower_iso isoMv_d66_66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d66_66

def dom_d78_68 : Nat := (13511005043687472 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d78_68 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d78_68 : List (Nat × Nat) := [((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d78_68 : Lower dom_d75_65 roots_d75_65 (applyMoves isoMv_d78_68 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d75_65
theorem low_d78_68 : Lower dom_d78_68 roots_d78_68 goalT 4 :=
  lower_iso isoMv_d78_68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d78_68

def dom_d70_68 : Nat := (3472328296227680304 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_68 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d70_68 : Lower dom_d70_68 roots_d70_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((3458817291183992832 * 18446744073709551616 + 0), 100, 108)] (by decide +kernel) (by decide +kernel) low_d78_68

def dom_d68_68 : Nat := (17361641481138401520 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d68_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d68_68 : Lower dom_d68_68 roots_d68_68 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((13889313184910721216 * 18446744073709551616 + 0), 84, 86)] (by decide +kernel) (by decide +kernel) low_d70_68

def dom_d74_64 : Nat := (14355442858917939 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_64 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_64 : Lower dom_d74_64 roots_d74_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9570295239278626 * 18446744073709551616 + 0), 84, 85)] (by decide +kernel) (by decide +kernel) low_d75_65

def dom_d76_68 : Nat := (67555025218437360 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_68 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d76_68 : Lower dom_d76_68 roots_d76_68 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((54044020174749888 * 18446744073709551616 + 0), 84, 86)] (by decide +kernel) (by decide +kernel) low_d78_68

def dom_d75_67 : Nat := (38281180957114504 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d75_67 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d75_67 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d75_67 : Lower dom_d71_67 roots_d71_67 (applyMoves isoMv_d75_67 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d71_67
theorem low_d75_67 : Lower dom_d75_67 roots_d75_67 goalT 4 :=
  lower_iso isoMv_d75_67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d75_67

def dom_d74_66 : Nat := (57421771435671756 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d74_66 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d74_66 : Lower dom_d74_66 roots_d74_66 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180957114504 * 18446744073709551616 + 0), 102, 103)] (by decide +kernel) (by decide +kernel) low_d75_67

def dom_d72_64 : Nat := (71777214294589695 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d72_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd72_64_pairsG : List (Nat × Nat) := [(69, 85), (69, 101), (70, 86), (71, 87), (71, 103), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116), (96, 112), (97, 101), (97, 113), (98, 114), (99, 103), (99, 115), (100, 101), (100, 116), (102, 103), (102, 118)]
set_option maxRecDepth 100000 in
def Sd72_64_r1sG : List Nat := [69, 69, 70, 71, 71, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84, 96, 97, 97, 98, 99, 99, 100, 100, 102, 102]
set_option maxRecDepth 100000 in
def Sd72_64_r2sG : List Nat := [85, 101, 86, 87, 103, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116, 112, 101, 113, 114, 103, 115, 101, 116, 103, 118]
def Sd72_64_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd72_64_pool6G : List Nat := []
def Sd72_64_xsM : List Nat := roots_d72_64.map (· &&& dom_d72_64)
def Sd72_64_goalM : Nat := goalT &&& dom_d72_64
def Sd72_64_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd72_64_dictT : Nat → List Nat
  | 0 => [(47851476196393130 * 18446744073709551616 + 0), (57421771435671756 * 18446744073709551616 + 0), (67555025218437120 * 18446744073709551616 + 0), (71776119061217280 * 18446744073709551616 + 0), (67555025218437360 * 18446744073709551616 + 0), (71777214294589440 * 18446744073709551616 + 0), (71776119077928960 * 18446744073709551616 + 0), (71777214277877760 * 18446744073709551616 + 0), (47851476196392960 * 18446744073709551616 + 0), (16711935 * 18446744073709551616 + 0), (1095216660735 * 18446744073709551616 + 0)]
  | _ => []
def Sd72_64_wireAt (i : Nat) : Nat := (Sd72_64_dictT (i / 64)).getD (i % 64) 0
def Sd72_64_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd72_64_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 3, 5], [0, 1, 2, 6, 7], [8, 1, 4, 6, 7]]
  | _ => []
def Sd72_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[9, 0, 1, 4, 6, 7], [10, 0, 1, 4, 7], [0, 1, 4, 3, 6, 7], [10, 0, 1, 4, 6, 7], [0, 1, 4, 6, 7, 5], [9, 0, 1, 4, 6]]
  | _ => []
def Sd72_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 6, 7]]
  | _ => []
def Sd72_64_stT : Nat → Nat → List (List Nat)
  | 3 => Sd72_64_stT_L3
  | 4 => Sd72_64_stT_L4
  | 5 => Sd72_64_stT_L5
  | 6 => Sd72_64_stT_L6
  | _ => fun _ => []
def Sd72_64_SS (s j : Nat) : List Nat := ((Sd72_64_stT s (j / 64)).getD (j % 64) []).map Sd72_64_wireAt
def Sd72_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd72_64_SS s j).map (fun w => (w, projBit Sd72_64_r1sG w, projBit Sd72_64_r2sG w))
theorem Sd72_64_SD_eq (s j : Nat) :
    Sd72_64_SD s j = (Sd72_64_SS s j).map (fun w => (w, projBit Sd72_64_r1sG w, projBit Sd72_64_r2sG w)) := rfl
def Sd72_64_htAt (s i : Nat) : Nat := hk 0 (Sd72_64_SS s i)
def Sd72_64_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd72_64_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd72_64_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2]
  | _ => []
def Sd72_64_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 3, 3, 3, 5, 6, 6]
  | _ => []
def Sd72_64_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd72_64_btT : Nat → Nat → List Nat
  | 3 => Sd72_64_btT_L3
  | 4 => Sd72_64_btT_L4
  | 5 => Sd72_64_btT_L5
  | 6 => Sd72_64_btT_L6
  | _ => fun _ => []
def Sd72_64_btAt (s b : Nat) : Nat := (Sd72_64_btT s (b / 64)).getD (b % 64) 0
def Sd72_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd72_64_htAt s) (Sd72_64_NN s) h1 4 (Sd72_64_btAt s (h1 % Sd72_64_BM s))
def Sd72_64_idx (s : Nat) (zs : List Nat) : Nat := Sd72_64_idxH s (hk 0 zs)
def Sd72_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
  | _ => []
def Sd72_64_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd72_64_cpT_L4 : Nat → List Nat
  | 0 => [2922853433344, 49847324573696, 64922870218755, 3896846516225, 5002313859072, 42821083201539, 30267942371330]
  | _ => []
def Sd72_64_cpT_L5 : Nat → List Nat
  | 0 => [780286164992, 5448345387009, 6000942710787, 11754197745666, 7118504787968, 3329446510594, 16169611427840, 7805101735938, 261294194689, 2250391158786, 8635922776065, 15160572706817, 17126307463170, 8737578876928, 13958235422720, 11141519769601, 6534718095360, 7246799372288, 4127561678848, 9022620893185, 6931176292353, 16753398054913, 12414777098242, 12461831094272, 7471394258944, 12517381373952, 14339261857794, 15204092084224, 3411415859200, 16331878629377]
  | _ => []
def Sd72_64_cpT : Nat → Nat → List Nat
  | 4 => Sd72_64_cpT_L4
  | 5 => Sd72_64_cpT_L5
  | _ => fun _ => []
def Sd72_64_cbT_L4 : Nat → List Nat
  | 0 => [0, 3, 6, 7, 7]
  | _ => []
def Sd72_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 4, 5, 7, 8, 12, 13, 15, 16, 18, 20, 20, 22, 24, 25, 28, 30]
  | _ => []
def Sd72_64_cbT : Nat → Nat → List Nat
  | 4 => Sd72_64_cbT_L4
  | 5 => Sd72_64_cbT_L5
  | _ => fun _ => []
def Sd72_64_cbAt (s b : Nat) : Nat := (Sd72_64_cbT s (b / 64)).getD (b % 64) 0
def Sd72_64_cpAt (s i : Nat) : Nat := (Sd72_64_cpT s (i / 64)).getD (i % 64) 0
def Sd72_64_cvAt (k : Nat) : Nat :=
  let e := (Sd72_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd72_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d74_64 roots_d74_64 5 s ws hint
  | 1 => checkCutEntry dom_d75_65 roots_d75_65 4 s ws hint
  | 2 => checkCutEntry dom_d76_68 roots_d76_68 5 s ws hint
  | 3 => checkCutEntry dom_d74_66 roots_d74_66 5 s ws hint
  | _ => false
def Sd72_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd72_64_cpAt s) (fun k => Sd72_64_checkCutByIdx s ws (Sd72_64_cvAt k)) (h1 / Sd72_64_CM s) 12
    (Sd72_64_cbAt s (h1 % Sd72_64_CM s)) (Sd72_64_cbAt s (h1 % Sd72_64_CM s + 1))
def Sd72_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd72_64_cutHitH s (hk 0 ws) ws
theorem Sd72_64_cutHitH_sound {u ys} (h : Sd72_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d72_64 Sd72_64_goalM u ys := by
  unfold Sd72_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd72_64_checkCutByIdx u ys (Sd72_64_cvAt k) = true := hk1
  unfold Sd72_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d74_66 _ hc
  · contradiction
theorem Sd72_64_cutHit_sound {u ys} (h : Sd72_64_cutHit u ys = true) : ¬ RunD dom_d72_64 Sd72_64_goalM u ys := Sd72_64_cutHitH_sound h
def Sd72_64_symsG : List (List (Nat × Nat)) := []
theorem Sd72_64_symsG_ok : Sd72_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d72_64 == dom_d72_64) && (applyMoves ms Sd72_64_goalM == Sd72_64_goalM)) = true := by decide +kernel
def Sd72_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd72_64_xsG : List Nat := []
def Sd72_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd72_64_symsG cz (hk 0 cz)
def Sd72_64_oriC (zs : List Nat) : List Nat := capply dom_d72_64 Sd72_64_goalM (csel (ckeys Sd72_64_xsG Sd72_64_goalM zs) Sd72_64_netG) zs
def Sd72_64_ori (zs : List Nat) : List Nat := Sd72_64_oriP (Sd72_64_oriC zs)
theorem Sd72_64_ori_ok {u ys} (h : RunD dom_d72_64 Sd72_64_goalM u ys) : RunD dom_d72_64 Sd72_64_goalM u (Sd72_64_ori ys) :=
  pickMin_runD 0 (Sd72_64_oriC ys) (capply_runD (csel (ckeys Sd72_64_xsG Sd72_64_goalM ys) Sd72_64_netG) ys h) Sd72_64_symsG (Sd72_64_oriC ys) (hk 0 (Sd72_64_oriC ys)) Sd72_64_symsG_ok (capply_runD (csel (ckeys Sd72_64_xsG Sd72_64_goalM ys) Sd72_64_netG) ys h)
def Sd72_64_Z (s : Nat) := bar dom_d72_64 Sd72_64_goalM Sd72_64_pairsG Sd72_64_r1sG Sd72_64_r2sG Sd72_64_mpG Sd72_64_SD Sd72_64_SS Sd72_64_NN Sd72_64_htAt Sd72_64_idxH Sd72_64_ori 0 Sd72_64_pool6G Sd72_64_cutHitH s
theorem Sd72_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 0 i = true := by omega
theorem Sd72_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 1 i = true := by omega
theorem Sd72_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd72_64_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_z3 : ∀ i, 0 ≤ i → i < 1 → Sd72_64_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd72_64_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_z4 : ∀ i, 0 ≤ i → i < 3 → Sd72_64_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd72_64_Z 4) 3 0 = true)
theorem Sd72_64_z5_0 : span (Sd72_64_Z 5) 4 0 = true := by decide +kernel
theorem Sd72_64_z5_1 : span (Sd72_64_Z 5) 2 4 = true := by decide +kernel
theorem Sd72_64_z5 : ∀ i, 0 ≤ i → i < 6 → Sd72_64_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd72_64_z5_0 i (by omega) (by omega) else span_ok Sd72_64_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_z6 : ∀ i, 0 ≤ i → i < 1 → Sd72_64_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd72_64_Z 6) 1 0 = true)
theorem Sd72_64_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd72_64_NN s, Sd72_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd72_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd72_64_z6 i (Nat.zero_le i) hi
def Sd72_64_RootG (s : Nat) : Bool :=
  scr dom_d72_64 Sd72_64_goalM s Sd72_64_pool6G Sd72_64_xsM || Sd72_64_cutHit s (Sd72_64_ori Sd72_64_xsM) || found Sd72_64_SS Sd72_64_NN Sd72_64_idx s (Sd72_64_ori Sd72_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd72_64_rootChecked : span Sd72_64_RootG 3 4 = true := by decide +kernel
theorem Sd72_64_proper_failG : ∀ zs ∈ Sd72_64_xsM.sublists, zs ≠ Sd72_64_xsM → unorientedCov Sd72_64_pairsG zs = false := by decide +kernel
theorem Sd72_64_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d72_64 Sd72_64_goalM s Sd72_64_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd72_64_rootChecked s hmin (by omega)
  unfold Sd72_64_RootG at hr
  rw [scr_no Sd72_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd72_64_cutHit_sound hcut (Sd72_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd72_64_SD_eq (by decide +kernel) Sd72_64_ori_ok Sd72_64_cutHitH_sound Sd72_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd72_64_ori_ok h))
theorem Sd72_64_noCircuit : Lower dom_d72_64 roots_d72_64 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd72_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd72_64_proper_failG Sd72_64_noRunFull
theorem low_d72_64 : Lower dom_d72_64 roots_d72_64 goalT 7 := Sd72_64_noCircuit

def dom_d71_66 : Nat := (289360691352306692 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_66 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d71_66 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d71_66 : Lower dom_d75_65 roots_d75_65 (applyMoves isoMv_d71_66 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d75_65
theorem low_d71_66 : Lower dom_d71_66 roots_d71_66 goalT 4 :=
  lower_iso isoMv_d71_66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d71_66

def dom_d69_64 : Nat := (361700864190383365 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_64 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_64 : Lower dom_d69_64 roots_d69_64 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((289360691352306692 * 18446744073709551616 + 0), 88, 90)] (by decide +kernel) (by decide +kernel) low_d71_66

def dom_d112_80 : Nat := (4294901760 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d112_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def Sd112_80_pairsG : List (Nat × Nat) := [(81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (84, 85), (84, 86), (88, 90), (89, 91), (89, 93), (92, 93), (92, 94)]
set_option maxRecDepth 100000 in
def Sd112_80_r1sG : List Nat := [81, 82, 82, 83, 83, 84, 84, 88, 89, 89, 92, 92]
set_option maxRecDepth 100000 in
def Sd112_80_r2sG : List Nat := [85, 86, 90, 87, 91, 85, 86, 90, 91, 93, 93, 94]
def Sd112_80_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd112_80_pool6G : List Nat := []
def Sd112_80_xsM : List Nat := roots_d112_80.map (· &&& dom_d112_80)
def Sd112_80_goalM : Nat := goalT &&& dom_d112_80
def Sd112_80_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd112_80_dictT : Nat → List Nat
  | 0 => [(2863267840 * 18446744073709551616 + 0), (3435921408 * 18446744073709551616 + 0), (4042260480 * 18446744073709551616 + 0), (4278190080 * 18446744073709551616 + 0)]
  | _ => []
def Sd112_80_wireAt (i : Nat) : Nat := (Sd112_80_dictT (i / 64)).getD (i % 64) 0
def Sd112_80_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd112_80_stT : Nat → Nat → List (List Nat)
  | 3 => Sd112_80_stT_L3
  | _ => fun _ => []
def Sd112_80_SS (s j : Nat) : List Nat := ((Sd112_80_stT s (j / 64)).getD (j % 64) []).map Sd112_80_wireAt
def Sd112_80_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd112_80_SS s j).map (fun w => (w, projBit Sd112_80_r1sG w, projBit Sd112_80_r2sG w))
theorem Sd112_80_SD_eq (s j : Nat) :
    Sd112_80_SD s j = (Sd112_80_SS s j).map (fun w => (w, projBit Sd112_80_r1sG w, projBit Sd112_80_r2sG w)) := rfl
def Sd112_80_htAt (s i : Nat) : Nat := hk 0 (Sd112_80_SS s i)
def Sd112_80_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd112_80_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd112_80_btT : Nat → Nat → List Nat
  | 3 => Sd112_80_btT_L3
  | _ => fun _ => []
def Sd112_80_btAt (s b : Nat) : Nat := (Sd112_80_btT s (b / 64)).getD (b % 64) 0
def Sd112_80_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd112_80_htAt s) (Sd112_80_NN s) h1 4 (Sd112_80_btAt s (h1 % Sd112_80_BM s))
def Sd112_80_idx (s : Nat) (zs : List Nat) : Nat := Sd112_80_idxH s (hk 0 zs)
def Sd112_80_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd112_80_CM : Nat → Nat
  | _ => 1
def Sd112_80_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd112_80_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd112_80_cbAt (s b : Nat) : Nat := (Sd112_80_cbT s (b / 64)).getD (b % 64) 0
def Sd112_80_cpAt (s i : Nat) : Nat := (Sd112_80_cpT s (i / 64)).getD (i % 64) 0
def Sd112_80_cvAt (k : Nat) : Nat :=
  let e := (Sd112_80_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd112_80_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd112_80_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd112_80_cpAt s) (fun k => Sd112_80_checkCutByIdx s ws (Sd112_80_cvAt k)) (h1 / Sd112_80_CM s) 12
    (Sd112_80_cbAt s (h1 % Sd112_80_CM s)) (Sd112_80_cbAt s (h1 % Sd112_80_CM s + 1))
def Sd112_80_cutHit (s : Nat) (ws : List Nat) : Bool := Sd112_80_cutHitH s (hk 0 ws) ws
theorem Sd112_80_cutHitH_sound {u ys} (h : Sd112_80_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d112_80 Sd112_80_goalM u ys := by
  unfold Sd112_80_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd112_80_checkCutByIdx u ys (Sd112_80_cvAt k) = true := hk1
  unfold Sd112_80_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd112_80_cutHit_sound {u ys} (h : Sd112_80_cutHit u ys = true) : ¬ RunD dom_d112_80 Sd112_80_goalM u ys := Sd112_80_cutHitH_sound h
def Sd112_80_symsG : List (List (Nat × Nat)) := [[((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]]
theorem Sd112_80_symsG_ok : Sd112_80_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d112_80 == dom_d112_80) && (applyMoves ms Sd112_80_goalM == Sd112_80_goalM)) = true := by decide +kernel
def Sd112_80_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd112_80_xsG : List Nat := []
def Sd112_80_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd112_80_symsG cz (hk 0 cz)
def Sd112_80_oriC (zs : List Nat) : List Nat := capply dom_d112_80 Sd112_80_goalM (csel (ckeys Sd112_80_xsG Sd112_80_goalM zs) Sd112_80_netG) zs
def Sd112_80_ori (zs : List Nat) : List Nat := Sd112_80_oriP (Sd112_80_oriC zs)
theorem Sd112_80_ori_ok {u ys} (h : RunD dom_d112_80 Sd112_80_goalM u ys) : RunD dom_d112_80 Sd112_80_goalM u (Sd112_80_ori ys) :=
  pickMin_runD 0 (Sd112_80_oriC ys) (capply_runD (csel (ckeys Sd112_80_xsG Sd112_80_goalM ys) Sd112_80_netG) ys h) Sd112_80_symsG (Sd112_80_oriC ys) (hk 0 (Sd112_80_oriC ys)) Sd112_80_symsG_ok (capply_runD (csel (ckeys Sd112_80_xsG Sd112_80_goalM ys) Sd112_80_netG) ys h)
def Sd112_80_Z (s : Nat) := bar dom_d112_80 Sd112_80_goalM Sd112_80_pairsG Sd112_80_r1sG Sd112_80_r2sG Sd112_80_mpG Sd112_80_SD Sd112_80_SS Sd112_80_NN Sd112_80_htAt Sd112_80_idxH Sd112_80_ori 0 Sd112_80_pool6G Sd112_80_cutHitH s
theorem Sd112_80_z0 : ∀ i, 0 ≤ i → i < 0 → Sd112_80_Z 0 i = true := by omega
theorem Sd112_80_z1 : ∀ i, 0 ≤ i → i < 0 → Sd112_80_Z 1 i = true := by omega
theorem Sd112_80_z2 : ∀ i, 0 ≤ i → i < 0 → Sd112_80_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd112_80_z3 : ∀ i, 0 ≤ i → i < 1 → Sd112_80_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd112_80_Z 3) 1 0 = true)
theorem Sd112_80_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd112_80_NN s, Sd112_80_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd112_80_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd112_80_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd112_80_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd112_80_z3 i (Nat.zero_le i) hi
def Sd112_80_RootG (s : Nat) : Bool :=
  scr dom_d112_80 Sd112_80_goalM s Sd112_80_pool6G Sd112_80_xsM || Sd112_80_cutHit s (Sd112_80_ori Sd112_80_xsM) || found Sd112_80_SS Sd112_80_NN Sd112_80_idx s (Sd112_80_ori Sd112_80_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd112_80_rootChecked : span Sd112_80_RootG 1 3 = true := by decide +kernel
theorem Sd112_80_proper_failG : ∀ zs ∈ Sd112_80_xsM.sublists, zs ≠ Sd112_80_xsM → unorientedCov Sd112_80_pairsG zs = false := by decide +kernel
theorem Sd112_80_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d112_80 Sd112_80_goalM s Sd112_80_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd112_80_rootChecked s hmin (by omega)
  unfold Sd112_80_RootG at hr
  rw [scr_no Sd112_80_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd112_80_cutHit_sound hcut (Sd112_80_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd112_80_SD_eq (by decide +kernel) Sd112_80_ori_ok Sd112_80_cutHitH_sound Sd112_80_checked s hs _ hf.1 (Run.perm hf.2 (Sd112_80_ori_ok h))
theorem Sd112_80_noCircuit : Lower dom_d112_80 roots_d112_80 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd112_80_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd112_80_proper_failG Sd112_80_noRunFull
theorem low_d112_80 : Lower dom_d112_80 roots_d112_80 goalT 4 := Sd112_80_noCircuit

def dom_d80_80 : Nat := (18446462603027742720 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d80_80 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

theorem low_d80_80 : Lower dom_d80_80 roots_d80_80 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18446462598732840960 * 18446744073709551616 + 0), 80, 112)] (by decide +kernel) (by decide +kernel) low_d112_80

def dom_d64_64 : Nat := (18446744073709551615 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d64_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd64_64_pairsG : List (Nat × Nat) := [(69, 85), (69, 101), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 85), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 116), (88, 90), (88, 120), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
set_option maxRecDepth 100000 in
def Sd64_64_r1sG : List Nat := [69, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 88, 88, 89, 89, 89, 92, 92, 92, 96, 96, 97, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 102, 102, 102]
set_option maxRecDepth 100000 in
def Sd64_64_r2sG : List Nat := [85, 101, 86, 87, 103, 104, 105, 90, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 112, 85, 113, 86, 90, 114, 87, 91, 115, 85, 86, 116, 90, 120, 91, 93, 121, 93, 94, 124, 104, 112, 101, 105, 113, 106, 114, 103, 107, 115, 101, 108, 116, 103, 110, 118]
def Sd64_64_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd64_64_pool6G : List Nat := []
def Sd64_64_xsM : List Nat := roots_d64_64.map (· &&& dom_d64_64)
def Sd64_64_goalM : Nat := goalT &&& dom_d64_64
def Sd64_64_NN : Nat → Nat
  | 4 => 1
  | 5 => 3
  | 6 => 15
  | 7 => 9
  | 8 => 1
  | _ => 0
def Sd64_64_dictT : Nat → List Nat
  | 0 => [(14757395258967641292 * 18446744073709551616 + 0), (17361641481138401520 * 18446744073709551616 + 0), (18374966859414961920 * 18446744073709551616 + 0), (18446639210482933920 * 18446744073709551616 + 0), (18446744073709486080 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 0), (18446462603027742720 * 18446744073709551616 + 0), (18446742978476179200 * 18446744073709551616 + 0), (18446744069414584320 * 18446744073709551616 + 0), (18446462598732840960 * 18446744073709551616 + 0), (4294967295 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 0), (14757170082422194176 * 18446744073709551616 + 0), (281470681808895 * 18446744073709551616 + 0), (1085102592571150095 * 18446744073709551616 + 0), (3435973836 * 18446744073709551616 + 0), (18446744072850505728 * 18446744073709551616 + 0)]
  | _ => []
def Sd64_64_wireAt (i : Nat) : Nat := (Sd64_64_dictT (i / 64)).getD (i % 64) 0
def Sd64_64_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd64_64_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 0, 1, 6, 7, 8], [5, 0, 1, 2, 9, 4], [0, 1, 2, 6, 3, 8]]
  | _ => []
def Sd64_64_stT_L6 : Nat → List (List Nat)
  | 0 => [[10, 11, 12, 1, 2, 6], [11, 0, 1, 6, 7, 8], [13, 14, 11, 0, 2, 8], [13, 11, 12, 1, 2, 8], [10, 5, 0, 1, 2, 6, 8], [5, 0, 1, 2, 9, 6, 8], [15, 10, 11, 1, 2, 6], [13, 5, 0, 1, 2, 6, 8], [11, 1, 2, 6, 8, 16], [11, 0, 1, 2, 9, 4], [13, 5, 0, 1, 2, 8], [10, 14, 11, 0, 2, 6], [5, 0, 1, 2, 6, 8, 4], [10, 5, 0, 1, 2, 6], [10, 13, 11, 0, 1, 2]]
  | _ => []
def Sd64_64_stT_L7 : Nat → List (List Nat)
  | 0 => [[13, 11, 0, 1, 2, 8], [13, 11, 0, 1, 2, 6, 8], [11, 0, 1, 2, 6, 8, 4], [10, 11, 0, 1, 2, 6], [11, 12, 1, 2, 6, 8], [5, 0, 1, 2, 6, 8], [11, 0, 1, 2, 9, 6, 8], [10, 11, 0, 1, 2, 6, 8], [14, 11, 0, 2, 6, 8]]
  | _ => []
def Sd64_64_stT_L8 : Nat → List (List Nat)
  | 0 => [[11, 0, 1, 2, 6, 8]]
  | _ => []
def Sd64_64_stT : Nat → Nat → List (List Nat)
  | 4 => Sd64_64_stT_L4
  | 5 => Sd64_64_stT_L5
  | 6 => Sd64_64_stT_L6
  | 7 => Sd64_64_stT_L7
  | 8 => Sd64_64_stT_L8
  | _ => fun _ => []
def Sd64_64_SS (s j : Nat) : List Nat := ((Sd64_64_stT s (j / 64)).getD (j % 64) []).map Sd64_64_wireAt
def Sd64_64_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd64_64_SS s j).map (fun w => (w, projBit Sd64_64_r1sG w, projBit Sd64_64_r2sG w))
theorem Sd64_64_SD_eq (s j : Nat) :
    Sd64_64_SD s j = (Sd64_64_SS s j).map (fun w => (w, projBit Sd64_64_r1sG w, projBit Sd64_64_r2sG w)) := rfl
def Sd64_64_htAt (s i : Nat) : Nat := hk 0 (Sd64_64_SS s i)
def Sd64_64_BM : Nat → Nat
  | 4 => 2
  | 5 => 5
  | 6 => 23
  | 7 => 14
  | 8 => 2
  | _ => 1
def Sd64_64_btT_L4 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd64_64_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1]
  | _ => []
def Sd64_64_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 6, 6, 6, 7, 9, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 14, 14, 14, 15]
  | _ => []
def Sd64_64_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 5, 5, 6, 7]
  | _ => []
def Sd64_64_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd64_64_btT : Nat → Nat → List Nat
  | 4 => Sd64_64_btT_L4
  | 5 => Sd64_64_btT_L5
  | 6 => Sd64_64_btT_L6
  | 7 => Sd64_64_btT_L7
  | 8 => Sd64_64_btT_L8
  | _ => fun _ => []
def Sd64_64_btAt (s b : Nat) : Nat := (Sd64_64_btT s (b / 64)).getD (b % 64) 0
def Sd64_64_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd64_64_htAt s) (Sd64_64_NN s) h1 4 (Sd64_64_btAt s (h1 % Sd64_64_BM s))
def Sd64_64_idx (s : Nat) (zs : List Nat) : Nat := Sd64_64_idxH s (hk 0 zs)
def Sd64_64_hdT : Nat → List (Nat × Nat)
  | 0 => [(1162625539, 0), (7, 0), (1129366016, 0), (6, 0), (1381024257, 0), (786688, 0), (2, 0), (1162625538, 0), (1129366019, 0), (4, 0), (5, 0), (0, 0), (1129366017, 0), (1, 0), (83960320, 0), (524547, 0), (262401, 0), (1097985, 0), (803075, 0), (57600, 0), (73987, 0), (24833, 0), (1097984, 0), (1102081, 0), (57601, 0), (73985, 0), (3, 0), (1102083, 0), (1097987, 0), (803074, 0), (24832, 0), (524548, 0), (57603, 0), (73984, 0), (1102080, 0), (41219, 0)]
  | _ => []
def Sd64_64_CM : Nat → Nat
  | 5 => 16
  | 6 => 82
  | 7 => 19
  | _ => 1
def Sd64_64_cpT_L5 : Nat → List Nat
  | 0 => [354918924288, 6115352772609, 10467406970892, 13438480285705, 16168037711882, 5291791482884, 9363311230986, 11931423342601, 14593201340422, 8989599203337, 14421128380426, 16317729013776, 15638550806531, 1891834265601, 16614645825552, 8912952557576, 15465900408833, 8222224023559, 5462996811781, 8039073120262, 9848587943947, 7174863192065, 15060191412239, 7818215358465, 17524770537472, 7291241365507, 12016128425998, 2168344150018, 3216072310787, 10995385106445, 12253587832843]
  | _ => []
def Sd64_64_cpT_L6 : Nat → List Nat
  | 0 => [2610817859611, 287740395537, 317167370246, 1584101064732, 520323465232, 388575395861, 620765249551, 847814656006, 1167790243856, 1535218876426, 1797708316698, 2344610430986, 335188000771, 348995846153, 864932200471, 906058399768, 924584509465, 1175690674182, 1686429564933, 2638474117135, 143752036358, 1871963160597, 2239391793162, 1237097840658, 1950114054150, 2214705102863, 2407972274201, 1357719273482, 1396929921033, 3176976154630, 212039696393, 1061262524431, 1937950441481, 2872716689432, 1921675689995, 1153284505611, 1270594535450, 1343868567568, 2136721784833, 1446774374427, 1602358542341, 2647192436741, 2801104060445, 2906996736020, 3108338466842, 208122806278, 2214809960464, 2928393191425, 861739876370, 2229233516553, 568727175171, 1890493857807, 2703286730786, 2469305647130, 3108612341783, 456888090629, 1127705935877, 2707597033488, 240808034310, 2848780976144, 43419303939, 443964129296, 2441635889184, 771455320073]
  | 1 => [2266888601617, 69865308169, 1302407806981, 1099331338246, 370591268869, 309093597202, 477543727115, 1587843366918, 1935173615625, 2101032714262, 3202384068613, 643777298437, 1336958582794, 1557323579403, 3100616818694, 74953719819, 469532409872, 2931244072987, 524027756549, 774226706437, 1137645715480, 3203446603777, 198840483841, 1130342907907, 2562091188239, 586509189136, 2300359344160, 3061418491905, 82595479557, 2058933239834, 2424795627549, 131763470342, 3171476176926, 1411163488266, 2728393506834, 2839534829571, 2955442913311, 3266264104995, 2152874180617, 2922215243800, 2204283306013, 2047079546881, 2724882153477, 1921882456067, 2251380293663, 2543827091459, 3257737543689, 187849506832, 369651548180, 1429252997129, 1646270152721, 2013698785281, 1313480704018, 1839101378576, 2279826718733, 2127674867742, 2638483750945, 625120641042, 693475737606, 889711689746, 2050110980105, 130537029633, 344642551827, 1851982741533]
  | 2 => [2772613791757, 2038315483145, 2938599309325, 2315751063581, 2867291488269, 2436993515553, 2454544908294, 2856059469835, 1433852772371, 1634086944783, 1787789901834, 2235975729171, 565500444690, 2399757533214, 2624237010960, 2221891715085, 570076233750, 2935766646817, 725332525071, 1415330005017, 1782758637569, 2554110476312, 2921539108867, 3421927112713, 120787566598, 1052916908050, 2257515905055, 2759086178307, 3117024083984, 2714678788109, 2855292239896, 439277715466, 675003105296, 1042431737872, 1851823292441]
  | _ => []
def Sd64_64_cpT_L7 : Nat → List Nat
  | 0 => [1633726496777, 5292523388939, 8861474881547, 13599928483853, 8293547769867, 2473653108749, 3314173214731, 9300391624717, 9361835753498, 13409612922889, 5911911464973, 638674796555, 3014673760269, 4049594220555, 1140064269, 220343435277, 887908466701, 2699472470027, 9314047361035, 5664962248715, 11685897175046, 13687423631366, 5027112353818, 6133710454810, 303382200331, 6391018618906, 653829013530, 967632355334, 3774590746637, 7532937871386, 505987203085, 14158036926470, 8560070819851, 6471536738315, 10971404304395, 9032183185434, 11427156852749]
  | _ => []
def Sd64_64_cpT : Nat → Nat → List Nat
  | 5 => Sd64_64_cpT_L5
  | 6 => Sd64_64_cpT_L6
  | 7 => Sd64_64_cpT_L7
  | _ => fun _ => []
def Sd64_64_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 9, 12, 13, 15, 15, 17, 18, 21, 22, 23, 25, 27, 29, 31]
  | _ => []
def Sd64_64_cbT_L6 : Nat → List Nat
  | 0 => [0, 1, 1, 4, 5, 8, 12, 17, 20, 20, 23, 26, 27, 28, 30, 30, 31, 34, 35, 39, 41, 45, 48, 49, 50, 53, 55, 55, 58, 60, 63, 65, 66, 67, 68, 69, 70, 73, 75, 75, 79, 82, 86, 86, 88, 89, 92, 95, 97, 102, 103, 104, 105, 107, 111, 116, 119, 119, 121, 124, 125, 126, 129, 130]
  | 1 => [130, 131, 133, 135, 135, 136, 140, 140, 140, 143, 144, 146, 151, 152, 152, 157, 159, 159, 163]
  | _ => []
def Sd64_64_cbT_L7 : Nat → List Nat
  | 0 => [0, 4, 5, 10, 11, 14, 14, 15, 17, 19, 22, 24, 26, 26, 27, 30, 32, 33, 35, 37]
  | _ => []
def Sd64_64_cbT : Nat → Nat → List Nat
  | 5 => Sd64_64_cbT_L5
  | 6 => Sd64_64_cbT_L6
  | 7 => Sd64_64_cbT_L7
  | _ => fun _ => []
def Sd64_64_cbAt (s b : Nat) : Nat := (Sd64_64_cbT s (b / 64)).getD (b % 64) 0
def Sd64_64_cpAt (s i : Nat) : Nat := (Sd64_64_cpT s (i / 64)).getD (i % 64) 0
def Sd64_64_cvAt (k : Nat) : Nat :=
  let e := (Sd64_64_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd64_64_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d65_65 roots_d65_65 7 s ws hint
  | 1 => checkCutEntry dom_d66_66 roots_d66_66 7 s ws hint
  | 2 => checkCutEntry dom_d68_68 roots_d68_68 6 s ws hint
  | 3 => checkCutEntry dom_d72_64 roots_d72_64 7 s ws hint
  | 4 => checkCutEntry dom_d69_64 roots_d69_64 5 s ws hint
  | 5 => checkCutEntry dom_d70_68 roots_d70_68 5 s ws hint
  | 6 => checkCutEntry dom_d80_80 roots_d80_80 5 s ws hint
  | 7 => checkCutEntry dom_d112_80 roots_d112_80 4 s ws hint
  | _ => false
def Sd64_64_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd64_64_cpAt s) (fun k => Sd64_64_checkCutByIdx s ws (Sd64_64_cvAt k)) (h1 / Sd64_64_CM s) 12
    (Sd64_64_cbAt s (h1 % Sd64_64_CM s)) (Sd64_64_cbAt s (h1 % Sd64_64_CM s + 1))
def Sd64_64_cutHit (s : Nat) (ws : List Nat) : Bool := Sd64_64_cutHitH s (hk 0 ws) ws
theorem Sd64_64_cutHitH_sound {u ys} (h : Sd64_64_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d64_64 Sd64_64_goalM u ys := by
  unfold Sd64_64_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd64_64_checkCutByIdx u ys (Sd64_64_cvAt k) = true := hk1
  unfold Sd64_64_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d66_66 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d68_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d72_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_64 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_68 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d80_80 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d112_80 _ hc
  · contradiction
theorem Sd64_64_cutHit_sound {u ys} (h : Sd64_64_cutHit u ys = true) : ¬ RunD dom_d64_64 Sd64_64_goalM u ys := Sd64_64_cutHitH_sound h
def Sd64_64_symsG : List (List (Nat × Nat)) := []
theorem Sd64_64_symsG_ok : Sd64_64_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d64_64 == dom_d64_64) && (applyMoves ms Sd64_64_goalM == Sd64_64_goalM)) = true := by decide +kernel
def Sd64_64_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd64_64_xsG : List Nat := []
def Sd64_64_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd64_64_symsG cz (hk 0 cz)
def Sd64_64_oriC (zs : List Nat) : List Nat := capply dom_d64_64 Sd64_64_goalM (csel (ckeys Sd64_64_xsG Sd64_64_goalM zs) Sd64_64_netG) zs
def Sd64_64_ori (zs : List Nat) : List Nat := Sd64_64_oriP (Sd64_64_oriC zs)
theorem Sd64_64_ori_ok {u ys} (h : RunD dom_d64_64 Sd64_64_goalM u ys) : RunD dom_d64_64 Sd64_64_goalM u (Sd64_64_ori ys) :=
  pickMin_runD 0 (Sd64_64_oriC ys) (capply_runD (csel (ckeys Sd64_64_xsG Sd64_64_goalM ys) Sd64_64_netG) ys h) Sd64_64_symsG (Sd64_64_oriC ys) (hk 0 (Sd64_64_oriC ys)) Sd64_64_symsG_ok (capply_runD (csel (ckeys Sd64_64_xsG Sd64_64_goalM ys) Sd64_64_netG) ys h)
def Sd64_64_Z (s : Nat) := bar dom_d64_64 Sd64_64_goalM Sd64_64_pairsG Sd64_64_r1sG Sd64_64_r2sG Sd64_64_mpG Sd64_64_SD Sd64_64_SS Sd64_64_NN Sd64_64_htAt Sd64_64_idxH Sd64_64_ori 0 Sd64_64_pool6G Sd64_64_cutHitH s
theorem Sd64_64_z0 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 0 i = true := by omega
theorem Sd64_64_z1 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 1 i = true := by omega
theorem Sd64_64_z2 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 2 i = true := by omega
theorem Sd64_64_z3 : ∀ i, 0 ≤ i → i < 0 → Sd64_64_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_64_z4 : ∀ i, 0 ≤ i → i < 1 → Sd64_64_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd64_64_Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_64_z5 : ∀ i, 0 ≤ i → i < 3 → Sd64_64_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd64_64_Z 5) 3 0 = true)
theorem Sd64_64_z6_0 : span (Sd64_64_Z 6) 4 0 = true := by decide +kernel
theorem Sd64_64_z6_1 : span (Sd64_64_Z 6) 4 4 = true := by decide +kernel
theorem Sd64_64_z6_2 : span (Sd64_64_Z 6) 4 8 = true := by decide +kernel
theorem Sd64_64_z6_3 : span (Sd64_64_Z 6) 3 12 = true := by decide +kernel
theorem Sd64_64_z6 : ∀ i, 0 ≤ i → i < 15 → Sd64_64_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd64_64_z6_0 i (by omega) (by omega) else span_ok Sd64_64_z6_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd64_64_z6_2 i (by omega) (by omega) else span_ok Sd64_64_z6_3 i (by omega) (by omega)))
theorem Sd64_64_z7_0 : span (Sd64_64_Z 7) 4 0 = true := by decide +kernel
theorem Sd64_64_z7_1 : span (Sd64_64_Z 7) 4 4 = true := by decide +kernel
theorem Sd64_64_z7_2 : span (Sd64_64_Z 7) 1 8 = true := by decide +kernel
theorem Sd64_64_z7 : ∀ i, 0 ≤ i → i < 9 → Sd64_64_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd64_64_z7_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd64_64_z7_1 i (by omega) (by omega) else span_ok Sd64_64_z7_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_64_z8 : ∀ i, 0 ≤ i → i < 1 → Sd64_64_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd64_64_Z 8) 1 0 = true)
theorem Sd64_64_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd64_64_NN s, Sd64_64_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd64_64_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd64_64_z8 i (Nat.zero_le i) hi
def Sd64_64_RootG (s : Nat) : Bool :=
  scr dom_d64_64 Sd64_64_goalM s Sd64_64_pool6G Sd64_64_xsM || Sd64_64_cutHit s (Sd64_64_ori Sd64_64_xsM) || found Sd64_64_SS Sd64_64_NN Sd64_64_idx s (Sd64_64_ori Sd64_64_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd64_64_rootChecked : span Sd64_64_RootG 4 5 = true := by decide +kernel
theorem Sd64_64_proper_failG : ∀ zs ∈ Sd64_64_xsM.sublists, zs ≠ Sd64_64_xsM → unorientedCov Sd64_64_pairsG zs = false := by decide +kernel
theorem Sd64_64_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d64_64 Sd64_64_goalM s Sd64_64_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd64_64_rootChecked s hmin (by omega)
  unfold Sd64_64_RootG at hr
  rw [scr_no Sd64_64_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd64_64_cutHit_sound hcut (Sd64_64_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd64_64_SD_eq (by decide +kernel) Sd64_64_ori_ok Sd64_64_cutHitH_sound Sd64_64_checked s hs _ hf.1 (Run.perm hf.2 (Sd64_64_ori_ok h))
theorem Sd64_64_noCircuit : Lower dom_d64_64 roots_d64_64 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd64_64_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd64_64_proper_failG Sd64_64_noRunFull
theorem low_d64_64 : Lower dom_d64_64 roots_d64_64 goalT 9 := Sd64_64_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((18446744073709551615 * 18446744073709551616 + 0), 21, 85)] (by decide +kernel) (by decide +kernel) low_d64_64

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_108085__k10_aux

theorem PEqualNP.Outside.V_meta_108085__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388344123795429311605731491840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388344123795429311605731491840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108085__k10_aux.upper, PEqualNP.Outside.V_meta_108085__k10_aux.lower⟩
