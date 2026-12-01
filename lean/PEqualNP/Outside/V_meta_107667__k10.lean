import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_107667__k10_aux

def tabT : ℕ := 0xfffefffefffc0000 * 2 ^ 64 + 0xfff8000000000000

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

def dom_d15_8 : Nat := (72058693566333184 * 18446744073709551616 + 72058693566333184)
set_option maxRecDepth 100000 in
def roots_d15_8 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_8_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (40, 104), (72, 88), (72, 104)]
set_option maxRecDepth 100000 in
def Sd15_8_r1sG : List Nat := [24, 24, 40, 40, 72, 72]
set_option maxRecDepth 100000 in
def Sd15_8_r2sG : List Nat := [56, 88, 56, 104, 88, 104]
def Sd15_8_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_8_pool6G : List Nat := []
def Sd15_8_xsM : List Nat := roots_d15_8.map (· &&& dom_d15_8)
def Sd15_8_goalM : Nat := goalT &&& dom_d15_8
def Sd15_8_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_8_dictT : Nat → List Nat
  | 0 => [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72058693549555712 * 18446744073709551616 + 72058693549555712), (72058693566333184 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_8_wireAt (i : Nat) : Nat := (Sd15_8_dictT (i / 64)).getD (i % 64) 0
def Sd15_8_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_8_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_8_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_8_stT_L2
  | 3 => Sd15_8_stT_L3
  | _ => fun _ => []
def Sd15_8_SS (s j : Nat) : List Nat := ((Sd15_8_stT s (j / 64)).getD (j % 64) []).map Sd15_8_wireAt
def Sd15_8_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_8_SS s j).map (fun w => (w, projBit Sd15_8_r1sG w, projBit Sd15_8_r2sG w))
theorem Sd15_8_SD_eq (s j : Nat) :
    Sd15_8_SD s j = (Sd15_8_SS s j).map (fun w => (w, projBit Sd15_8_r1sG w, projBit Sd15_8_r2sG w)) := rfl
def Sd15_8_htAt (s i : Nat) : Nat := hk 0 (Sd15_8_SS s i)
def Sd15_8_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_8_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_8_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_8_btT : Nat → Nat → List Nat
  | 2 => Sd15_8_btT_L2
  | 3 => Sd15_8_btT_L3
  | _ => fun _ => []
def Sd15_8_btAt (s b : Nat) : Nat := (Sd15_8_btT s (b / 64)).getD (b % 64) 0
def Sd15_8_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_8_htAt s) (Sd15_8_NN s) h1 4 (Sd15_8_btAt s (h1 % Sd15_8_BM s))
def Sd15_8_idx (s : Nat) (zs : List Nat) : Nat := Sd15_8_idxH s (hk 0 zs)
def Sd15_8_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_8_CM : Nat → Nat
  | _ => 1
def Sd15_8_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_8_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_8_cbAt (s b : Nat) : Nat := (Sd15_8_cbT s (b / 64)).getD (b % 64) 0
def Sd15_8_cpAt (s i : Nat) : Nat := (Sd15_8_cpT s (i / 64)).getD (i % 64) 0
def Sd15_8_cvAt (k : Nat) : Nat :=
  let e := (Sd15_8_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_8_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_8_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_8_cpAt s) (fun k => Sd15_8_checkCutByIdx s ws (Sd15_8_cvAt k)) (h1 / Sd15_8_CM s) 12
    (Sd15_8_cbAt s (h1 % Sd15_8_CM s)) (Sd15_8_cbAt s (h1 % Sd15_8_CM s + 1))
def Sd15_8_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_8_cutHitH s (hk 0 ws) ws
theorem Sd15_8_cutHitH_sound {u ys} (h : Sd15_8_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_8 Sd15_8_goalM u ys := by
  unfold Sd15_8_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_8_checkCutByIdx u ys (Sd15_8_cvAt k) = true := hk1
  unfold Sd15_8_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_8_cutHit_sound {u ys} (h : Sd15_8_cutHit u ys = true) : ¬ RunD dom_d15_8 Sd15_8_goalM u ys := Sd15_8_cutHitH_sound h
def Sd15_8_symsG : List (List (Nat × Nat)) := []
theorem Sd15_8_symsG_ok : Sd15_8_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_8 == dom_d15_8) && (applyMoves ms Sd15_8_goalM == Sd15_8_goalM)) = true := by decide +kernel
def Sd15_8_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_8_xsG : List Nat := [(72057594054705152 * 18446744073709551616 + 72057594054705152), (72058693549555712 * 18446744073709551616 + 72058693549555712), (72058693566333184 * 18446744073709551616 + 0)]
def Sd15_8_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_8_symsG cz (hk 0 cz)
def Sd15_8_oriC (zs : List Nat) : List Nat := capply dom_d15_8 Sd15_8_goalM (csel (ckeys Sd15_8_xsG Sd15_8_goalM zs) Sd15_8_netG) zs
def Sd15_8_ori (zs : List Nat) : List Nat := Sd15_8_oriP (Sd15_8_oriC zs)
theorem Sd15_8_ori_ok {u ys} (h : RunD dom_d15_8 Sd15_8_goalM u ys) : RunD dom_d15_8 Sd15_8_goalM u (Sd15_8_ori ys) :=
  pickMin_runD 0 (Sd15_8_oriC ys) (capply_runD (csel (ckeys Sd15_8_xsG Sd15_8_goalM ys) Sd15_8_netG) ys h) Sd15_8_symsG (Sd15_8_oriC ys) (hk 0 (Sd15_8_oriC ys)) Sd15_8_symsG_ok (capply_runD (csel (ckeys Sd15_8_xsG Sd15_8_goalM ys) Sd15_8_netG) ys h)
def Sd15_8_Z (s : Nat) := bar dom_d15_8 Sd15_8_goalM Sd15_8_pairsG Sd15_8_r1sG Sd15_8_r2sG Sd15_8_mpG Sd15_8_SD Sd15_8_SS Sd15_8_NN Sd15_8_htAt Sd15_8_idxH Sd15_8_ori 0 Sd15_8_pool6G Sd15_8_cutHitH s
theorem Sd15_8_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_8_Z 0 i = true := by omega
theorem Sd15_8_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_8_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_8_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_8_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_8_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_8_Z 3) 1 0 = true)
theorem Sd15_8_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_8_NN s, Sd15_8_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_8_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_8_z3 i (Nat.zero_le i) hi
def Sd15_8_RootG (s : Nat) : Bool :=
  scr dom_d15_8 Sd15_8_goalM s Sd15_8_pool6G Sd15_8_xsM || Sd15_8_cutHit s (Sd15_8_ori Sd15_8_xsM) || found Sd15_8_SS Sd15_8_NN Sd15_8_idx s (Sd15_8_ori Sd15_8_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_8_rootChecked : span Sd15_8_RootG 2 2 = true := by decide +kernel
theorem Sd15_8_proper_failG : ∀ zs ∈ Sd15_8_xsM.sublists, zs ≠ Sd15_8_xsM → unorientedCov Sd15_8_pairsG zs = false := by decide +kernel
theorem Sd15_8_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_8 Sd15_8_goalM s Sd15_8_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_8_rootChecked s hmin (by omega)
  unfold Sd15_8_RootG at hr
  rw [scr_no Sd15_8_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_8_cutHit_sound hcut (Sd15_8_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_8_SD_eq (by decide +kernel) Sd15_8_ori_ok Sd15_8_cutHitH_sound Sd15_8_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_8_ori_ok h))
theorem Sd15_8_noCircuit : Lower dom_d15_8 roots_d15_8 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_8_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_8_proper_failG Sd15_8_noRunFull
theorem low_d15_8 : Lower dom_d15_8 roots_d15_8 goalT 4 := Sd15_8_noCircuit

def dom_d7_0 : Nat := (72340172838076673 * 18446744073709551616 + 72340172838076673)
set_option maxRecDepth 100000 in
def roots_d7_0 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_0 : Lower dom_d7_0 roots_d7_0 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((72058693566333184 * 18446744073709551616 + 72058693566333184), 48, 56)] (by decide +kernel) (by decide +kernel) low_d15_8

def dom_d15_10 : Nat := (288234774265332736 * 18446744073709551616 + 288234774265332736)
set_option maxRecDepth 100000 in
def roots_d15_10 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_10_pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (42, 106), (74, 90), (74, 106)]
set_option maxRecDepth 100000 in
def Sd15_10_r1sG : List Nat := [26, 26, 42, 42, 74, 74]
set_option maxRecDepth 100000 in
def Sd15_10_r2sG : List Nat := [58, 90, 58, 106, 90, 106]
def Sd15_10_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_10_pool6G : List Nat := []
def Sd15_10_xsM : List Nat := roots_d15_10.map (· &&& dom_d15_10)
def Sd15_10_goalM : Nat := goalT &&& dom_d15_10
def Sd15_10_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_10_dictT : Nat → List Nat
  | 0 => [(288230376218820608 * 18446744073709551616 + 288230376218820608), (288234774198222848 * 18446744073709551616 + 288234774198222848), (288234774265332736 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_10_wireAt (i : Nat) : Nat := (Sd15_10_dictT (i / 64)).getD (i % 64) 0
def Sd15_10_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_10_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_10_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_10_stT_L2
  | 3 => Sd15_10_stT_L3
  | _ => fun _ => []
def Sd15_10_SS (s j : Nat) : List Nat := ((Sd15_10_stT s (j / 64)).getD (j % 64) []).map Sd15_10_wireAt
def Sd15_10_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_10_SS s j).map (fun w => (w, projBit Sd15_10_r1sG w, projBit Sd15_10_r2sG w))
theorem Sd15_10_SD_eq (s j : Nat) :
    Sd15_10_SD s j = (Sd15_10_SS s j).map (fun w => (w, projBit Sd15_10_r1sG w, projBit Sd15_10_r2sG w)) := rfl
def Sd15_10_htAt (s i : Nat) : Nat := hk 0 (Sd15_10_SS s i)
def Sd15_10_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_10_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_10_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd15_10_btT : Nat → Nat → List Nat
  | 2 => Sd15_10_btT_L2
  | 3 => Sd15_10_btT_L3
  | _ => fun _ => []
def Sd15_10_btAt (s b : Nat) : Nat := (Sd15_10_btT s (b / 64)).getD (b % 64) 0
def Sd15_10_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_10_htAt s) (Sd15_10_NN s) h1 4 (Sd15_10_btAt s (h1 % Sd15_10_BM s))
def Sd15_10_idx (s : Nat) (zs : List Nat) : Nat := Sd15_10_idxH s (hk 0 zs)
def Sd15_10_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_10_CM : Nat → Nat
  | _ => 1
def Sd15_10_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_10_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_10_cbAt (s b : Nat) : Nat := (Sd15_10_cbT s (b / 64)).getD (b % 64) 0
def Sd15_10_cpAt (s i : Nat) : Nat := (Sd15_10_cpT s (i / 64)).getD (i % 64) 0
def Sd15_10_cvAt (k : Nat) : Nat :=
  let e := (Sd15_10_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_10_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_10_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_10_cpAt s) (fun k => Sd15_10_checkCutByIdx s ws (Sd15_10_cvAt k)) (h1 / Sd15_10_CM s) 12
    (Sd15_10_cbAt s (h1 % Sd15_10_CM s)) (Sd15_10_cbAt s (h1 % Sd15_10_CM s + 1))
def Sd15_10_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_10_cutHitH s (hk 0 ws) ws
theorem Sd15_10_cutHitH_sound {u ys} (h : Sd15_10_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_10 Sd15_10_goalM u ys := by
  unfold Sd15_10_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_10_checkCutByIdx u ys (Sd15_10_cvAt k) = true := hk1
  unfold Sd15_10_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_10_cutHit_sound {u ys} (h : Sd15_10_cutHit u ys = true) : ¬ RunD dom_d15_10 Sd15_10_goalM u ys := Sd15_10_cutHitH_sound h
def Sd15_10_symsG : List (List (Nat × Nat)) := []
theorem Sd15_10_symsG_ok : Sd15_10_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_10 == dom_d15_10) && (applyMoves ms Sd15_10_goalM == Sd15_10_goalM)) = true := by decide +kernel
def Sd15_10_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_10_xsG : List Nat := [(288230376218820608 * 18446744073709551616 + 288230376218820608), (288234774198222848 * 18446744073709551616 + 288234774198222848), (288234774265332736 * 18446744073709551616 + 0)]
def Sd15_10_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_10_symsG cz (hk 0 cz)
def Sd15_10_oriC (zs : List Nat) : List Nat := capply dom_d15_10 Sd15_10_goalM (csel (ckeys Sd15_10_xsG Sd15_10_goalM zs) Sd15_10_netG) zs
def Sd15_10_ori (zs : List Nat) : List Nat := Sd15_10_oriP (Sd15_10_oriC zs)
theorem Sd15_10_ori_ok {u ys} (h : RunD dom_d15_10 Sd15_10_goalM u ys) : RunD dom_d15_10 Sd15_10_goalM u (Sd15_10_ori ys) :=
  pickMin_runD 0 (Sd15_10_oriC ys) (capply_runD (csel (ckeys Sd15_10_xsG Sd15_10_goalM ys) Sd15_10_netG) ys h) Sd15_10_symsG (Sd15_10_oriC ys) (hk 0 (Sd15_10_oriC ys)) Sd15_10_symsG_ok (capply_runD (csel (ckeys Sd15_10_xsG Sd15_10_goalM ys) Sd15_10_netG) ys h)
def Sd15_10_Z (s : Nat) := bar dom_d15_10 Sd15_10_goalM Sd15_10_pairsG Sd15_10_r1sG Sd15_10_r2sG Sd15_10_mpG Sd15_10_SD Sd15_10_SS Sd15_10_NN Sd15_10_htAt Sd15_10_idxH Sd15_10_ori 0 Sd15_10_pool6G Sd15_10_cutHitH s
theorem Sd15_10_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_10_Z 0 i = true := by omega
theorem Sd15_10_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_10_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_10_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_10_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_10_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_10_Z 3) 1 0 = true)
theorem Sd15_10_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_10_NN s, Sd15_10_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_10_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_10_z3 i (Nat.zero_le i) hi
def Sd15_10_RootG (s : Nat) : Bool :=
  scr dom_d15_10 Sd15_10_goalM s Sd15_10_pool6G Sd15_10_xsM || Sd15_10_cutHit s (Sd15_10_ori Sd15_10_xsM) || found Sd15_10_SS Sd15_10_NN Sd15_10_idx s (Sd15_10_ori Sd15_10_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_10_rootChecked : span Sd15_10_RootG 2 2 = true := by decide +kernel
theorem Sd15_10_proper_failG : ∀ zs ∈ Sd15_10_xsM.sublists, zs ≠ Sd15_10_xsM → unorientedCov Sd15_10_pairsG zs = false := by decide +kernel
theorem Sd15_10_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_10 Sd15_10_goalM s Sd15_10_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_10_rootChecked s hmin (by omega)
  unfold Sd15_10_RootG at hr
  rw [scr_no Sd15_10_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_10_cutHit_sound hcut (Sd15_10_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_10_SD_eq (by decide +kernel) Sd15_10_ori_ok Sd15_10_cutHitH_sound Sd15_10_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_10_ori_ok h))
theorem Sd15_10_noCircuit : Lower dom_d15_10 roots_d15_10 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_10_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_10_proper_failG Sd15_10_noRunFull
theorem low_d15_10 : Lower dom_d15_10 roots_d15_10 goalT 4 := Sd15_10_noCircuit

def dom_d7_2 : Nat := (289360691352306692 * 18446744073709551616 + 289360691352306692)
set_option maxRecDepth 100000 in
def roots_d7_2 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_2 : Lower dom_d7_2 roots_d7_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((288234774265332736 * 18446744073709551616 + 288234774265332736), 50, 58)] (by decide +kernel) (by decide +kernel) low_d15_10

def dom_d37_32 : Nat := (361700864106168320 * 18446744073709551616 + 361700864106168320)
set_option maxRecDepth 100000 in
def roots_d37_32 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd37_32_pairsG : List (Nat × Nat) := [(34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (96, 98), (96, 104), (112, 114), (112, 120)]
set_option maxRecDepth 100000 in
def Sd37_32_r1sG : List Nat := [34, 40, 40, 42, 42, 48, 50, 50, 96, 96, 112, 112]
set_option maxRecDepth 100000 in
def Sd37_32_r2sG : List Nat := [98, 56, 104, 58, 106, 56, 58, 114, 98, 104, 114, 120]
def Sd37_32_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd37_32_pool6G : List Nat := []
def Sd37_32_xsM : List Nat := roots_d37_32.map (· &&& dom_d37_32)
def Sd37_32_goalM : Nat := goalT &&& dom_d37_32
def Sd37_32_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd37_32_dictT : Nat → List Nat
  | 0 => [(289360691284934656 * 18446744073709551616 + 289360691284934656), (360293467747778560 * 18446744073709551616 + 360293467747778560), (361695345073192960 * 18446744073709551616 + 361695345073192960), (361700864106168320 * 18446744073709551616 + 0)]
  | _ => []
def Sd37_32_wireAt (i : Nat) : Nat := (Sd37_32_dictT (i / 64)).getD (i % 64) 0
def Sd37_32_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd37_32_stT : Nat → Nat → List (List Nat)
  | 3 => Sd37_32_stT_L3
  | _ => fun _ => []
def Sd37_32_SS (s j : Nat) : List Nat := ((Sd37_32_stT s (j / 64)).getD (j % 64) []).map Sd37_32_wireAt
def Sd37_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd37_32_SS s j).map (fun w => (w, projBit Sd37_32_r1sG w, projBit Sd37_32_r2sG w))
theorem Sd37_32_SD_eq (s j : Nat) :
    Sd37_32_SD s j = (Sd37_32_SS s j).map (fun w => (w, projBit Sd37_32_r1sG w, projBit Sd37_32_r2sG w)) := rfl
def Sd37_32_htAt (s i : Nat) : Nat := hk 0 (Sd37_32_SS s i)
def Sd37_32_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd37_32_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd37_32_btT : Nat → Nat → List Nat
  | 3 => Sd37_32_btT_L3
  | _ => fun _ => []
def Sd37_32_btAt (s b : Nat) : Nat := (Sd37_32_btT s (b / 64)).getD (b % 64) 0
def Sd37_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd37_32_htAt s) (Sd37_32_NN s) h1 4 (Sd37_32_btAt s (h1 % Sd37_32_BM s))
def Sd37_32_idx (s : Nat) (zs : List Nat) : Nat := Sd37_32_idxH s (hk 0 zs)
def Sd37_32_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd37_32_CM : Nat → Nat
  | _ => 1
def Sd37_32_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd37_32_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd37_32_cbAt (s b : Nat) : Nat := (Sd37_32_cbT s (b / 64)).getD (b % 64) 0
def Sd37_32_cpAt (s i : Nat) : Nat := (Sd37_32_cpT s (i / 64)).getD (i % 64) 0
def Sd37_32_cvAt (k : Nat) : Nat :=
  let e := (Sd37_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd37_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd37_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd37_32_cpAt s) (fun k => Sd37_32_checkCutByIdx s ws (Sd37_32_cvAt k)) (h1 / Sd37_32_CM s) 12
    (Sd37_32_cbAt s (h1 % Sd37_32_CM s)) (Sd37_32_cbAt s (h1 % Sd37_32_CM s + 1))
def Sd37_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd37_32_cutHitH s (hk 0 ws) ws
theorem Sd37_32_cutHitH_sound {u ys} (h : Sd37_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d37_32 Sd37_32_goalM u ys := by
  unfold Sd37_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd37_32_checkCutByIdx u ys (Sd37_32_cvAt k) = true := hk1
  unfold Sd37_32_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd37_32_cutHit_sound {u ys} (h : Sd37_32_cutHit u ys = true) : ¬ RunD dom_d37_32 Sd37_32_goalM u ys := Sd37_32_cutHitH_sound h
def Sd37_32_symsG : List (List (Nat × Nat)) := [[((225176545447116 * 18446744073709551616 + 225176545447116), 14), (18374966859414961920, 56)]]
theorem Sd37_32_symsG_ok : Sd37_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d37_32 == dom_d37_32) && (applyMoves ms Sd37_32_goalM == Sd37_32_goalM)) = true := by decide +kernel
def Sd37_32_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd37_32_xsG : List Nat := []
def Sd37_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd37_32_symsG cz (hk 0 cz)
def Sd37_32_oriC (zs : List Nat) : List Nat := capply dom_d37_32 Sd37_32_goalM (csel (ckeys Sd37_32_xsG Sd37_32_goalM zs) Sd37_32_netG) zs
def Sd37_32_ori (zs : List Nat) : List Nat := Sd37_32_oriP (Sd37_32_oriC zs)
theorem Sd37_32_ori_ok {u ys} (h : RunD dom_d37_32 Sd37_32_goalM u ys) : RunD dom_d37_32 Sd37_32_goalM u (Sd37_32_ori ys) :=
  pickMin_runD 0 (Sd37_32_oriC ys) (capply_runD (csel (ckeys Sd37_32_xsG Sd37_32_goalM ys) Sd37_32_netG) ys h) Sd37_32_symsG (Sd37_32_oriC ys) (hk 0 (Sd37_32_oriC ys)) Sd37_32_symsG_ok (capply_runD (csel (ckeys Sd37_32_xsG Sd37_32_goalM ys) Sd37_32_netG) ys h)
def Sd37_32_Z (s : Nat) := bar dom_d37_32 Sd37_32_goalM Sd37_32_pairsG Sd37_32_r1sG Sd37_32_r2sG Sd37_32_mpG Sd37_32_SD Sd37_32_SS Sd37_32_NN Sd37_32_htAt Sd37_32_idxH Sd37_32_ori 0 Sd37_32_pool6G Sd37_32_cutHitH s
theorem Sd37_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd37_32_Z 0 i = true := by omega
theorem Sd37_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd37_32_Z 1 i = true := by omega
theorem Sd37_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd37_32_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_32_z3 : ∀ i, 0 ≤ i → i < 1 → Sd37_32_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd37_32_Z 3) 1 0 = true)
theorem Sd37_32_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd37_32_NN s, Sd37_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd37_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd37_32_z3 i (Nat.zero_le i) hi
def Sd37_32_RootG (s : Nat) : Bool :=
  scr dom_d37_32 Sd37_32_goalM s Sd37_32_pool6G Sd37_32_xsM || Sd37_32_cutHit s (Sd37_32_ori Sd37_32_xsM) || found Sd37_32_SS Sd37_32_NN Sd37_32_idx s (Sd37_32_ori Sd37_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd37_32_rootChecked : span Sd37_32_RootG 1 3 = true := by decide +kernel
theorem Sd37_32_proper_failG : ∀ zs ∈ Sd37_32_xsM.sublists, zs ≠ Sd37_32_xsM → unorientedCov Sd37_32_pairsG zs = false := by decide +kernel
theorem Sd37_32_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d37_32 Sd37_32_goalM s Sd37_32_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd37_32_rootChecked s hmin (by omega)
  unfold Sd37_32_RootG at hr
  rw [scr_no Sd37_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd37_32_cutHit_sound hcut (Sd37_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd37_32_SD_eq (by decide +kernel) Sd37_32_ori_ok Sd37_32_cutHitH_sound Sd37_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd37_32_ori_ok h))
theorem Sd37_32_noCircuit : Lower dom_d37_32 roots_d37_32 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd37_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd37_32_proper_failG Sd37_32_noRunFull
theorem low_d37_32 : Lower dom_d37_32 roots_d37_32 goalT 4 := Sd37_32_noCircuit

def dom_d21_16 : Nat := (361695345157406720 * 18446744073709551616 + 361695345157406720)
set_option maxRecDepth 100000 in
def roots_d21_16 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d21_16 : List (Nat × Nat) := [((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d21_16 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d21_16 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d21_16 : Lower dom_d21_16 roots_d21_16 goalT 4 :=
  lower_iso isoMv_d21_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d21_16

def dom_d5_0 : Nat := (361700864190383365 * 18446744073709551616 + 361700864190383365)
set_option maxRecDepth 100000 in
def roots_d5_0 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_0_pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 82), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 82), (80, 88), (96, 98), (96, 104), (112, 114), (112, 120)]
set_option maxRecDepth 100000 in
def Sd5_0_r1sG : List Nat := [18, 24, 24, 26, 26, 34, 40, 40, 42, 42, 48, 50, 50, 66, 66, 72, 72, 74, 74, 80, 80, 96, 96, 112, 112]
set_option maxRecDepth 100000 in
def Sd5_0_r2sG : List Nat := [82, 56, 88, 58, 90, 98, 56, 104, 58, 106, 56, 58, 114, 82, 98, 88, 104, 90, 106, 82, 88, 98, 104, 114, 120]
def Sd5_0_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd5_0_pool6G : List Nat := []
def Sd5_0_xsM : List Nat := roots_d5_0.map (· &&& dom_d5_0)
def Sd5_0_goalM : Nat := goalT &&& dom_d5_0
def Sd5_0_NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd5_0_dictT : Nat → List Nat
  | 0 => [(5519032976645 * 18446744073709551616 + 5519032976645), (289360691352306692 * 18446744073709551616 + 289360691352306692), (360293467831665920 * 18446744073709551616 + 360293467831665920), (361700864106168320 * 18446744073709551616 + 361700864106168320), (361700864190383365 * 18446744073709551616 + 0), 361700864190383365, (361695345157406720 * 18446744073709551616 + 361695345157406720), (361695345157406720 * 18446744073709551616 + 0), (361695345073192960 * 18446744073709551616 + 361695345073192960)]
  | _ => []
def Sd5_0_wireAt (i : Nat) : Nat := (Sd5_0_dictT (i / 64)).getD (i % 64) 0
def Sd5_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 1, 2, 6, 3], [1, 2, 7, 6, 3, 4], [1, 2, 8, 6, 3, 4], [5, 1, 2, 6, 3, 4]]
  | _ => []
def Sd5_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 6, 3, 4]]
  | _ => []
def Sd5_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd5_0_stT_L5
  | 6 => Sd5_0_stT_L6
  | _ => fun _ => []
def Sd5_0_SS (s j : Nat) : List Nat := ((Sd5_0_stT s (j / 64)).getD (j % 64) []).map Sd5_0_wireAt
def Sd5_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_0_SS s j).map (fun w => (w, projBit Sd5_0_r1sG w, projBit Sd5_0_r2sG w))
theorem Sd5_0_SD_eq (s j : Nat) :
    Sd5_0_SD s j = (Sd5_0_SS s j).map (fun w => (w, projBit Sd5_0_r1sG w, projBit Sd5_0_r2sG w)) := rfl
def Sd5_0_htAt (s i : Nat) : Nat := hk 0 (Sd5_0_SS s i)
def Sd5_0_BM : Nat → Nat
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd5_0_btT_L5 : Nat → List Nat
  | 0 => [0, 3, 3, 3, 3, 4, 4, 4]
  | _ => []
def Sd5_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_0_btT : Nat → Nat → List Nat
  | 5 => Sd5_0_btT_L5
  | 6 => Sd5_0_btT_L6
  | _ => fun _ => []
def Sd5_0_btAt (s b : Nat) : Nat := (Sd5_0_btT s (b / 64)).getD (b % 64) 0
def Sd5_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_0_htAt s) (Sd5_0_NN s) h1 4 (Sd5_0_btAt s (h1 % Sd5_0_BM s))
def Sd5_0_idx (s : Nat) (zs : List Nat) : Nat := Sd5_0_idxH s (hk 0 zs)
def Sd5_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (4, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd5_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd5_0_cpT_L4 : Nat → List Nat
  | 0 => [10983562805249, 30761977708546, 2961526489088, 39594092724225, 67286842081283]
  | _ => []
def Sd5_0_cpT_L5 : Nat → List Nat
  | 0 => [13502821236738, 19217430478850, 5458329075714, 20738750676996, 1007962161152, 8141061816322, 11597887832068, 13975312662528, 15458551726084, 16485137842180, 4943727165442, 7248138338308, 3665627316228, 19152913170434, 24326407258114, 12194348728320, 17552968712194, 8389630230530, 19455992725506, 10052703944707]
  | _ => []
def Sd5_0_cpT : Nat → Nat → List Nat
  | 4 => Sd5_0_cpT_L4
  | 5 => Sd5_0_cpT_L5
  | _ => fun _ => []
def Sd5_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 5, 5]
  | _ => []
def Sd5_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 10, 12, 12, 12, 13, 15, 17, 19, 20]
  | _ => []
def Sd5_0_cbT : Nat → Nat → List Nat
  | 4 => Sd5_0_cbT_L4
  | 5 => Sd5_0_cbT_L5
  | _ => fun _ => []
def Sd5_0_cbAt (s b : Nat) : Nat := (Sd5_0_cbT s (b / 64)).getD (b % 64) 0
def Sd5_0_cpAt (s i : Nat) : Nat := (Sd5_0_cpT s (i / 64)).getD (i % 64) 0
def Sd5_0_cvAt (k : Nat) : Nat :=
  let e := (Sd5_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 1 => checkCutEntry dom_d7_2 roots_d7_2 5 s ws hint
  | 2 => checkCutEntry dom_d15_8 roots_d15_8 4 s ws hint
  | 3 => checkCutEntry dom_d37_32 roots_d37_32 4 s ws hint
  | 4 => checkCutEntry dom_d21_16 roots_d21_16 4 s ws hint
  | _ => false
def Sd5_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_0_cpAt s) (fun k => Sd5_0_checkCutByIdx s ws (Sd5_0_cvAt k)) (h1 / Sd5_0_CM s) 12
    (Sd5_0_cbAt s (h1 % Sd5_0_CM s)) (Sd5_0_cbAt s (h1 % Sd5_0_CM s + 1))
def Sd5_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_0_cutHitH s (hk 0 ws) ws
theorem Sd5_0_cutHitH_sound {u ys} (h : Sd5_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_0 Sd5_0_goalM u ys := by
  unfold Sd5_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_0_checkCutByIdx u ys (Sd5_0_cvAt k) = true := hk1
  unfold Sd5_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_16 _ hc
  · contradiction
theorem Sd5_0_cutHit_sound {u ys} (h : Sd5_0_cutHit u ys = true) : ¬ RunD dom_d5_0 Sd5_0_goalM u ys := Sd5_0_cutHitH_sound h
def Sd5_0_symsG : List (List (Nat × Nat)) := []
theorem Sd5_0_symsG_ok : Sd5_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_0 == dom_d5_0) && (applyMoves ms Sd5_0_goalM == Sd5_0_goalM)) = true := by decide +kernel
def Sd5_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd5_0_xsG : List Nat := [(361695345157406720 * 18446744073709551616 + 361695345157406720), (361700864106168320 * 18446744073709551616 + 361700864106168320)]
def Sd5_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_0_symsG cz (hk 0 cz)
def Sd5_0_oriC (zs : List Nat) : List Nat := capply dom_d5_0 Sd5_0_goalM (csel (ckeys Sd5_0_xsG Sd5_0_goalM zs) Sd5_0_netG) zs
def Sd5_0_ori (zs : List Nat) : List Nat := Sd5_0_oriP (Sd5_0_oriC zs)
theorem Sd5_0_ori_ok {u ys} (h : RunD dom_d5_0 Sd5_0_goalM u ys) : RunD dom_d5_0 Sd5_0_goalM u (Sd5_0_ori ys) :=
  pickMin_runD 0 (Sd5_0_oriC ys) (capply_runD (csel (ckeys Sd5_0_xsG Sd5_0_goalM ys) Sd5_0_netG) ys h) Sd5_0_symsG (Sd5_0_oriC ys) (hk 0 (Sd5_0_oriC ys)) Sd5_0_symsG_ok (capply_runD (csel (ckeys Sd5_0_xsG Sd5_0_goalM ys) Sd5_0_netG) ys h)
def Sd5_0_Z (s : Nat) := bar dom_d5_0 Sd5_0_goalM Sd5_0_pairsG Sd5_0_r1sG Sd5_0_r2sG Sd5_0_mpG Sd5_0_SD Sd5_0_SS Sd5_0_NN Sd5_0_htAt Sd5_0_idxH Sd5_0_ori 0 Sd5_0_pool6G Sd5_0_cutHitH s
theorem Sd5_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 0 i = true := by omega
theorem Sd5_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 1 i = true := by omega
theorem Sd5_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 2 i = true := by omega
theorem Sd5_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 3 i = true := by omega
theorem Sd5_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd5_0_Z 4 i = true := by omega
theorem Sd5_0_z5_0 : span (Sd5_0_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_0_z5_1 : span (Sd5_0_Z 5) 1 4 = true := by decide +kernel
theorem Sd5_0_z5 : ∀ i, 0 ≤ i → i < 5 → Sd5_0_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_0_z5_0 i (by omega) (by omega) else span_ok Sd5_0_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd5_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd5_0_Z 6) 1 0 = true)
theorem Sd5_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd5_0_NN s, Sd5_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_0_z6 i (Nat.zero_le i) hi
def Sd5_0_RootG (s : Nat) : Bool :=
  scr dom_d5_0 Sd5_0_goalM s Sd5_0_pool6G Sd5_0_xsM || Sd5_0_cutHit s (Sd5_0_ori Sd5_0_xsM) || found Sd5_0_SS Sd5_0_NN Sd5_0_idx s (Sd5_0_ori Sd5_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_0_rootChecked : span Sd5_0_RootG 3 4 = true := by decide +kernel
theorem Sd5_0_proper_failG : ∀ zs ∈ Sd5_0_xsM.sublists, zs ≠ Sd5_0_xsM → unorientedCov Sd5_0_pairsG zs = false := by decide +kernel
theorem Sd5_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_0 Sd5_0_goalM s Sd5_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_0_rootChecked s hmin (by omega)
  unfold Sd5_0_RootG at hr
  rw [scr_no Sd5_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_0_cutHit_sound hcut (Sd5_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_0_SD_eq (by decide +kernel) Sd5_0_ori_ok Sd5_0_cutHitH_sound Sd5_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_0_ori_ok h))
theorem Sd5_0_noCircuit : Lower dom_d5_0 roots_d5_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd5_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_0_proper_failG Sd5_0_noRunFull
theorem low_d5_0 : Lower dom_d5_0 roots_d5_0 goalT 7 := Sd5_0_noCircuit

def dom_d15_3 : Nat := (2251834173947912 * 18446744073709551616 + 2251834173947912)
set_option maxRecDepth 100000 in
def roots_d15_3 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_3 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d15_3 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d15_3 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d15_3 : Lower dom_d15_3 roots_d15_3 goalT 4 :=
  lower_iso isoMv_d15_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_3

def dom_d13_1 : Nat := (2814792717434890 * 18446744073709551616 + 2814792717434890)
set_option maxRecDepth 100000 in
def roots_d13_1 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_1 : Lower dom_d13_1 roots_d13_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2251834173947912 * 18446744073709551616 + 2251834173947912), 49, 51)] (by decide +kernel) (by decide +kernel) low_d15_3

def dom_d29_17 : Nat := (2814749767761920 * 18446744073709551616 + 2814749767761920)
set_option maxRecDepth 100000 in
def roots_d29_17 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_17 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d29_17 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d29_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d29_17 : Lower dom_d29_17 roots_d29_17 goalT 4 :=
  lower_iso isoMv_d29_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_17

def dom_d28_16 : Nat := (4222124651642880 * 18446744073709551616 + 4222124651642880)
set_option maxRecDepth 100000 in
def roots_d28_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d28_16 : Lower dom_d28_16 roots_d28_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2814749767761920 * 18446744073709551616 + 2814749767761920), 50, 51)] (by decide +kernel) (by decide +kernel) low_d29_17

def dom_d14_2 : Nat := (3377751260921868 * 18446744073709551616 + 3377751260921868)
set_option maxRecDepth 100000 in
def roots_d14_2 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d14_2 : Lower dom_d14_2 roots_d14_2 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2251834173947912 * 18446744073709551616 + 2251834173947912), 50, 51)] (by decide +kernel) (by decide +kernel) low_d15_3

def dom_d60_48 : Nat := (4222124650659840 * 18446744073709551616 + 4222124650659840)
set_option maxRecDepth 100000 in
def roots_d60_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 6 0]

def isoMv_d60_48 : List (Nat × Nat) := [((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((2863311530 * 18446744073709551616 + 2863311530), 31), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)]
theorem lowT_d60_48 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d60_48 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d60_48 : Lower dom_d60_48 roots_d60_48 goalT 4 :=
  lower_iso isoMv_d60_48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d60_48

def dom_d44_32 : Nat := (4222189075169280 * 18446744073709551616 + 4222189075169280)
set_option maxRecDepth 100000 in
def roots_d44_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d44_32 : Lower dom_d44_32 roots_d44_32 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((4222124650659840 * 18446744073709551616 + 4222124650659840), 35, 51)] (by decide +kernel) (by decide +kernel) low_d60_48

def dom_d76_64 : Nat := (4222189076152335 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d76_64 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d76_64 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3), (18446744069414584320, 32)]
theorem lowT_d76_64 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d76_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d76_64 : Lower dom_d76_64 roots_d76_64 goalT 4 :=
  lower_iso isoMv_d76_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d76_64

def dom_d12_0 : Nat := (4222189076152335 * 18446744073709551616 + 4222189076152335)
set_option maxRecDepth 100000 in
def roots_d12_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd12_0_pairsG : List (Nat × Nat) := [(18, 82), (19, 51), (19, 83), (33, 97), (34, 98), (35, 51), (35, 99), (49, 51), (49, 113), (50, 51), (50, 114), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (80, 82), (81, 83), (81, 113), (96, 97), (96, 98), (112, 113), (112, 114)]
set_option maxRecDepth 100000 in
def Sd12_0_r1sG : List Nat := [18, 19, 19, 33, 34, 35, 35, 49, 49, 50, 50, 65, 66, 66, 67, 67, 80, 81, 81, 96, 96, 112, 112]
set_option maxRecDepth 100000 in
def Sd12_0_r2sG : List Nat := [82, 51, 83, 97, 98, 51, 99, 51, 113, 51, 114, 97, 82, 98, 83, 99, 82, 83, 113, 97, 98, 113, 114]
def Sd12_0_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd12_0_pool6G : List Nat := []
def Sd12_0_xsM : List Nat := roots_d12_0.map (· &&& dom_d12_0)
def Sd12_0_goalM : Nat := goalT &&& dom_d12_0
def Sd12_0_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd12_0_dictT : Nat → List Nat
  | 0 => [4222189076152335, (2814792717434890 * 18446744073709551616 + 2814792717434890), (3377751260921868 * 18446744073709551616 + 3377751260921868), (4222124651642880 * 18446744073709551616 + 4222124651642880), (4222189075169280 * 18446744073709551616 + 4222189075169280), (4222189076152335 * 18446744073709551616 + 0)]
  | _ => []
def Sd12_0_wireAt (i : Nat) : Nat := (Sd12_0_dictT (i / 64)).getD (i % 64) 0
def Sd12_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd12_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd12_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd12_0_stT_L5
  | 6 => Sd12_0_stT_L6
  | _ => fun _ => []
def Sd12_0_SS (s j : Nat) : List Nat := ((Sd12_0_stT s (j / 64)).getD (j % 64) []).map Sd12_0_wireAt
def Sd12_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd12_0_SS s j).map (fun w => (w, projBit Sd12_0_r1sG w, projBit Sd12_0_r2sG w))
theorem Sd12_0_SD_eq (s j : Nat) :
    Sd12_0_SD s j = (Sd12_0_SS s j).map (fun w => (w, projBit Sd12_0_r1sG w, projBit Sd12_0_r2sG w)) := rfl
def Sd12_0_htAt (s i : Nat) : Nat := hk 0 (Sd12_0_SS s i)
def Sd12_0_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd12_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd12_0_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd12_0_btT : Nat → Nat → List Nat
  | 5 => Sd12_0_btT_L5
  | 6 => Sd12_0_btT_L6
  | _ => fun _ => []
def Sd12_0_btAt (s b : Nat) : Nat := (Sd12_0_btT s (b / 64)).getD (b % 64) 0
def Sd12_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd12_0_htAt s) (Sd12_0_NN s) h1 4 (Sd12_0_btAt s (h1 % Sd12_0_BM s))
def Sd12_0_idx (s : Nat) (zs : List Nat) : Nat := Sd12_0_idxH s (hk 0 zs)
def Sd12_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (1, 0), (4, 0), (2, 0), (3, 0)]
  | _ => []
def Sd12_0_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd12_0_cpT_L4 : Nat → List Nat
  | 0 => [68629341601792]
  | _ => []
def Sd12_0_cpT_L5 : Nat → List Nat
  | 0 => [6739938574336, 19264121470979, 6080479494147, 9216242810880, 11616676085760, 6806982098945, 8334620819456, 20446966579200, 1177010503681, 17670261964803, 27364617551875, 13349245812740, 14087234912259, 17095698219012, 5158274859010, 6862934114304, 18271599132673, 7581425467392, 22212962811905]
  | _ => []
def Sd12_0_cpT : Nat → Nat → List Nat
  | 4 => Sd12_0_cpT_L4
  | 5 => Sd12_0_cpT_L5
  | _ => fun _ => []
def Sd12_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd12_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 3, 5, 8, 8, 11, 14, 17, 18, 19]
  | _ => []
def Sd12_0_cbT : Nat → Nat → List Nat
  | 4 => Sd12_0_cbT_L4
  | 5 => Sd12_0_cbT_L5
  | _ => fun _ => []
def Sd12_0_cbAt (s b : Nat) : Nat := (Sd12_0_cbT s (b / 64)).getD (b % 64) 0
def Sd12_0_cpAt (s i : Nat) : Nat := (Sd12_0_cpT s (i / 64)).getD (i % 64) 0
def Sd12_0_cvAt (k : Nat) : Nat :=
  let e := (Sd12_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd12_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d13_1 roots_d13_1 5 s ws hint
  | 1 => checkCutEntry dom_d28_16 roots_d28_16 5 s ws hint
  | 2 => checkCutEntry dom_d14_2 roots_d14_2 5 s ws hint
  | 3 => checkCutEntry dom_d44_32 roots_d44_32 5 s ws hint
  | 4 => checkCutEntry dom_d76_64 roots_d76_64 4 s ws hint
  | _ => false
def Sd12_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd12_0_cpAt s) (fun k => Sd12_0_checkCutByIdx s ws (Sd12_0_cvAt k)) (h1 / Sd12_0_CM s) 12
    (Sd12_0_cbAt s (h1 % Sd12_0_CM s)) (Sd12_0_cbAt s (h1 % Sd12_0_CM s + 1))
def Sd12_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd12_0_cutHitH s (hk 0 ws) ws
theorem Sd12_0_cutHitH_sound {u ys} (h : Sd12_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d12_0 Sd12_0_goalM u ys := by
  unfold Sd12_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd12_0_checkCutByIdx u ys (Sd12_0_cvAt k) = true := hk1
  unfold Sd12_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d14_2 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d44_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d76_64 _ hc
  · contradiction
theorem Sd12_0_cutHit_sound {u ys} (h : Sd12_0_cutHit u ys = true) : ¬ RunD dom_d12_0 Sd12_0_goalM u ys := Sd12_0_cutHitH_sound h
def Sd12_0_symsG : List (List (Nat × Nat)) := [[((187647121205930 * 18446744073709551616 + 187647121205930), 15), ((3435973836 * 18446744073709551616 + 3435973836), 30)]]
theorem Sd12_0_symsG_ok : Sd12_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d12_0 == dom_d12_0) && (applyMoves ms Sd12_0_goalM == Sd12_0_goalM)) = true := by decide +kernel
def Sd12_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd12_0_xsG : List Nat := []
def Sd12_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd12_0_symsG cz (hk 0 cz)
def Sd12_0_oriC (zs : List Nat) : List Nat := capply dom_d12_0 Sd12_0_goalM (csel (ckeys Sd12_0_xsG Sd12_0_goalM zs) Sd12_0_netG) zs
def Sd12_0_ori (zs : List Nat) : List Nat := Sd12_0_oriP (Sd12_0_oriC zs)
theorem Sd12_0_ori_ok {u ys} (h : RunD dom_d12_0 Sd12_0_goalM u ys) : RunD dom_d12_0 Sd12_0_goalM u (Sd12_0_ori ys) :=
  pickMin_runD 0 (Sd12_0_oriC ys) (capply_runD (csel (ckeys Sd12_0_xsG Sd12_0_goalM ys) Sd12_0_netG) ys h) Sd12_0_symsG (Sd12_0_oriC ys) (hk 0 (Sd12_0_oriC ys)) Sd12_0_symsG_ok (capply_runD (csel (ckeys Sd12_0_xsG Sd12_0_goalM ys) Sd12_0_netG) ys h)
def Sd12_0_Z (s : Nat) := bar dom_d12_0 Sd12_0_goalM Sd12_0_pairsG Sd12_0_r1sG Sd12_0_r2sG Sd12_0_mpG Sd12_0_SD Sd12_0_SS Sd12_0_NN Sd12_0_htAt Sd12_0_idxH Sd12_0_ori 0 Sd12_0_pool6G Sd12_0_cutHitH s
theorem Sd12_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd12_0_Z 0 i = true := by omega
theorem Sd12_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd12_0_Z 1 i = true := by omega
theorem Sd12_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd12_0_Z 2 i = true := by omega
theorem Sd12_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd12_0_Z 3 i = true := by omega
theorem Sd12_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd12_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_0_z5 : ∀ i, 0 ≤ i → i < 1 → Sd12_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd12_0_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd12_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd12_0_Z 6) 1 0 = true)
theorem Sd12_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd12_0_NN s, Sd12_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd12_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd12_0_z6 i (Nat.zero_le i) hi
def Sd12_0_RootG (s : Nat) : Bool :=
  scr dom_d12_0 Sd12_0_goalM s Sd12_0_pool6G Sd12_0_xsM || Sd12_0_cutHit s (Sd12_0_ori Sd12_0_xsM) || found Sd12_0_SS Sd12_0_NN Sd12_0_idx s (Sd12_0_ori Sd12_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd12_0_rootChecked : span Sd12_0_RootG 3 4 = true := by decide +kernel
theorem Sd12_0_proper_failG : ∀ zs ∈ Sd12_0_xsM.sublists, zs ≠ Sd12_0_xsM → unorientedCov Sd12_0_pairsG zs = false := by decide +kernel
theorem Sd12_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d12_0 Sd12_0_goalM s Sd12_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd12_0_rootChecked s hmin (by omega)
  unfold Sd12_0_RootG at hr
  rw [scr_no Sd12_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd12_0_cutHit_sound hcut (Sd12_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd12_0_SD_eq (by decide +kernel) Sd12_0_ori_ok Sd12_0_cutHitH_sound Sd12_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd12_0_ori_ok h))
theorem Sd12_0_noCircuit : Lower dom_d12_0 roots_d12_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd12_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd12_0_proper_failG Sd12_0_noRunFull
theorem low_d12_0 : Lower dom_d12_0 roots_d12_0 goalT 7 := Sd12_0_noCircuit

def dom_d15_9 : Nat := (144117387132666368 * 18446744073709551616 + 144117387132666368)
set_option maxRecDepth 100000 in
def roots_d15_9 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_9 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d15_9 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d15_9 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d15_9 : Lower dom_d15_9 roots_d15_9 goalT 4 :=
  lower_iso isoMv_d15_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_9

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144117387132666368 * 18446744073709551616 + 144117387132666368), 49, 57)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d23_17 : Nat := (144678138062962688 * 18446744073709551616 + 144678138062962688)
set_option maxRecDepth 100000 in
def roots_d23_17 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_17 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_17 : Lower dom_d15_10 roots_d15_10 (applyMoves isoMv_d23_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_10
theorem low_d23_17 : Lower dom_d23_17 roots_d23_17 goalT 4 :=
  lower_iso isoMv_d23_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_17

def dom_d22_16 : Nat := (217017207094444032 * 18446744073709551616 + 217017207094444032)
set_option maxRecDepth 100000 in
def roots_d22_16 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d22_16 : Lower dom_d22_16 roots_d22_16 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144678138062962688 * 18446744073709551616 + 144678138062962688), 112, 113)] (by decide +kernel) (by decide +kernel) low_d23_17

def dom_d70_64 : Nat := (217020518514230019 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d70_64 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d70_64 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1), (18446744069414584320, 32)]
theorem lowT_d70_64 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d70_64 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d70_64 : Lower dom_d70_64 roots_d70_64 goalT 4 :=
  lower_iso isoMv_d70_64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d70_64

def dom_d6_0 : Nat := (217020518514230019 * 18446744073709551616 + 217020518514230019)
set_option maxRecDepth 100000 in
def roots_d6_0 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd6_0_pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (25, 57), (25, 89), (33, 97), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (49, 57), (49, 113), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105), (80, 88), (81, 89), (81, 113), (96, 97), (96, 104), (112, 113), (112, 120)]
set_option maxRecDepth 100000 in
def Sd6_0_r1sG : List Nat := [24, 24, 25, 25, 33, 40, 40, 41, 41, 48, 49, 49, 65, 72, 72, 73, 73, 80, 81, 81, 96, 96, 112, 112]
set_option maxRecDepth 100000 in
def Sd6_0_r2sG : List Nat := [56, 88, 57, 89, 97, 56, 104, 57, 105, 56, 57, 113, 97, 88, 104, 89, 105, 88, 89, 113, 97, 104, 113, 120]
def Sd6_0_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd6_0_pool6G : List Nat := []
def Sd6_0_xsM : List Nat := roots_d6_0.map (· &&& dom_d6_0)
def Sd6_0_goalM : Nat := goalT &&& dom_d6_0
def Sd6_0_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd6_0_dictT : Nat → List Nat
  | 0 => [(144680345676153346 * 18446744073709551616 + 144680345676153346), (216176080698999552 * 18446744073709551616 + 216176080698999552), (217017207094444032 * 18446744073709551616 + 217017207094444032), (217020518463700992 * 18446744073709551616 + 0), (217020518463700992 * 18446744073709551616 + 217020518463700992), (217020518514230019 * 18446744073709551616 + 0), 217020518514230019]
  | _ => []
def Sd6_0_wireAt (i : Nat) : Nat := (Sd6_0_dictT (i / 64)).getD (i % 64) 0
def Sd6_0_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 1, 2, 4]]
  | _ => []
def Sd6_0_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5]]
  | _ => []
def Sd6_0_stT : Nat → Nat → List (List Nat)
  | 5 => Sd6_0_stT_L5
  | 6 => Sd6_0_stT_L6
  | _ => fun _ => []
def Sd6_0_SS (s j : Nat) : List Nat := ((Sd6_0_stT s (j / 64)).getD (j % 64) []).map Sd6_0_wireAt
def Sd6_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd6_0_SS s j).map (fun w => (w, projBit Sd6_0_r1sG w, projBit Sd6_0_r2sG w))
theorem Sd6_0_SD_eq (s j : Nat) :
    Sd6_0_SD s j = (Sd6_0_SS s j).map (fun w => (w, projBit Sd6_0_r1sG w, projBit Sd6_0_r2sG w)) := rfl
def Sd6_0_htAt (s i : Nat) : Nat := hk 0 (Sd6_0_SS s i)
def Sd6_0_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd6_0_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1]
  | _ => []
def Sd6_0_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd6_0_btT : Nat → Nat → List Nat
  | 5 => Sd6_0_btT_L5
  | 6 => Sd6_0_btT_L6
  | _ => fun _ => []
def Sd6_0_btAt (s b : Nat) : Nat := (Sd6_0_btT s (b / 64)).getD (b % 64) 0
def Sd6_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd6_0_htAt s) (Sd6_0_NN s) h1 4 (Sd6_0_btAt s (h1 % Sd6_0_BM s))
def Sd6_0_idx (s : Nat) (zs : List Nat) : Nat := Sd6_0_idxH s (hk 0 zs)
def Sd6_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(4, 0), (3, 0), (0, 0), (2, 0), (1, 0)]
  | _ => []
def Sd6_0_CM : Nat → Nat
  | 4 => 3
  | 5 => 13
  | _ => 1
def Sd6_0_cpT_L4 : Nat → List Nat
  | 0 => [50478680375297, 78331998175234, 8812822593536, 73877145387010]
  | _ => []
def Sd6_0_cpT_L5 : Nat → List Nat
  | 0 => [4364566003713, 6286120714242, 10857471410180, 17653971419138, 5586678448130, 18976971882497, 19513557516290, 14062338965507, 16145636524033, 342944907264, 4994182807555, 9882000883715, 2958168948738, 6093142360067, 8914630148098, 10374547832835, 20239888023554, 5289373204481, 17846323511299, 1816361369602, 7529519644674, 12333137854464, 18076614918146, 16472310743043]
  | _ => []
def Sd6_0_cpT : Nat → Nat → List Nat
  | 4 => Sd6_0_cpT_L4
  | 5 => Sd6_0_cpT_L5
  | _ => fun _ => []
def Sd6_0_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 2, 4]
  | _ => []
def Sd6_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 7, 9, 10, 10, 12, 17, 19, 23, 24, 24]
  | _ => []
def Sd6_0_cbT : Nat → Nat → List Nat
  | 4 => Sd6_0_cbT_L4
  | 5 => Sd6_0_cbT_L5
  | _ => fun _ => []
def Sd6_0_cbAt (s b : Nat) : Nat := (Sd6_0_cbT s (b / 64)).getD (b % 64) 0
def Sd6_0_cpAt (s i : Nat) : Nat := (Sd6_0_cpT s (i / 64)).getD (i % 64) 0
def Sd6_0_cvAt (k : Nat) : Nat :=
  let e := (Sd6_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd6_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_0 roots_d7_0 5 s ws hint
  | 1 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 2 => checkCutEntry dom_d15_8 roots_d15_8 4 s ws hint
  | 3 => checkCutEntry dom_d22_16 roots_d22_16 5 s ws hint
  | 4 => checkCutEntry dom_d70_64 roots_d70_64 4 s ws hint
  | _ => false
def Sd6_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd6_0_cpAt s) (fun k => Sd6_0_checkCutByIdx s ws (Sd6_0_cvAt k)) (h1 / Sd6_0_CM s) 12
    (Sd6_0_cbAt s (h1 % Sd6_0_CM s)) (Sd6_0_cbAt s (h1 % Sd6_0_CM s + 1))
def Sd6_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd6_0_cutHitH s (hk 0 ws) ws
theorem Sd6_0_cutHitH_sound {u ys} (h : Sd6_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d6_0 Sd6_0_goalM u ys := by
  unfold Sd6_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd6_0_checkCutByIdx u ys (Sd6_0_cvAt k) = true := hk1
  unfold Sd6_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_8 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d70_64 _ hc
  · contradiction
theorem Sd6_0_cutHit_sound {u ys} (h : Sd6_0_cutHit u ys = true) : ¬ RunD dom_d6_0 Sd6_0_goalM u ys := Sd6_0_cutHitH_sound h
def Sd6_0_symsG : List (List (Nat × Nat)) := []
theorem Sd6_0_symsG_ok : Sd6_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d6_0 == dom_d6_0) && (applyMoves ms Sd6_0_goalM == Sd6_0_goalM)) = true := by decide +kernel
def Sd6_0_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, 18446744069414584320, 32)]
set_option maxRecDepth 100000 in
def Sd6_0_xsG : List Nat := [(217020518463700992 * 18446744073709551616 + 217020518463700992), (217020518514230019 * 18446744073709551616 + 0)]
def Sd6_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd6_0_symsG cz (hk 0 cz)
def Sd6_0_oriC (zs : List Nat) : List Nat := capply dom_d6_0 Sd6_0_goalM (csel (ckeys Sd6_0_xsG Sd6_0_goalM zs) Sd6_0_netG) zs
def Sd6_0_ori (zs : List Nat) : List Nat := Sd6_0_oriP (Sd6_0_oriC zs)
theorem Sd6_0_ori_ok {u ys} (h : RunD dom_d6_0 Sd6_0_goalM u ys) : RunD dom_d6_0 Sd6_0_goalM u (Sd6_0_ori ys) :=
  pickMin_runD 0 (Sd6_0_oriC ys) (capply_runD (csel (ckeys Sd6_0_xsG Sd6_0_goalM ys) Sd6_0_netG) ys h) Sd6_0_symsG (Sd6_0_oriC ys) (hk 0 (Sd6_0_oriC ys)) Sd6_0_symsG_ok (capply_runD (csel (ckeys Sd6_0_xsG Sd6_0_goalM ys) Sd6_0_netG) ys h)
def Sd6_0_Z (s : Nat) := bar dom_d6_0 Sd6_0_goalM Sd6_0_pairsG Sd6_0_r1sG Sd6_0_r2sG Sd6_0_mpG Sd6_0_SD Sd6_0_SS Sd6_0_NN Sd6_0_htAt Sd6_0_idxH Sd6_0_ori 0 Sd6_0_pool6G Sd6_0_cutHitH s
theorem Sd6_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 0 i = true := by omega
theorem Sd6_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 1 i = true := by omega
theorem Sd6_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 2 i = true := by omega
theorem Sd6_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 3 i = true := by omega
theorem Sd6_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd6_0_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_z5 : ∀ i, 0 ≤ i → i < 2 → Sd6_0_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd6_0_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_z6 : ∀ i, 0 ≤ i → i < 1 → Sd6_0_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd6_0_Z 6) 1 0 = true)
theorem Sd6_0_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd6_0_NN s, Sd6_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd6_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd6_0_z6 i (Nat.zero_le i) hi
def Sd6_0_RootG (s : Nat) : Bool :=
  scr dom_d6_0 Sd6_0_goalM s Sd6_0_pool6G Sd6_0_xsM || Sd6_0_cutHit s (Sd6_0_ori Sd6_0_xsM) || found Sd6_0_SS Sd6_0_NN Sd6_0_idx s (Sd6_0_ori Sd6_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd6_0_rootChecked : span Sd6_0_RootG 3 4 = true := by decide +kernel
theorem Sd6_0_proper_failG : ∀ zs ∈ Sd6_0_xsM.sublists, zs ≠ Sd6_0_xsM → unorientedCov Sd6_0_pairsG zs = false := by decide +kernel
theorem Sd6_0_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d6_0 Sd6_0_goalM s Sd6_0_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd6_0_rootChecked s hmin (by omega)
  unfold Sd6_0_RootG at hr
  rw [scr_no Sd6_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd6_0_cutHit_sound hcut (Sd6_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd6_0_SD_eq (by decide +kernel) Sd6_0_ori_ok Sd6_0_cutHitH_sound Sd6_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd6_0_ori_ok h))
theorem Sd6_0_noCircuit : Lower dom_d6_0 roots_d6_0 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd6_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd6_0_proper_failG Sd6_0_noRunFull
theorem low_d6_0 : Lower dom_d6_0 roots_d6_0 goalT 7 := Sd6_0_noCircuit

def dom_d21_17 : Nat := (723390690314813440 * 18446744073709551616 + 723390690314813440)
set_option maxRecDepth 100000 in
def roots_d21_17 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_17 : Lower dom_d21_17 roots_d21_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578712552251850752 * 18446744073709551616 + 578712552251850752), 49, 51)] (by decide +kernel) (by decide +kernel) low_d23_17

def dom_d52_48 : Nat := (1085086035219578880 * 18446744073709551616 + 1085086035219578880)
set_option maxRecDepth 100000 in
def roots_d52_48 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d52_48 : Lower dom_d52_48 roots_d52_48 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((1080863910568919040 * 18446744073709551616 + 1080863910568919040), 48, 56)] (by decide +kernel) (by decide +kernel) low_d60_48

def dom_d20_16 : Nat := (1085086035472220160 * 18446744073709551616 + 1085086035472220160)
set_option maxRecDepth 100000 in
def roots_d20_16 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd20_16_pairsG : List (Nat × Nat) := [(18, 82), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (48, 56), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (80, 82), (80, 88), (81, 83), (81, 89), (81, 113), (112, 113), (112, 114), (112, 120)]
set_option maxRecDepth 100000 in
def Sd20_16_r1sG : List Nat := [18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 48, 49, 49, 49, 50, 50, 50, 80, 80, 81, 81, 81, 112, 112, 112]
set_option maxRecDepth 100000 in
def Sd20_16_r2sG : List Nat := [82, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 56, 51, 57, 113, 51, 58, 114, 82, 88, 83, 89, 113, 113, 114, 120]
def Sd20_16_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd20_16_pool6G : List Nat := []
def Sd20_16_xsM : List Nat := roots_d20_16.map (· &&& dom_d20_16)
def Sd20_16_goalM : Nat := goalT &&& dom_d20_16
def Sd20_16_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd20_16_dictT : Nat → List Nat
  | 0 => [1085086035472220160, (723390690314813440 * 18446744073709551616 + 723390690314813440), (868068828377776128 * 18446744073709551616 + 868068828377776128), (1080863910820577280 * 18446744073709551616 + 1080863910820577280), (1085086035219578880 * 18446744073709551616 + 1085086035219578880), (1085086035472220160 * 18446744073709551616 + 0)]
  | _ => []
def Sd20_16_wireAt (i : Nat) : Nat := (Sd20_16_dictT (i / 64)).getD (i % 64) 0
def Sd20_16_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4]]
  | _ => []
def Sd20_16_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd20_16_stT : Nat → Nat → List (List Nat)
  | 5 => Sd20_16_stT_L5
  | 6 => Sd20_16_stT_L6
  | _ => fun _ => []
def Sd20_16_SS (s j : Nat) : List Nat := ((Sd20_16_stT s (j / 64)).getD (j % 64) []).map Sd20_16_wireAt
def Sd20_16_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd20_16_SS s j).map (fun w => (w, projBit Sd20_16_r1sG w, projBit Sd20_16_r2sG w))
theorem Sd20_16_SD_eq (s j : Nat) :
    Sd20_16_SD s j = (Sd20_16_SS s j).map (fun w => (w, projBit Sd20_16_r1sG w, projBit Sd20_16_r2sG w)) := rfl
def Sd20_16_htAt (s i : Nat) : Nat := hk 0 (Sd20_16_SS s i)
def Sd20_16_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd20_16_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 2]
  | _ => []
def Sd20_16_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd20_16_btT : Nat → Nat → List Nat
  | 5 => Sd20_16_btT_L5
  | 6 => Sd20_16_btT_L6
  | _ => fun _ => []
def Sd20_16_btAt (s b : Nat) : Nat := (Sd20_16_btT s (b / 64)).getD (b % 64) 0
def Sd20_16_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd20_16_htAt s) (Sd20_16_NN s) h1 4 (Sd20_16_btAt s (h1 % Sd20_16_BM s))
def Sd20_16_idx (s : Nat) (zs : List Nat) : Nat := Sd20_16_idxH s (hk 0 zs)
def Sd20_16_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (3, 0), (1, 0)]
  | _ => []
def Sd20_16_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd20_16_cpT_L4 : Nat → List Nat
  | 0 => [198020923654144]
  | _ => []
def Sd20_16_cpT_L5 : Nat → List Nat
  | 0 => [887696064514, 8070289096704, 13967068758019, 11296306561027, 12855013867521, 16001287127040, 662852403202, 11064452972546, 15392181387267, 1447925317635, 8364299583491, 4389204000768, 11648289603584, 11768815747072, 12816968187904, 8781631389697, 13676229427200, 14604204769283, 6655926927361, 9285199855617, 1181302390785, 14104526913538, 1109599649792, 2125581582339, 329314795521, 1560724242435, 4007586824195, 4136580808704, 1002180050944, 4401559699458, 6036070662144, 15525313249280]
  | _ => []
def Sd20_16_cpT : Nat → Nat → List Nat
  | 4 => Sd20_16_cpT_L4
  | 5 => Sd20_16_cpT_L5
  | _ => fun _ => []
def Sd20_16_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd20_16_cbT_L5 : Nat → List Nat
  | 0 => [0, 3, 6, 6, 9, 9, 11, 15, 18, 20, 22, 22, 22, 24, 28, 28, 28, 32]
  | _ => []
def Sd20_16_cbT : Nat → Nat → List Nat
  | 4 => Sd20_16_cbT_L4
  | 5 => Sd20_16_cbT_L5
  | _ => fun _ => []
def Sd20_16_cbAt (s b : Nat) : Nat := (Sd20_16_cbT s (b / 64)).getD (b % 64) 0
def Sd20_16_cpAt (s i : Nat) : Nat := (Sd20_16_cpT s (i / 64)).getD (i % 64) 0
def Sd20_16_cvAt (k : Nat) : Nat :=
  let e := (Sd20_16_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd20_16_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d21_17 roots_d21_17 5 s ws hint
  | 1 => checkCutEntry dom_d52_48 roots_d52_48 5 s ws hint
  | 2 => checkCutEntry dom_d22_16 roots_d22_16 5 s ws hint
  | 3 => checkCutEntry dom_d28_16 roots_d28_16 5 s ws hint
  | _ => false
def Sd20_16_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd20_16_cpAt s) (fun k => Sd20_16_checkCutByIdx s ws (Sd20_16_cvAt k)) (h1 / Sd20_16_CM s) 12
    (Sd20_16_cbAt s (h1 % Sd20_16_CM s)) (Sd20_16_cbAt s (h1 % Sd20_16_CM s + 1))
def Sd20_16_cutHit (s : Nat) (ws : List Nat) : Bool := Sd20_16_cutHitH s (hk 0 ws) ws
theorem Sd20_16_cutHitH_sound {u ys} (h : Sd20_16_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d20_16 Sd20_16_goalM u ys := by
  unfold Sd20_16_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd20_16_checkCutByIdx u ys (Sd20_16_cvAt k) = true := hk1
  unfold Sd20_16_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d52_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d22_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d28_16 _ hc
  · contradiction
theorem Sd20_16_cutHit_sound {u ys} (h : Sd20_16_cutHit u ys = true) : ¬ RunD dom_d20_16 Sd20_16_goalM u ys := Sd20_16_cutHitH_sound h
def Sd20_16_symsG : List (List (Nat × Nat)) := []
theorem Sd20_16_symsG_ok : Sd20_16_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d20_16 == dom_d20_16) && (applyMoves ms Sd20_16_goalM == Sd20_16_goalM)) = true := by decide +kernel
def Sd20_16_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd20_16_xsG : List Nat := []
def Sd20_16_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd20_16_symsG cz (hk 0 cz)
def Sd20_16_oriC (zs : List Nat) : List Nat := capply dom_d20_16 Sd20_16_goalM (csel (ckeys Sd20_16_xsG Sd20_16_goalM zs) Sd20_16_netG) zs
def Sd20_16_ori (zs : List Nat) : List Nat := Sd20_16_oriP (Sd20_16_oriC zs)
theorem Sd20_16_ori_ok {u ys} (h : RunD dom_d20_16 Sd20_16_goalM u ys) : RunD dom_d20_16 Sd20_16_goalM u (Sd20_16_ori ys) :=
  pickMin_runD 0 (Sd20_16_oriC ys) (capply_runD (csel (ckeys Sd20_16_xsG Sd20_16_goalM ys) Sd20_16_netG) ys h) Sd20_16_symsG (Sd20_16_oriC ys) (hk 0 (Sd20_16_oriC ys)) Sd20_16_symsG_ok (capply_runD (csel (ckeys Sd20_16_xsG Sd20_16_goalM ys) Sd20_16_netG) ys h)
def Sd20_16_Z (s : Nat) := bar dom_d20_16 Sd20_16_goalM Sd20_16_pairsG Sd20_16_r1sG Sd20_16_r2sG Sd20_16_mpG Sd20_16_SD Sd20_16_SS Sd20_16_NN Sd20_16_htAt Sd20_16_idxH Sd20_16_ori 0 Sd20_16_pool6G Sd20_16_cutHitH s
theorem Sd20_16_z0 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 0 i = true := by omega
theorem Sd20_16_z1 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 1 i = true := by omega
theorem Sd20_16_z2 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 2 i = true := by omega
theorem Sd20_16_z3 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 3 i = true := by omega
theorem Sd20_16_z4 : ∀ i, 0 ≤ i → i < 0 → Sd20_16_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_16_z5 : ∀ i, 0 ≤ i → i < 2 → Sd20_16_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd20_16_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_16_z6 : ∀ i, 0 ≤ i → i < 1 → Sd20_16_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd20_16_Z 6) 1 0 = true)
theorem Sd20_16_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd20_16_NN s, Sd20_16_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd20_16_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd20_16_z6 i (Nat.zero_le i) hi
def Sd20_16_RootG (s : Nat) : Bool :=
  scr dom_d20_16 Sd20_16_goalM s Sd20_16_pool6G Sd20_16_xsM || Sd20_16_cutHit s (Sd20_16_ori Sd20_16_xsM) || found Sd20_16_SS Sd20_16_NN Sd20_16_idx s (Sd20_16_ori Sd20_16_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd20_16_rootChecked : span Sd20_16_RootG 3 4 = true := by decide +kernel
theorem Sd20_16_proper_failG : ∀ zs ∈ Sd20_16_xsM.sublists, zs ≠ Sd20_16_xsM → unorientedCov Sd20_16_pairsG zs = false := by decide +kernel
theorem Sd20_16_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d20_16 Sd20_16_goalM s Sd20_16_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd20_16_rootChecked s hmin (by omega)
  unfold Sd20_16_RootG at hr
  rw [scr_no Sd20_16_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd20_16_cutHit_sound hcut (Sd20_16_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd20_16_SD_eq (by decide +kernel) Sd20_16_ori_ok Sd20_16_cutHitH_sound Sd20_16_checked s hs _ hf.1 (Run.perm hf.2 (Sd20_16_ori_ok h))
theorem Sd20_16_noCircuit : Lower dom_d20_16 roots_d20_16 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd20_16_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd20_16_proper_failG Sd20_16_noRunFull
theorem low_d20_16 : Lower dom_d20_16 roots_d20_16 goalT 7 := Sd20_16_noCircuit

def dom_d38_32 : Nat := (217020518463700992 * 18446744073709551616 + 217020518463700992)
set_option maxRecDepth 100000 in
def roots_d38_32 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d38_32 : List (Nat × Nat) := [((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
theorem lowT_d38_32 : Lower dom_d37_32 roots_d37_32 (applyMoves isoMv_d38_32 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d37_32
theorem low_d38_32 : Lower dom_d38_32 roots_d38_32 goalT 4 :=
  lower_iso isoMv_d38_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d38_32

def dom_d36_32 : Nat := (1085102592318504960 * 18446744073709551616 + 1085102592318504960)
set_option maxRecDepth 100000 in
def roots_d36_32 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd36_32_pairsG : List (Nat × Nat) := [(33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (96, 97), (96, 98), (96, 104), (112, 113), (112, 114), (112, 120)]
set_option maxRecDepth 100000 in
def Sd36_32_r1sG : List Nat := [33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 49, 50, 50, 50, 96, 96, 96, 112, 112, 112]
set_option maxRecDepth 100000 in
def Sd36_32_r2sG : List Nat := [97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 51, 57, 113, 51, 58, 114, 97, 98, 104, 113, 114, 120]
def Sd36_32_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd36_32_pool6G : List Nat := []
def Sd36_32_xsM : List Nat := roots_d36_32.map (· &&& dom_d36_32)
def Sd36_32_goalM : Nat := goalT &&& dom_d36_32
def Sd36_32_NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 1
  | _ => 0
def Sd36_32_dictT : Nat → List Nat
  | 0 => [1085086035219578880, (723401728212336640 * 18446744073709551616 + 723401728212336640), (868082073854803968 * 18446744073709551616 + 868082073854803968), (1080880403243335680 * 18446744073709551616 + 1080880403243335680), (1085102592318504960 * 18446744073709551616 + 0), 1085102592318504960, (1085086035219578880 * 18446744073709551616 + 1085086035219578880), (1012762419497271296 * 18446744073709551616 + 1012762419497271296), (217020518463700992 * 18446744073709551616 + 217020518463700992), (1085102592318504960 * 18446744073709551616 + 723401728212336640)]
  | _ => []
def Sd36_32_wireAt (i : Nat) : Nat := (Sd36_32_dictT (i / 64)).getD (i % 64) 0
def Sd36_32_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd36_32_stT_L5 : Nat → List (List Nat)
  | 0 => [[5, 1, 2, 3, 6], [1, 2, 7, 3, 6, 4], [5, 1, 2, 3, 6, 4], [8, 1, 3, 6, 4], [1, 2, 3, 6, 4, 9]]
  | _ => []
def Sd36_32_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 6, 4]]
  | _ => []
def Sd36_32_stT : Nat → Nat → List (List Nat)
  | 4 => Sd36_32_stT_L4
  | 5 => Sd36_32_stT_L5
  | 6 => Sd36_32_stT_L6
  | _ => fun _ => []
def Sd36_32_SS (s j : Nat) : List Nat := ((Sd36_32_stT s (j / 64)).getD (j % 64) []).map Sd36_32_wireAt
def Sd36_32_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd36_32_SS s j).map (fun w => (w, projBit Sd36_32_r1sG w, projBit Sd36_32_r2sG w))
theorem Sd36_32_SD_eq (s j : Nat) :
    Sd36_32_SD s j = (Sd36_32_SS s j).map (fun w => (w, projBit Sd36_32_r1sG w, projBit Sd36_32_r2sG w)) := rfl
def Sd36_32_htAt (s i : Nat) : Nat := hk 0 (Sd36_32_SS s i)
def Sd36_32_BM : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 2
  | _ => 1
def Sd36_32_btT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd36_32_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 3, 3, 5]
  | _ => []
def Sd36_32_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd36_32_btT : Nat → Nat → List Nat
  | 4 => Sd36_32_btT_L4
  | 5 => Sd36_32_btT_L5
  | 6 => Sd36_32_btT_L6
  | _ => fun _ => []
def Sd36_32_btAt (s b : Nat) : Nat := (Sd36_32_btT s (b / 64)).getD (b % 64) 0
def Sd36_32_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd36_32_htAt s) (Sd36_32_NN s) h1 4 (Sd36_32_btAt s (h1 % Sd36_32_BM s))
def Sd36_32_idx (s : Nat) (zs : List Nat) : Nat := Sd36_32_idxH s (hk 0 zs)
def Sd36_32_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (3, 0), (0, 0), (2, 0)]
  | _ => []
def Sd36_32_CM : Nat → Nat
  | 4 => 3
  | 5 => 11
  | _ => 1
def Sd36_32_cpT_L4 : Nat → List Nat
  | 0 => [62619325628417, 81409179975682, 89969831510016, 59344097312768]
  | _ => []
def Sd36_32_cpT_L5 : Nat → List Nat
  | 0 => [19591283998723, 1193842573314, 3341229162499, 2562171666434, 3474085117952, 22547473891331, 7327248351235, 7485591257091, 4322719760386, 6612629913602, 13516399509506, 24538632421378, 19735183362, 7899308425219, 1824934264832, 15970691448833, 22202503593986, 1840929243138, 15402893836290, 18267717107715]
  | _ => []
def Sd36_32_cpT : Nat → Nat → List Nat
  | 4 => Sd36_32_cpT_L4
  | 5 => Sd36_32_cpT_L5
  | _ => fun _ => []
def Sd36_32_cbT_L4 : Nat → List Nat
  | 0 => [0, 0, 3, 4]
  | _ => []
def Sd36_32_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 3, 6, 8, 12, 14, 16, 17, 17, 18, 20]
  | _ => []
def Sd36_32_cbT : Nat → Nat → List Nat
  | 4 => Sd36_32_cbT_L4
  | 5 => Sd36_32_cbT_L5
  | _ => fun _ => []
def Sd36_32_cbAt (s b : Nat) : Nat := (Sd36_32_cbT s (b / 64)).getD (b % 64) 0
def Sd36_32_cpAt (s i : Nat) : Nat := (Sd36_32_cpT s (i / 64)).getD (i % 64) 0
def Sd36_32_cvAt (k : Nat) : Nat :=
  let e := (Sd36_32_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd36_32_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d44_32 roots_d44_32 5 s ws hint
  | 1 => checkCutEntry dom_d38_32 roots_d38_32 4 s ws hint
  | 2 => checkCutEntry dom_d52_48 roots_d52_48 5 s ws hint
  | 3 => checkCutEntry dom_d37_32 roots_d37_32 4 s ws hint
  | _ => false
def Sd36_32_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd36_32_cpAt s) (fun k => Sd36_32_checkCutByIdx s ws (Sd36_32_cvAt k)) (h1 / Sd36_32_CM s) 12
    (Sd36_32_cbAt s (h1 % Sd36_32_CM s)) (Sd36_32_cbAt s (h1 % Sd36_32_CM s + 1))
def Sd36_32_cutHit (s : Nat) (ws : List Nat) : Bool := Sd36_32_cutHitH s (hk 0 ws) ws
theorem Sd36_32_cutHitH_sound {u ys} (h : Sd36_32_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d36_32 Sd36_32_goalM u ys := by
  unfold Sd36_32_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd36_32_checkCutByIdx u ys (Sd36_32_cvAt k) = true := hk1
  unfold Sd36_32_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d44_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d38_32 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d52_48 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d37_32 _ hc
  · contradiction
theorem Sd36_32_cutHit_sound {u ys} (h : Sd36_32_cutHit u ys = true) : ¬ RunD dom_d36_32 Sd36_32_goalM u ys := Sd36_32_cutHitH_sound h
def Sd36_32_symsG : List (List (Nat × Nat)) := []
theorem Sd36_32_symsG_ok : Sd36_32_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d36_32 == dom_d36_32) && (applyMoves ms Sd36_32_goalM == Sd36_32_goalM)) = true := by decide +kernel
def Sd36_32_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)]
set_option maxRecDepth 100000 in
def Sd36_32_xsG : List Nat := [(723401728212336640 * 18446744073709551616 + 723401728212336640), (868082073854803968 * 18446744073709551616 + 868082073854803968)]
def Sd36_32_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd36_32_symsG cz (hk 0 cz)
def Sd36_32_oriC (zs : List Nat) : List Nat := capply dom_d36_32 Sd36_32_goalM (csel (ckeys Sd36_32_xsG Sd36_32_goalM zs) Sd36_32_netG) zs
def Sd36_32_ori (zs : List Nat) : List Nat := Sd36_32_oriP (Sd36_32_oriC zs)
theorem Sd36_32_ori_ok {u ys} (h : RunD dom_d36_32 Sd36_32_goalM u ys) : RunD dom_d36_32 Sd36_32_goalM u (Sd36_32_ori ys) :=
  pickMin_runD 0 (Sd36_32_oriC ys) (capply_runD (csel (ckeys Sd36_32_xsG Sd36_32_goalM ys) Sd36_32_netG) ys h) Sd36_32_symsG (Sd36_32_oriC ys) (hk 0 (Sd36_32_oriC ys)) Sd36_32_symsG_ok (capply_runD (csel (ckeys Sd36_32_xsG Sd36_32_goalM ys) Sd36_32_netG) ys h)
def Sd36_32_Z (s : Nat) := bar dom_d36_32 Sd36_32_goalM Sd36_32_pairsG Sd36_32_r1sG Sd36_32_r2sG Sd36_32_mpG Sd36_32_SD Sd36_32_SS Sd36_32_NN Sd36_32_htAt Sd36_32_idxH Sd36_32_ori 0 Sd36_32_pool6G Sd36_32_cutHitH s
theorem Sd36_32_z0 : ∀ i, 0 ≤ i → i < 0 → Sd36_32_Z 0 i = true := by omega
theorem Sd36_32_z1 : ∀ i, 0 ≤ i → i < 0 → Sd36_32_Z 1 i = true := by omega
theorem Sd36_32_z2 : ∀ i, 0 ≤ i → i < 0 → Sd36_32_Z 2 i = true := by omega
theorem Sd36_32_z3 : ∀ i, 0 ≤ i → i < 0 → Sd36_32_Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_32_z4 : ∀ i, 0 ≤ i → i < 1 → Sd36_32_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd36_32_Z 4) 1 0 = true)
theorem Sd36_32_z5_0 : span (Sd36_32_Z 5) 4 0 = true := by decide +kernel
theorem Sd36_32_z5_1 : span (Sd36_32_Z 5) 1 4 = true := by decide +kernel
theorem Sd36_32_z5 : ∀ i, 0 ≤ i → i < 5 → Sd36_32_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd36_32_z5_0 i (by omega) (by omega) else span_ok Sd36_32_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_32_z6 : ∀ i, 0 ≤ i → i < 1 → Sd36_32_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd36_32_Z 6) 1 0 = true)
theorem Sd36_32_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd36_32_NN s, Sd36_32_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd36_32_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_32_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_32_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_32_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_32_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_32_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd36_32_z6 i (Nat.zero_le i) hi
def Sd36_32_RootG (s : Nat) : Bool :=
  scr dom_d36_32 Sd36_32_goalM s Sd36_32_pool6G Sd36_32_xsM || Sd36_32_cutHit s (Sd36_32_ori Sd36_32_xsM) || found Sd36_32_SS Sd36_32_NN Sd36_32_idx s (Sd36_32_ori Sd36_32_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd36_32_rootChecked : span Sd36_32_RootG 3 4 = true := by decide +kernel
theorem Sd36_32_proper_failG : ∀ zs ∈ Sd36_32_xsM.sublists, zs ≠ Sd36_32_xsM → unorientedCov Sd36_32_pairsG zs = false := by decide +kernel
theorem Sd36_32_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d36_32 Sd36_32_goalM s Sd36_32_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd36_32_rootChecked s hmin (by omega)
  unfold Sd36_32_RootG at hr
  rw [scr_no Sd36_32_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd36_32_cutHit_sound hcut (Sd36_32_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd36_32_SD_eq (by decide +kernel) Sd36_32_ori_ok Sd36_32_cutHitH_sound Sd36_32_checked s hs _ hf.1 (Run.perm hf.2 (Sd36_32_ori_ok h))
theorem Sd36_32_noCircuit : Lower dom_d36_32 roots_d36_32 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd36_32_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd36_32_proper_failG Sd36_32_noRunFull
theorem low_d36_32 : Lower dom_d36_32 roots_d36_32 goalT 7 := Sd36_32_noCircuit

def dom_d4_0 : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
set_option maxRecDepth 100000 in
def roots_d4_0 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd4_0_pairsG : List (Nat × Nat) := [(18, 82), (19, 51), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 88), (81, 83), (81, 89), (81, 113), (96, 97), (96, 98), (96, 104), (112, 113), (112, 114), (112, 120)]
set_option maxRecDepth 100000 in
def Sd4_0_r1sG : List Nat := [18, 19, 19, 24, 24, 25, 25, 26, 26, 27, 27, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 49, 50, 50, 50, 65, 66, 66, 67, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 96, 96, 96, 112, 112, 112]
set_option maxRecDepth 100000 in
def Sd4_0_r2sG : List Nat := [82, 51, 83, 56, 88, 57, 89, 58, 90, 59, 91, 97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 51, 57, 113, 51, 58, 114, 97, 82, 98, 83, 99, 88, 104, 89, 105, 90, 106, 91, 107, 82, 88, 83, 89, 113, 97, 98, 104, 113, 114, 120]
def Sd4_0_mpG : Nat := 2 ^ 54 - 1
set_option maxRecDepth 100000 in
def Sd4_0_pool6G : List Nat := []
def Sd4_0_xsM : List Nat := roots_d4_0.map (· &&& dom_d4_0)
def Sd4_0_goalM : Nat := goalT &&& dom_d4_0
def Sd4_0_NN : Nat → Nat
  | 7 => 2
  | 8 => 1
  | _ => 0
def Sd4_0_dictT : Nat → List Nat
  | 0 => [1085102592571150095, (723401728380766730 * 18446744073709551616 + 723401728380766730), (868082074056920076 * 18446744073709551616 + 868082074056920076), (1080880403494997760 * 18446744073709551616 + 1080880403494997760), (1085086035472220160 * 18446744073709551616 + 1085086035472220160), (1085102592318504960 * 18446744073709551616 + 1085102592318504960), (1085102592571150095 * 18446744073709551616 + 0)]
  | _ => []
def Sd4_0_wireAt (i : Nat) : Nat := (Sd4_0_dictT (i / 64)).getD (i % 64) 0
def Sd4_0_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6]]
  | _ => []
def Sd4_0_stT_L8 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5, 6]]
  | _ => []
def Sd4_0_stT : Nat → Nat → List (List Nat)
  | 7 => Sd4_0_stT_L7
  | 8 => Sd4_0_stT_L8
  | _ => fun _ => []
def Sd4_0_SS (s j : Nat) : List Nat := ((Sd4_0_stT s (j / 64)).getD (j % 64) []).map Sd4_0_wireAt
def Sd4_0_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w))
theorem Sd4_0_SD_eq (s j : Nat) :
    Sd4_0_SD s j = (Sd4_0_SS s j).map (fun w => (w, projBit Sd4_0_r1sG w, projBit Sd4_0_r2sG w)) := rfl
def Sd4_0_htAt (s i : Nat) : Nat := hk 0 (Sd4_0_SS s i)
def Sd4_0_BM : Nat → Nat
  | 7 => 4
  | 8 => 2
  | _ => 1
def Sd4_0_btT_L7 : Nat → List Nat
  | 0 => [0, 1, 1, 2]
  | _ => []
def Sd4_0_btT_L8 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd4_0_btT : Nat → Nat → List Nat
  | 7 => Sd4_0_btT_L7
  | 8 => Sd4_0_btT_L8
  | _ => fun _ => []
def Sd4_0_btAt (s b : Nat) : Nat := (Sd4_0_btT s (b / 64)).getD (b % 64) 0
def Sd4_0_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd4_0_htAt s) (Sd4_0_NN s) h1 4 (Sd4_0_btAt s (h1 % Sd4_0_BM s))
def Sd4_0_idx (s : Nat) (zs : List Nat) : Nat := Sd4_0_idxH s (hk 0 zs)
def Sd4_0_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (73985, 0), (73984, 0), (73988, 0), (2, 0), (73987, 0), (3, 0), (4, 0), (73986, 0), (1, 0)]
  | _ => []
def Sd4_0_CM : Nat → Nat
  | 5 => 1
  | 6 => 12
  | 7 => 23
  | _ => 1
def Sd4_0_cpT_L5 : Nat → List Nat
  | 0 => [106468630593536]
  | _ => []
def Sd4_0_cpT_L6 : Nat → List Nat
  | 0 => [15963235549185, 16873342173185, 6350610890758, 13779279020040, 18771407929347, 19421881761794, 1047290970113, 18990438744073, 8380043886597, 6172113502213, 10761174974465, 4792164286466, 6091559272452, 10881578237954, 5154752954371, 7120374988800, 8872385839104, 11293675945991, 22657176436744, 22769032232961, 22350834696194, 19301478432769, 19506689343490]
  | _ => []
def Sd4_0_cpT_L7 : Nat → List Nat
  | 0 => [1248550060041, 4592730898432, 6132623605760, 2770982207497, 8560751017991, 90397933572, 3613966860288, 9587875053574, 4345645170692, 2022178160649, 10439679475716, 281306398720, 3150062157833, 1877883551744, 3013068259332, 4559672967172, 4629070872576, 9596091432966, 3133400219648, 1535768330244, 642348679177, 4140357320711, 7677138763776, 2382059667465, 2512763420678, 3758064992265, 6007884349440, 8267689426944, 1099814928393, 2775125327878, 10466192392198, 10877276061700, 23924441088, 2675223887881, 6778840678400, 647810711561, 7484575645705, 9868049383424, 6905092964352, 12199147798537, 853219475463, 1706788913156, 9804854853638, 5990280593415]
  | _ => []
def Sd4_0_cpT : Nat → Nat → List Nat
  | 5 => Sd4_0_cpT_L5
  | 6 => Sd4_0_cpT_L6
  | 7 => Sd4_0_cpT_L7
  | _ => fun _ => []
def Sd4_0_cbT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd4_0_cbT_L6 : Nat → List Nat
  | 0 => [0, 2, 6, 7, 8, 9, 11, 12, 14, 20, 20, 21, 23]
  | _ => []
def Sd4_0_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 3, 5, 8, 9, 11, 13, 14, 18, 19, 20, 20, 23, 26, 27, 28, 32, 35, 38, 38, 40, 43, 44]
  | _ => []
def Sd4_0_cbT : Nat → Nat → List Nat
  | 5 => Sd4_0_cbT_L5
  | 6 => Sd4_0_cbT_L6
  | 7 => Sd4_0_cbT_L7
  | _ => fun _ => []
def Sd4_0_cbAt (s b : Nat) : Nat := (Sd4_0_cbT s (b / 64)).getD (b % 64) 0
def Sd4_0_cpAt (s i : Nat) : Nat := (Sd4_0_cpT s (i / 64)).getD (i % 64) 0
def Sd4_0_cvAt (k : Nat) : Nat :=
  let e := (Sd4_0_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd4_0_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d5_0 roots_d5_0 7 s ws hint
  | 1 => checkCutEntry dom_d12_0 roots_d12_0 7 s ws hint
  | 2 => checkCutEntry dom_d6_0 roots_d6_0 7 s ws hint
  | 3 => checkCutEntry dom_d20_16 roots_d20_16 7 s ws hint
  | 4 => checkCutEntry dom_d36_32 roots_d36_32 7 s ws hint
  | _ => false
def Sd4_0_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd4_0_cpAt s) (fun k => Sd4_0_checkCutByIdx s ws (Sd4_0_cvAt k)) (h1 / Sd4_0_CM s) 12
    (Sd4_0_cbAt s (h1 % Sd4_0_CM s)) (Sd4_0_cbAt s (h1 % Sd4_0_CM s + 1))
def Sd4_0_cutHit (s : Nat) (ws : List Nat) : Bool := Sd4_0_cutHitH s (hk 0 ws) ws
theorem Sd4_0_cutHitH_sound {u ys} (h : Sd4_0_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := by
  unfold Sd4_0_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd4_0_checkCutByIdx u ys (Sd4_0_cvAt k) = true := hk1
  unfold Sd4_0_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d12_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d6_0 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d20_16 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d36_32 _ hc
  · contradiction
theorem Sd4_0_cutHit_sound {u ys} (h : Sd4_0_cutHit u ys = true) : ¬ RunD dom_d4_0 Sd4_0_goalM u ys := Sd4_0_cutHitH_sound h
def Sd4_0_symsG : List (List (Nat × Nat)) := []
theorem Sd4_0_symsG_ok : Sd4_0_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d4_0 == dom_d4_0) && (applyMoves ms Sd4_0_goalM == Sd4_0_goalM)) = true := by decide +kernel
def Sd4_0_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd4_0_xsG : List Nat := []
def Sd4_0_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd4_0_symsG cz (hk 0 cz)
def Sd4_0_oriC (zs : List Nat) : List Nat := capply dom_d4_0 Sd4_0_goalM (csel (ckeys Sd4_0_xsG Sd4_0_goalM zs) Sd4_0_netG) zs
def Sd4_0_ori (zs : List Nat) : List Nat := Sd4_0_oriP (Sd4_0_oriC zs)
theorem Sd4_0_ori_ok {u ys} (h : RunD dom_d4_0 Sd4_0_goalM u ys) : RunD dom_d4_0 Sd4_0_goalM u (Sd4_0_ori ys) :=
  pickMin_runD 0 (Sd4_0_oriC ys) (capply_runD (csel (ckeys Sd4_0_xsG Sd4_0_goalM ys) Sd4_0_netG) ys h) Sd4_0_symsG (Sd4_0_oriC ys) (hk 0 (Sd4_0_oriC ys)) Sd4_0_symsG_ok (capply_runD (csel (ckeys Sd4_0_xsG Sd4_0_goalM ys) Sd4_0_netG) ys h)
def Sd4_0_Z (s : Nat) := bar dom_d4_0 Sd4_0_goalM Sd4_0_pairsG Sd4_0_r1sG Sd4_0_r2sG Sd4_0_mpG Sd4_0_SD Sd4_0_SS Sd4_0_NN Sd4_0_htAt Sd4_0_idxH Sd4_0_ori 0 Sd4_0_pool6G Sd4_0_cutHitH s
theorem Sd4_0_z0 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 0 i = true := by omega
theorem Sd4_0_z1 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 1 i = true := by omega
theorem Sd4_0_z2 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 2 i = true := by omega
theorem Sd4_0_z3 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 3 i = true := by omega
theorem Sd4_0_z4 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 4 i = true := by omega
theorem Sd4_0_z5 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 5 i = true := by omega
theorem Sd4_0_z6 : ∀ i, 0 ≤ i → i < 0 → Sd4_0_Z 6 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z7 : ∀ i, 0 ≤ i → i < 2 → Sd4_0_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 7) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_z8 : ∀ i, 0 ≤ i → i < 1 → Sd4_0_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd4_0_Z 8) 1 0 = true)
theorem Sd4_0_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd4_0_NN s, Sd4_0_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd4_0_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd4_0_z8 i (Nat.zero_le i) hi
def Sd4_0_RootG (s : Nat) : Bool :=
  scr dom_d4_0 Sd4_0_goalM s Sd4_0_pool6G Sd4_0_xsM || Sd4_0_cutHit s (Sd4_0_ori Sd4_0_xsM) || found Sd4_0_SS Sd4_0_NN Sd4_0_idx s (Sd4_0_ori Sd4_0_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd4_0_rootChecked : span Sd4_0_RootG 4 5 = true := by decide +kernel
theorem Sd4_0_proper_failG : ∀ zs ∈ Sd4_0_xsM.sublists, zs ≠ Sd4_0_xsM → unorientedCov Sd4_0_pairsG zs = false := by decide +kernel
theorem Sd4_0_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d4_0 Sd4_0_goalM s Sd4_0_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd4_0_rootChecked s hmin (by omega)
  unfold Sd4_0_RootG at hr
  rw [scr_no Sd4_0_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd4_0_cutHit_sound hcut (Sd4_0_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd4_0_SD_eq (by decide +kernel) Sd4_0_ori_ok Sd4_0_cutHitH_sound Sd4_0_checked s hs _ hf.1 (Run.perm hf.2 (Sd4_0_ori_ok h))
theorem Sd4_0_noCircuit : Lower dom_d4_0 roots_d4_0 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd4_0_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd4_0_proper_failG Sd4_0_noRunFull
theorem low_d4_0 : Lower dom_d4_0 roots_d4_0 goalT 9 := Sd4_0_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((17361641481138401520 * 18446744073709551616 + 17361641481138401520), 48, 52)] (by decide +kernel) (by decide +kernel) low_d4_0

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_107667__k10_aux

theorem PEqualNP.Outside.V_meta_107667__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544846930436647773099092082688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277174544846930436647773099092082688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_107667__k10_aux.upper, PEqualNP.Outside.V_meta_107667__k10_aux.lower⟩
