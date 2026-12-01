import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105615__k11_aux

def tabT : ℕ := 0xfffffffffef0fef0 * 2 ^ 64 + 0xfffff000fc000000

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

def dom_d19_1 : Nat := (37529424241186 * 18446744073709551616 + 37529424241186)
set_option maxRecDepth 100000 in
def roots_d19_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_1_pairsG : List (Nat × Nat) := [(5, 69), (9, 73), (13, 45), (13, 77), (33, 97), (37, 45), (37, 101), (41, 45), (41, 105), (65, 69), (65, 73), (65, 97)]
set_option maxRecDepth 100000 in
def Sd19_1_r1sG : List Nat := [5, 9, 13, 13, 33, 37, 37, 41, 41, 65, 65, 65]
set_option maxRecDepth 100000 in
def Sd19_1_r2sG : List Nat := [69, 73, 45, 77, 97, 45, 101, 45, 105, 69, 73, 97]
def Sd19_1_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_1_pool6G : List Nat := []
def Sd19_1_xsM : List Nat := roots_d19_1.map (· &&& dom_d19_1)
def Sd19_1_goalM : Nat := goalT &&& dom_d19_1
def Sd19_1_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd19_1_dictT : Nat → List Nat
  | 0 => [(35321811050528 * 18446744073709551616 + 35321811050528), (37383395353088 * 18446744073709551616 + 37383395353088), (37529424232448 * 18446744073709551616 + 37383395344384), (37529424241186 * 18446744073709551616 + 0), (37529424232448 * 18446744073709551616 + 37529424232448), (37529424240672 * 18446744073709551616 + 37529424232448), (37529424232448 * 18446744073709551616 + 0), (37529424241186 * 18446744073709551616 + 37529424232448), (37383395344384 * 18446744073709551616 + 37383395344384), (37529424241152 * 18446744073709551616 + 37529424241152), (8738 * 18446744073709551616 + 8738), 37529424241186, (37529424241186 * 18446744073709551616 + 35321811050528)]
  | _ => []
def Sd19_1_wireAt (i : Nat) : Nat := (Sd19_1_dictT (i / 64)).getD (i % 64) 0
def Sd19_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 1, 4, 3], [0, 1, 5, 3], [0, 1, 6, 7], [0, 8, 9, 3]]
  | _ => []
def Sd19_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[10, 0, 1, 3], [11, 0, 1, 4], [10, 0, 1, 4, 3], [0, 1, 6, 4, 3], [0, 1, 4, 3], [0, 8, 1, 4, 3], [0, 1, 4, 3, 12], [0, 1, 4, 9, 3], [11, 0, 1, 4, 3]]
  | _ => []
def Sd19_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 4, 3]]
  | _ => []
def Sd19_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_1_stT_L3
  | 4 => Sd19_1_stT_L4
  | 5 => Sd19_1_stT_L5
  | _ => fun _ => []
def Sd19_1_SS (s j : Nat) : List Nat := ((Sd19_1_stT s (j / 64)).getD (j % 64) []).map Sd19_1_wireAt
def Sd19_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_1_SS s j).map (fun w => (w, projBit Sd19_1_r1sG w, projBit Sd19_1_r2sG w))
theorem Sd19_1_SD_eq (s j : Nat) :
    Sd19_1_SD s j = (Sd19_1_SS s j).map (fun w => (w, projBit Sd19_1_r1sG w, projBit Sd19_1_r2sG w)) := rfl
def Sd19_1_htAt (s i : Nat) : Nat := hk 0 (Sd19_1_SS s i)
def Sd19_1_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd19_1_btT_L3 : Nat → List Nat
  | 0 => [0, 2, 5, 5, 5, 5, 5, 5]
  | _ => []
def Sd19_1_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 3, 3, 3, 4, 4, 6, 7, 9, 9, 9]
  | _ => []
def Sd19_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd19_1_btT : Nat → Nat → List Nat
  | 3 => Sd19_1_btT_L3
  | 4 => Sd19_1_btT_L4
  | 5 => Sd19_1_btT_L5
  | _ => fun _ => []
def Sd19_1_btAt (s b : Nat) : Nat := (Sd19_1_btT s (b / 64)).getD (b % 64) 0
def Sd19_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd19_1_htAt s) (Sd19_1_NN s) h1 4 (Sd19_1_btAt s (h1 % Sd19_1_BM s))
def Sd19_1_idx (s : Nat) (zs : List Nat) : Nat := Sd19_1_idxH s (hk 0 zs)
def Sd19_1_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd19_1_CM : Nat → Nat
  | _ => 1
def Sd19_1_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_1_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd19_1_cbAt (s b : Nat) : Nat := (Sd19_1_cbT s (b / 64)).getD (b % 64) 0
def Sd19_1_cpAt (s i : Nat) : Nat := (Sd19_1_cpT s (i / 64)).getD (i % 64) 0
def Sd19_1_cvAt (k : Nat) : Nat :=
  let e := (Sd19_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd19_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd19_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd19_1_cpAt s) (fun k => Sd19_1_checkCutByIdx s ws (Sd19_1_cvAt k)) (h1 / Sd19_1_CM s) 12
    (Sd19_1_cbAt s (h1 % Sd19_1_CM s)) (Sd19_1_cbAt s (h1 % Sd19_1_CM s + 1))
def Sd19_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd19_1_cutHitH s (hk 0 ws) ws
theorem Sd19_1_cutHitH_sound {u ys} (h : Sd19_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d19_1 Sd19_1_goalM u ys := by
  unfold Sd19_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd19_1_checkCutByIdx u ys (Sd19_1_cvAt k) = true := hk1
  unfold Sd19_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd19_1_cutHit_sound {u ys} (h : Sd19_1_cutHit u ys = true) : ¬ RunD dom_d19_1 Sd19_1_goalM u ys := Sd19_1_cutHitH_sound h
def Sd19_1_symsG : List (List (Nat × Nat)) := []
theorem Sd19_1_symsG_ok : Sd19_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_1 == dom_d19_1) && (applyMoves ms Sd19_1_goalM == Sd19_1_goalM)) = true := by decide +kernel
def Sd19_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4), (1, 2, (4278255360 * 18446744073709551616 + 4278255360), 24), (0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd19_1_xsG : List Nat := [(35321811050528 * 18446744073709551616 + 35321811050528), (37383395353088 * 18446744073709551616 + 37383395353088), (37529424232448 * 18446744073709551616 + 37529424232448)]
def Sd19_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_1_symsG cz (hk 0 cz)
def Sd19_1_oriC (zs : List Nat) : List Nat := capply dom_d19_1 Sd19_1_goalM (csel (ckeys Sd19_1_xsG Sd19_1_goalM zs) Sd19_1_netG) zs
def Sd19_1_ori (zs : List Nat) : List Nat := Sd19_1_oriP (Sd19_1_oriC zs)
theorem Sd19_1_ori_ok {u ys} (h : RunD dom_d19_1 Sd19_1_goalM u ys) : RunD dom_d19_1 Sd19_1_goalM u (Sd19_1_ori ys) :=
  pickMin_runD 0 (Sd19_1_oriC ys) (capply_runD (csel (ckeys Sd19_1_xsG Sd19_1_goalM ys) Sd19_1_netG) ys h) Sd19_1_symsG (Sd19_1_oriC ys) (hk 0 (Sd19_1_oriC ys)) Sd19_1_symsG_ok (capply_runD (csel (ckeys Sd19_1_xsG Sd19_1_goalM ys) Sd19_1_netG) ys h)
def Sd19_1_Z (s : Nat) := bar dom_d19_1 Sd19_1_goalM Sd19_1_pairsG Sd19_1_r1sG Sd19_1_r2sG Sd19_1_mpG Sd19_1_SD Sd19_1_SS Sd19_1_NN Sd19_1_htAt Sd19_1_idxH Sd19_1_ori 0 Sd19_1_pool6G Sd19_1_cutHitH s
theorem Sd19_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 0 i = true := by omega
theorem Sd19_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 1 i = true := by omega
theorem Sd19_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 2 i = true := by omega
theorem Sd19_1_z3_0 : span (Sd19_1_Z 3) 4 0 = true := by decide +kernel
theorem Sd19_1_z3_1 : span (Sd19_1_Z 3) 1 4 = true := by decide +kernel
theorem Sd19_1_z3 : ∀ i, 0 ≤ i → i < 5 → Sd19_1_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd19_1_z3_0 i (by omega) (by omega) else span_ok Sd19_1_z3_1 i (by omega) (by omega))
theorem Sd19_1_z4_0 : span (Sd19_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd19_1_z4_1 : span (Sd19_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd19_1_z4_2 : span (Sd19_1_Z 4) 1 8 = true := by decide +kernel
theorem Sd19_1_z4 : ∀ i, 0 ≤ i → i < 9 → Sd19_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd19_1_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd19_1_z4_1 i (by omega) (by omega) else span_ok Sd19_1_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_1_z5 : ∀ i, 0 ≤ i → i < 1 → Sd19_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd19_1_Z 5) 1 0 = true)
theorem Sd19_1_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd19_1_NN s, Sd19_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z5 i (Nat.zero_le i) hi
def Sd19_1_RootG (s : Nat) : Bool :=
  scr dom_d19_1 Sd19_1_goalM s Sd19_1_pool6G Sd19_1_xsM || Sd19_1_cutHit s (Sd19_1_ori Sd19_1_xsM) || found Sd19_1_SS Sd19_1_NN Sd19_1_idx s (Sd19_1_ori Sd19_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_1_rootChecked : span Sd19_1_RootG 3 3 = true := by decide +kernel
theorem Sd19_1_proper_failG : ∀ zs ∈ Sd19_1_xsM.sublists, zs ≠ Sd19_1_xsM → unorientedCov Sd19_1_pairsG zs = false := by decide +kernel
theorem Sd19_1_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d19_1 Sd19_1_goalM s Sd19_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_1_rootChecked s hmin (by omega)
  unfold Sd19_1_RootG at hr
  rw [scr_no Sd19_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_1_cutHit_sound hcut (Sd19_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_1_SD_eq (by decide +kernel) Sd19_1_ori_ok Sd19_1_cutHitH_sound Sd19_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_1_ori_ok h))
theorem Sd19_1_noCircuit : Lower dom_d19_1 roots_d19_1 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd19_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_1_proper_failG Sd19_1_noRunFull
theorem low_d19_1 : Lower dom_d19_1 roots_d19_1 goalT 6 := Sd19_1_noCircuit

def dom_d75_9 : Nat := 2449995581255328256
set_option maxRecDepth 100000 in
def roots_d75_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def Sd75_9_pairsG : List (Nat × Nat) := [(13, 29), (13, 45), (25, 29), (25, 57), (41, 45), (41, 57)]
set_option maxRecDepth 100000 in
def Sd75_9_r1sG : List Nat := [13, 13, 25, 25, 41, 41]
set_option maxRecDepth 100000 in
def Sd75_9_r2sG : List Nat := [29, 45, 29, 57, 45, 57]
def Sd75_9_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd75_9_pool6G : List Nat := []
def Sd75_9_xsM : List Nat := roots_d75_9.map (· &&& dom_d75_9)
def Sd75_9_goalM : Nat := goalT &&& dom_d75_9
def Sd75_9_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd75_9_dictT : Nat → List Nat
  | 0 => [2305878194122661888, 2449958197859975168, 2449995580684894208]
  | _ => []
def Sd75_9_wireAt (i : Nat) : Nat := (Sd75_9_dictT (i / 64)).getD (i % 64) 0
def Sd75_9_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_9_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd75_9_stT : Nat → Nat → List (List Nat)
  | 2 => Sd75_9_stT_L2
  | 3 => Sd75_9_stT_L3
  | _ => fun _ => []
def Sd75_9_SS (s j : Nat) : List Nat := ((Sd75_9_stT s (j / 64)).getD (j % 64) []).map Sd75_9_wireAt
def Sd75_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd75_9_SS s j).map (fun w => (w, projBit Sd75_9_r1sG w, projBit Sd75_9_r2sG w))
theorem Sd75_9_SD_eq (s j : Nat) :
    Sd75_9_SD s j = (Sd75_9_SS s j).map (fun w => (w, projBit Sd75_9_r1sG w, projBit Sd75_9_r2sG w)) := rfl
def Sd75_9_htAt (s i : Nat) : Nat := hk 0 (Sd75_9_SS s i)
def Sd75_9_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd75_9_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd75_9_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd75_9_btT : Nat → Nat → List Nat
  | 2 => Sd75_9_btT_L2
  | 3 => Sd75_9_btT_L3
  | _ => fun _ => []
def Sd75_9_btAt (s b : Nat) : Nat := (Sd75_9_btT s (b / 64)).getD (b % 64) 0
def Sd75_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd75_9_htAt s) (Sd75_9_NN s) h1 4 (Sd75_9_btAt s (h1 % Sd75_9_BM s))
def Sd75_9_idx (s : Nat) (zs : List Nat) : Nat := Sd75_9_idxH s (hk 0 zs)
def Sd75_9_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd75_9_CM : Nat → Nat
  | _ => 1
def Sd75_9_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_9_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd75_9_cbAt (s b : Nat) : Nat := (Sd75_9_cbT s (b / 64)).getD (b % 64) 0
def Sd75_9_cpAt (s i : Nat) : Nat := (Sd75_9_cpT s (i / 64)).getD (i % 64) 0
def Sd75_9_cvAt (k : Nat) : Nat :=
  let e := (Sd75_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd75_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd75_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd75_9_cpAt s) (fun k => Sd75_9_checkCutByIdx s ws (Sd75_9_cvAt k)) (h1 / Sd75_9_CM s) 12
    (Sd75_9_cbAt s (h1 % Sd75_9_CM s)) (Sd75_9_cbAt s (h1 % Sd75_9_CM s + 1))
def Sd75_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd75_9_cutHitH s (hk 0 ws) ws
theorem Sd75_9_cutHitH_sound {u ys} (h : Sd75_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d75_9 Sd75_9_goalM u ys := by
  unfold Sd75_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd75_9_checkCutByIdx u ys (Sd75_9_cvAt k) = true := hk1
  unfold Sd75_9_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd75_9_cutHit_sound {u ys} (h : Sd75_9_cutHit u ys = true) : ¬ RunD dom_d75_9 Sd75_9_goalM u ys := Sd75_9_cutHitH_sound h
def Sd75_9_symsG : List (List (Nat × Nat)) := []
theorem Sd75_9_symsG_ok : Sd75_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d75_9 == dom_d75_9) && (applyMoves ms Sd75_9_goalM == Sd75_9_goalM)) = true := by decide +kernel
def Sd75_9_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd75_9_xsG : List Nat := [2305878194122661888, 2449958197859975168, 2449995580684894208]
def Sd75_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd75_9_symsG cz (hk 0 cz)
def Sd75_9_oriC (zs : List Nat) : List Nat := capply dom_d75_9 Sd75_9_goalM (csel (ckeys Sd75_9_xsG Sd75_9_goalM zs) Sd75_9_netG) zs
def Sd75_9_ori (zs : List Nat) : List Nat := Sd75_9_oriP (Sd75_9_oriC zs)
theorem Sd75_9_ori_ok {u ys} (h : RunD dom_d75_9 Sd75_9_goalM u ys) : RunD dom_d75_9 Sd75_9_goalM u (Sd75_9_ori ys) :=
  pickMin_runD 0 (Sd75_9_oriC ys) (capply_runD (csel (ckeys Sd75_9_xsG Sd75_9_goalM ys) Sd75_9_netG) ys h) Sd75_9_symsG (Sd75_9_oriC ys) (hk 0 (Sd75_9_oriC ys)) Sd75_9_symsG_ok (capply_runD (csel (ckeys Sd75_9_xsG Sd75_9_goalM ys) Sd75_9_netG) ys h)
def Sd75_9_Z (s : Nat) := bar dom_d75_9 Sd75_9_goalM Sd75_9_pairsG Sd75_9_r1sG Sd75_9_r2sG Sd75_9_mpG Sd75_9_SD Sd75_9_SS Sd75_9_NN Sd75_9_htAt Sd75_9_idxH Sd75_9_ori 0 Sd75_9_pool6G Sd75_9_cutHitH s
theorem Sd75_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd75_9_Z 0 i = true := by omega
theorem Sd75_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd75_9_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_9_z2 : ∀ i, 0 ≤ i → i < 1 → Sd75_9_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd75_9_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_9_z3 : ∀ i, 0 ≤ i → i < 1 → Sd75_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd75_9_Z 3) 1 0 = true)
theorem Sd75_9_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd75_9_NN s, Sd75_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd75_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd75_9_z3 i (Nat.zero_le i) hi
def Sd75_9_RootG (s : Nat) : Bool :=
  scr dom_d75_9 Sd75_9_goalM s Sd75_9_pool6G Sd75_9_xsM || Sd75_9_cutHit s (Sd75_9_ori Sd75_9_xsM) || found Sd75_9_SS Sd75_9_NN Sd75_9_idx s (Sd75_9_ori Sd75_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd75_9_rootChecked : span Sd75_9_RootG 2 2 = true := by decide +kernel
theorem Sd75_9_proper_failG : ∀ zs ∈ Sd75_9_xsM.sublists, zs ≠ Sd75_9_xsM → unorientedCov Sd75_9_pairsG zs = false := by decide +kernel
theorem Sd75_9_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d75_9 Sd75_9_goalM s Sd75_9_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd75_9_rootChecked s hmin (by omega)
  unfold Sd75_9_RootG at hr
  rw [scr_no Sd75_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd75_9_cutHit_sound hcut (Sd75_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd75_9_SD_eq (by decide +kernel) Sd75_9_ori_ok Sd75_9_cutHitH_sound Sd75_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd75_9_ori_ok h))
theorem Sd75_9_noCircuit : Lower dom_d75_9 roots_d75_9 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd75_9_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd75_9_proper_failG Sd75_9_noRunFull
theorem low_d75_9 : Lower dom_d75_9 roots_d75_9 goalT 4 := Sd75_9_noCircuit

def dom_d11_9 : Nat := (2449995581255328256 * 18446744073709551616 + 2449995581255328256)
set_option maxRecDepth 100000 in
def roots_d11_9 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_9 : Lower dom_d11_9 roots_d11_9 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2449995581255328256 * 18446744073709551616 + 0), 9, 73)] (by decide +kernel) (by decide +kernel) low_d75_9

def dom_d51_17 : Nat := (572653568 * 18446744073709551616 + 572653568)
set_option maxRecDepth 100000 in
def roots_d51_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def isoMv_d51_17 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]
theorem lowT_d51_17 : Lower dom_d75_9 roots_d75_9 (applyMoves isoMv_d51_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d75_9
theorem low_d51_17 : Lower dom_d51_17 roots_d51_17 goalT 4 :=
  lower_iso isoMv_d51_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d51_17

def dom_d35_1 : Nat := (572662306 * 18446744073709551616 + 572662306)
set_option maxRecDepth 100000 in
def roots_d35_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_1 : Lower dom_d35_1 roots_d35_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((572653568 * 18446744073709551616 + 572653568), 13, 29)] (by decide +kernel) (by decide +kernel) low_d51_17

def dom_d71_5 : Nat := 2314885530818453536
set_option maxRecDepth 100000 in
def roots_d71_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d71_5 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d71_5 : Lower dom_d75_9 roots_d75_9 (applyMoves isoMv_d71_5 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d75_9
theorem low_d71_5 : Lower dom_d71_5 roots_d71_5 goalT 4 :=
  lower_iso isoMv_d71_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d71_5

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2314885530818453536 * 18446744073709551616 + 0), 5, 69)] (by decide +kernel) (by decide +kernel) low_d71_5

def dom_d67_1 : Nat := 2459565876494606882
set_option maxRecDepth 100000 in
def roots_d67_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_1 : Lower dom_d67_1 roots_d67_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2314885530818453536, 25, 29)] (by decide +kernel) (by decide +kernel) low_d71_5

def dom_d19_17 : Nat := (2459528347070365696 * 18446744073709551616 + 2459528347070365696)
set_option maxRecDepth 100000 in
def roots_d19_17 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_17 : Lower dom_d19_17 roots_d19_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2459528346497712128 * 18446744073709551616 + 2459528346497712128), 17, 49)] (by decide +kernel) (by decide +kernel) low_d51_17

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_1_pairsG : List (Nat × Nat) := [(9, 73), (17, 49), (25, 57), (25, 89), (33, 49), (33, 97), (41, 57), (41, 105), (65, 73), (65, 97), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd7_1_r1sG : List Nat := [9, 17, 25, 25, 33, 33, 41, 41, 65, 65, 81, 81]
set_option maxRecDepth 100000 in
def Sd7_1_r2sG : List Nat := [73, 49, 57, 89, 49, 97, 57, 105, 73, 97, 89, 113]
def Sd7_1_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_1_pool6G : List Nat := []
def Sd7_1_xsM : List Nat := roots_d7_1.map (· &&& dom_d7_1)
def Sd7_1_goalM : Nat := goalT &&& dom_d7_1
def Sd7_1_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd7_1_dictT : Nat → List Nat
  | 0 => [(144117387132666368 * 18446744073709551616 + 144117387132666368), (144678138062962688 * 18446744073709551616 + 144678138062962688), (144680345642467328 * 18446744073709551616 + 144680345642467328), (144680345676153346 * 18446744073709551616 + 0)]
  | _ => []
def Sd7_1_wireAt (i : Nat) : Nat := (Sd7_1_dictT (i / 64)).getD (i % 64) 0
def Sd7_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_1_stT_L3
  | _ => fun _ => []
def Sd7_1_SS (s j : Nat) : List Nat := ((Sd7_1_stT s (j / 64)).getD (j % 64) []).map Sd7_1_wireAt
def Sd7_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_1_SS s j).map (fun w => (w, projBit Sd7_1_r1sG w, projBit Sd7_1_r2sG w))
theorem Sd7_1_SD_eq (s j : Nat) :
    Sd7_1_SD s j = (Sd7_1_SS s j).map (fun w => (w, projBit Sd7_1_r1sG w, projBit Sd7_1_r2sG w)) := rfl
def Sd7_1_htAt (s i : Nat) : Nat := hk 0 (Sd7_1_SS s i)
def Sd7_1_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd7_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_1_btT : Nat → Nat → List Nat
  | 3 => Sd7_1_btT_L3
  | _ => fun _ => []
def Sd7_1_btAt (s b : Nat) : Nat := (Sd7_1_btT s (b / 64)).getD (b % 64) 0
def Sd7_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_1_htAt s) (Sd7_1_NN s) h1 4 (Sd7_1_btAt s (h1 % Sd7_1_BM s))
def Sd7_1_idx (s : Nat) (zs : List Nat) : Nat := Sd7_1_idxH s (hk 0 zs)
def Sd7_1_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd7_1_CM : Nat → Nat
  | _ => 1
def Sd7_1_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_1_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd7_1_cbAt (s b : Nat) : Nat := (Sd7_1_cbT s (b / 64)).getD (b % 64) 0
def Sd7_1_cpAt (s i : Nat) : Nat := (Sd7_1_cpT s (i / 64)).getD (i % 64) 0
def Sd7_1_cvAt (k : Nat) : Nat :=
  let e := (Sd7_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd7_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_1_cpAt s) (fun k => Sd7_1_checkCutByIdx s ws (Sd7_1_cvAt k)) (h1 / Sd7_1_CM s) 12
    (Sd7_1_cbAt s (h1 % Sd7_1_CM s)) (Sd7_1_cbAt s (h1 % Sd7_1_CM s + 1))
def Sd7_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_1_cutHitH s (hk 0 ws) ws
theorem Sd7_1_cutHitH_sound {u ys} (h : Sd7_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_1 Sd7_1_goalM u ys := by
  unfold Sd7_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_1_checkCutByIdx u ys (Sd7_1_cvAt k) = true := hk1
  unfold Sd7_1_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd7_1_cutHit_sound {u ys} (h : Sd7_1_cutHit u ys = true) : ¬ RunD dom_d7_1 Sd7_1_goalM u ys := Sd7_1_cutHitH_sound h
def Sd7_1_symsG : List (List (Nat × Nat)) := [[((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18446744069414584320, 32)]]
theorem Sd7_1_symsG_ok : Sd7_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_1 == dom_d7_1) && (applyMoves ms Sd7_1_goalM == Sd7_1_goalM)) = true := by decide +kernel
def Sd7_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd7_1_xsG : List Nat := []
def Sd7_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_1_symsG cz (hk 0 cz)
def Sd7_1_oriC (zs : List Nat) : List Nat := capply dom_d7_1 Sd7_1_goalM (csel (ckeys Sd7_1_xsG Sd7_1_goalM zs) Sd7_1_netG) zs
def Sd7_1_ori (zs : List Nat) : List Nat := Sd7_1_oriP (Sd7_1_oriC zs)
theorem Sd7_1_ori_ok {u ys} (h : RunD dom_d7_1 Sd7_1_goalM u ys) : RunD dom_d7_1 Sd7_1_goalM u (Sd7_1_ori ys) :=
  pickMin_runD 0 (Sd7_1_oriC ys) (capply_runD (csel (ckeys Sd7_1_xsG Sd7_1_goalM ys) Sd7_1_netG) ys h) Sd7_1_symsG (Sd7_1_oriC ys) (hk 0 (Sd7_1_oriC ys)) Sd7_1_symsG_ok (capply_runD (csel (ckeys Sd7_1_xsG Sd7_1_goalM ys) Sd7_1_netG) ys h)
def Sd7_1_Z (s : Nat) := bar dom_d7_1 Sd7_1_goalM Sd7_1_pairsG Sd7_1_r1sG Sd7_1_r2sG Sd7_1_mpG Sd7_1_SD Sd7_1_SS Sd7_1_NN Sd7_1_htAt Sd7_1_idxH Sd7_1_ori 0 Sd7_1_pool6G Sd7_1_cutHitH s
theorem Sd7_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_1_Z 0 i = true := by omega
theorem Sd7_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_1_Z 1 i = true := by omega
theorem Sd7_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_1_Z 3) 1 0 = true)
theorem Sd7_1_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd7_1_NN s, Sd7_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_1_z3 i (Nat.zero_le i) hi
def Sd7_1_RootG (s : Nat) : Bool :=
  scr dom_d7_1 Sd7_1_goalM s Sd7_1_pool6G Sd7_1_xsM || Sd7_1_cutHit s (Sd7_1_ori Sd7_1_xsM) || found Sd7_1_SS Sd7_1_NN Sd7_1_idx s (Sd7_1_ori Sd7_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_1_rootChecked : span Sd7_1_RootG 1 3 = true := by decide +kernel
theorem Sd7_1_proper_failG : ∀ zs ∈ Sd7_1_xsM.sublists, zs ≠ Sd7_1_xsM → unorientedCov Sd7_1_pairsG zs = false := by decide +kernel
theorem Sd7_1_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d7_1 Sd7_1_goalM s Sd7_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_1_rootChecked s hmin (by omega)
  unfold Sd7_1_RootG at hr
  rw [scr_no Sd7_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_1_cutHit_sound hcut (Sd7_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_1_SD_eq (by decide +kernel) Sd7_1_ori_ok Sd7_1_cutHitH_sound Sd7_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_1_ori_ok h))
theorem Sd7_1_noCircuit : Lower dom_d7_1 roots_d7_1 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd7_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_1_proper_failG Sd7_1_noRunFull
theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 4 := Sd7_1_noCircuit

def dom_d11_1 : Nat := (9570295239278626 * 18446744073709551616 + 9570295239278626)
set_option maxRecDepth 100000 in
def roots_d11_1 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d11_1 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d11_1 : Lower dom_d7_1 roots_d7_1 (applyMoves isoMv_d11_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d7_1
theorem low_d11_1 : Lower dom_d11_1 roots_d11_1 goalT 4 :=
  lower_iso isoMv_d11_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d11_1

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd3_1_pairsG : List (Nat × Nat) := [(5, 69), (9, 73), (13, 29), (13, 45), (13, 77), (17, 49), (21, 29), (21, 53), (21, 85), (25, 29), (25, 57), (25, 89), (33, 49), (33, 97), (37, 45), (37, 53), (37, 101), (41, 45), (41, 57), (41, 105), (65, 69), (65, 73), (65, 97), (81, 85), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd3_1_r1sG : List Nat := [5, 9, 13, 13, 13, 17, 21, 21, 21, 25, 25, 25, 33, 33, 37, 37, 37, 41, 41, 41, 65, 65, 65, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd3_1_r2sG : List Nat := [69, 73, 29, 45, 77, 49, 29, 53, 85, 29, 57, 89, 49, 97, 45, 53, 101, 45, 57, 105, 69, 73, 97, 85, 89, 113]
def Sd3_1_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd3_1_pool6G : List Nat := []
def Sd3_1_xsM : List Nat := roots_d3_1.map (· &&& dom_d3_1)
def Sd3_1_goalM : Nat := goalT &&& dom_d3_1
def Sd3_1_NN : Nat → Nat
  | 3 => 1
  | 4 => 11
  | 5 => 87
  | 6 => 111
  | 7 => 20
  | 8 => 1
  | _ => 0
def Sd3_1_dictT : Nat → List Nat
  | 0 => [(2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256), (2459565876458823680 * 18446744073709551616 + 2459528347034583040), (2459565876494606882 * 18446744073709551616 + 2459565875921944576), (153124723828458016 * 18446744073709551616 + 153124723828458016), (2459528347070365696 * 18446744073709551616 + 2459528347070365696), (2459565875921944576 * 18446744073709551616 + 2459565875921944576), (2459565876494606882 * 18446744073709551616 + 0), (2459565876458823680 * 18446744073709551616 + 2459565876458823680), (2459565876494606882 * 18446744073709551616 + 2459528347034583040), (2459565876494606882 * 18446744073709551616 + 2459528347070365696), (572531232 * 18446744073709551616 + 572531232), (2305878194122661888 * 18446744073709551616 + 2305878194122661888), (2449995581255328256 * 18446744073709551616 + 2449958197859975168), (2459565876494606882 * 18446744073709551616 + 2305878194122661888), (2459565876494606882 * 18446744073709551616 + 2459565876458823680), (2459565875921944576 * 18446744073709551616 + 572662306), (2459565876458823680 * 18446744073709551616 + 2459565876458815488), (538976288 * 18446744073709551616 + 538976288), (2449995581255328256 * 18446744073709551616 + 2305878194122661888), (2459565730465718784 * 18446744073709551616 + 2459563531442462720), (2459565876494606882 * 18446744073709551616 + 570434048), (2459565876460920864 * 18446744073709551616 + 2459565876460920864), (2459565876492378624 * 18446744073709551616 + 2459565876492378624), (572662306 * 18446744073709551616 + 572662306), (2459002917951119904 * 18446744073709551616 + 2459002917951119904), (2459565876494598144 * 18446744073709551616 + 2459565876494598144), 572662306, (2459563531442462720 * 18446744073709551616 + 2459563531442462720), (2459565876494606882 * 18446744073709551616 + 2314885530818445312), (572662306 * 18446744073709551616 + 538976288), 2459565876494606882, (9570295239278626 * 18446744073709551616 + 9570295239278626), (144680345676153346 * 18446744073709551616 + 144680345676153346), (2449995581255328256 * 18446744073709551616 + 2449995580684894208), (2314885530818453536 * 18446744073709551616 + 0), (2459565876494606882 * 18446744073709551616 + 2314885530818453536), (9570295239278626 * 18446744073709551616 + 153687682371944994), 153687682371944994, (37529424241186 * 18446744073709551616 + 37529424241186), (2459002917951119904 * 18446744073709551616 + 2449995581255328256), (2459002917951111168 * 18446744073709551616 + 2459002917951111168), 37529424241186, (35783202 * 18446744073709551616 + 35783202), (2459565876460920864 * 18446744073709551616 + 2459565875921944576), (2459565876492378624 * 18446744073709551616 + 2459565876458823680), (2459565875921944576 * 18446744073709551616 + 0), (153687682371944994 * 18446744073709551616 + 153687682371944994), (2459565876494598144 * 18446744073709551616 + 2314885530818445312), (2459528347034583040 * 18446744073709551616 + 2459528347034583040), (2305878194122661888 * 18446744073709551616 + 2305843009750564864), (2314885530279477248 * 18446744073709551616 + 2314885530279477248), 9570295809712674, (2228258 * 18446744073709551616 + 572662306), (2449995581221773312 * 18446744073709551616 + 2449995581221773312), 2459565876494598144, (2459565876492378624 * 18446744073709551616 + 2459565875921944576), (2459565876494606848 * 18446744073709551616 + 2459565876494598144), (2459565876494606882 * 18446744073709551616 + 2314885530279477248), (2459565876494606882 * 18446744073709551616 + 2449995581255328256), (144680345676153346 * 18446744073709551616 + 144715667487203874), (2449995581255319552 * 18446744073709551616 + 2449995581255319552), 2459528347070365696, 2459565875921944576]
  | 1 => [(2449995580684894208 * 18446744073709551616 + 2449995580684894208), (572662306 * 18446744073709551616 + 0), (2459565875955630594 * 18446744073709551616 + 2459565875955630594), (2314885530816356352 * 18446744073709551616 + 2314885530816356352), (2459565876492378624 * 18446744073709551616 + 2449995581255328256), (2459565876494598144 * 18446744073709551616 + 2459528347070365696), (2314885530818453536 * 18446744073709551616 + 2305878194122661888), (2459528493099253794 * 18446744073709551616 + 2459528493099253794), (2459563668881416224 * 18446744073709551616 + 2459563668881416224), (2314885393379500032 * 18446744073709551616 + 2314885393379500032), (2459563668881416224 * 18446744073709551616 + 2459528347070365696), (2459565875924172834 * 18446744073709551616 + 2459565875924172834), (2315448489361940514 * 18446744073709551616 + 2315448489361940514)]
  | _ => []
def Sd3_1_wireAt (i : Nat) : Nat := (Sd3_1_dictT (i / 64)).getD (i % 64) 0
def Sd3_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd3_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 5, 6, 7], [0, 1, 6, 2, 7], [0, 1, 6, 8, 9], [0, 1, 8, 10, 3], [11, 12, 5, 6, 7], [0, 13, 6, 14, 10], [0, 1, 6, 10, 15], [0, 1, 5, 16, 3], [0, 1, 17, 7, 10], [18, 19, 5, 6, 7], [0, 1, 5, 16]]
  | _ => []
def Sd3_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 19, 5, 20, 6, 7], [0, 1, 5, 6, 7, 21], [12, 5, 6, 22, 23, 7], [24, 12, 25, 5, 6, 7], [12, 25, 5, 6, 26, 7], [27, 0, 1, 6, 10, 3], [0, 1, 5, 6, 14, 10], [12, 25, 5, 28, 6, 7], [0, 1, 5, 6, 7, 29], [30, 0, 1, 5, 6, 7], [31, 32, 33, 5, 6], [12, 0, 1, 6, 10, 3], [0, 34, 1, 6, 10, 3], [0, 1, 6, 14, 10], [24, 35, 1, 5, 36], [37, 0, 5, 6, 7], [0, 1, 6, 8, 7, 10], [38, 0, 1, 5, 6, 7], [0, 1, 5, 8, 7, 3], [12, 0, 13, 6, 7, 10], [0, 1, 5, 8, 26, 7], [0, 1, 5, 6, 7, 15], [31, 24, 0, 1, 10], [39, 0, 19, 6, 7], [39, 0, 40, 6, 7], [24, 12, 25, 5, 7], [0, 1, 41, 5, 6, 7], [18, 1, 5, 6, 7, 36], [42, 31, 0, 1, 6], [43, 0, 1, 5, 6, 7], [39, 0, 1, 44, 7], [0, 19, 5, 6, 45, 7], [24, 39, 32, 0, 7], [24, 32, 0, 5, 7], [27, 0, 1, 5, 46], [24, 0, 19, 5, 6, 7], [0, 19, 5, 6, 26, 7], [31, 39, 32, 0, 6], [24, 0, 40, 5, 6, 7], [39, 32, 33, 6, 7], [0, 40, 5, 6, 26, 7], [32, 33, 5, 6, 7], [47, 25, 5, 6, 7], [0, 1, 5, 6, 48, 7], [0, 1, 49, 6, 8, 7], [50, 0, 1, 5, 6, 7], [24, 0, 1, 5, 44, 7], [27, 0, 1, 5, 6, 7], [0, 1, 5, 44, 26, 7], [32, 0, 6, 10, 3], [24, 0, 19, 5, 7], [11, 0, 1, 5, 6, 7], [47, 0, 1, 6, 7, 10], [39, 35, 1, 6, 36], [24, 0, 40, 5, 7], [32, 51, 5, 22, 7], [27, 0, 1, 5, 46, 3], [52, 0, 1, 5, 6, 7], [53, 0, 1, 5, 6, 7], [12, 25, 5, 6, 8, 7], [0, 54, 5, 6, 23, 7], [0, 1, 5, 6, 8, 7], [42, 32, 0, 6, 7], [31, 24, 39, 0, 1]]
  | 1 => [[55, 0, 1, 5, 6, 7], [24, 32, 0, 7, 10], [31, 24, 0, 1, 5], [39, 12, 25, 6, 7], [53, 0, 1, 5, 56, 7], [0, 1, 5, 56, 57, 7], [0, 1, 5, 6, 58, 59], [60, 0, 1, 6, 7, 10], [24, 35, 1, 5, 6, 36], [35, 1, 5, 6, 26, 36], [0, 61, 25, 5, 6, 7], [50, 0, 1, 6, 7, 10], [12, 0, 1, 6, 14, 10], [27, 0, 1, 6, 7, 10], [53, 0, 1, 5, 7], [27, 0, 1, 6, 10], [0, 1, 5, 6, 45, 7], [32, 33, 6, 7, 10], [31, 24, 32, 0, 5], [32, 51, 1, 5, 22, 7], [24, 32, 33, 5, 7], [0, 1, 5, 6, 14, 3], [62, 31, 24, 0, 1]]
  | _ => []
def Sd3_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[32, 0, 5, 6, 7, 36], [39, 0, 1, 6, 7, 3], [27, 0, 1, 5, 6, 7, 3], [63, 31, 0, 1, 5, 6], [12, 0, 1, 5, 6, 8, 7], [0, 1, 5, 6, 8, 7], [32, 0, 64, 5, 6, 7], [24, 32, 0, 5, 6, 7], [31, 12, 0, 1, 5, 6], [31, 0, 1, 5, 6], [0, 34, 1, 5, 6, 7], [31, 24, 0, 1, 5], [24, 0, 1, 5, 7, 36], [0, 1, 6, 10, 3], [51, 1, 5, 22, 7], [12, 0, 1, 5, 6, 7, 14], [31, 24, 0, 1, 5, 6, 7], [0, 1, 5, 6, 7, 14], [65, 24, 0, 1, 5, 7], [62, 31, 0, 1, 6], [24, 12, 0, 1, 5, 6, 7], [31, 0, 1, 5, 6, 10], [24, 32, 0, 1, 5, 6, 7], [12, 0, 1, 5, 28, 6, 7], [24, 0, 1, 25, 5, 6, 7], [0, 61, 1, 5, 6, 7], [0, 19, 5, 6, 7], [31, 51, 0, 1, 5, 6], [0, 1, 5, 6, 66, 7], [24, 35, 0, 1, 5, 6, 7], [67, 0, 1, 5, 6, 7], [32, 0, 6, 7, 10], [31, 39, 0, 1, 6], [0, 5, 6, 68, 7], [12, 0, 1, 6, 7, 10], [0, 1, 6, 7, 10], [24, 0, 1, 7, 10], [39, 0, 1, 6, 7, 36], [0, 1, 6, 69, 7], [32, 33, 5, 6, 7], [31, 0, 1, 5, 6, 3], [0, 34, 1, 5, 6, 7, 3], [0, 1, 5, 6, 44, 7], [32, 0, 5, 6, 26, 7], [31, 0, 1, 5, 6, 26, 7], [18, 0, 1, 5, 6, 7], [70, 0, 1, 5, 6, 7], [18, 24, 0, 1, 5, 7], [12, 25, 5, 6, 7], [32, 33, 0, 5, 6, 7], [0, 13, 1, 6, 7, 10], [32, 0, 5, 71, 6, 7], [32, 0, 1, 5, 6, 26, 7], [12, 0, 1, 5, 6, 26, 7], [35, 0, 1, 5, 6, 26, 7], [24, 32, 0, 5, 7], [32, 33, 0, 1, 5, 6, 7], [31, 24, 0, 1, 5, 7], [0, 1, 25, 5, 6, 26, 7], [32, 0, 5, 72, 6, 7], [12, 0, 5, 6, 23, 7], [32, 12, 0, 5, 6, 7], [42, 0, 1, 6, 7], [32, 0, 5, 6, 7]]
  | 1 => [[0, 1, 6, 7, 10, 3], [24, 32, 0, 1, 5, 7], [32, 0, 5, 6, 22, 7], [32, 0, 5, 6, 7, 10], [32, 0, 1, 5, 72, 6, 7], [32, 51, 0, 5, 6, 7], [24, 12, 0, 1, 5, 7], [24, 0, 1, 5, 7], [35, 1, 5, 6, 36], [24, 0, 1, 25, 5, 7], [12, 0, 1, 5, 6, 7], [0, 1, 5, 46, 3], [24, 35, 0, 1, 5, 7], [31, 24, 0, 1, 5, 6], [0, 64, 1, 5, 6, 7, 36], [12, 0, 1, 5, 6, 7, 10], [0, 1, 5, 6, 22, 23, 7], [32, 0, 1, 5, 6, 22, 7], [73, 0, 1, 5, 6, 7], [0, 40, 5, 6, 7], [24, 0, 1, 5, 22, 7], [32, 51, 0, 1, 5, 6, 7], [24, 0, 1, 5, 6, 7, 36], [0, 1, 74, 6, 7], [39, 32, 0, 6, 7], [47, 0, 1, 5, 6, 7], [31, 39, 0, 1, 6, 7], [0, 13, 1, 5, 6, 7], [32, 0, 5, 6, 7, 3], [39, 32, 0, 1, 6, 7], [24, 39, 0, 1, 7], [31, 0, 1, 6, 10], [0, 1, 5, 44, 7], [39, 12, 0, 1, 6, 7], [32, 0, 5, 6, 75, 7], [27, 0, 1, 5, 6, 7], [24, 0, 1, 5, 7, 3], [39, 0, 1, 25, 6, 7], [39, 0, 1, 6, 22, 7], [12, 0, 1, 5, 6, 7, 3], [39, 35, 0, 1, 6, 7], [0, 1, 5, 6, 7, 3], [0, 1, 5, 6, 7, 58], [31, 0, 1, 5, 6, 26], [31, 32, 0, 5, 6], [0, 1, 5, 6, 26, 7, 36], [32, 0, 76, 5, 6, 7]]
  | _ => []
def Sd3_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 72, 6, 7], [0, 1, 5, 6, 22, 7], [0, 1, 5, 6, 7, 3], [32, 0, 1, 5, 6, 7], [51, 0, 1, 5, 6, 7], [0, 1, 5, 6, 7], [0, 1, 25, 5, 6, 7], [0, 1, 6, 7, 10], [32, 0, 5, 6, 7], [35, 0, 1, 5, 6, 7], [24, 0, 1, 5, 6, 7], [0, 1, 5, 6, 26, 7], [31, 0, 1, 5, 6], [24, 0, 1, 5, 7], [0, 1, 5, 6, 7, 36], [12, 0, 1, 5, 6, 7], [31, 0, 1, 5, 6, 7], [0, 1, 5, 6, 7, 10], [0, 1, 5, 46, 6, 7], [39, 0, 1, 6, 7]]
  | _ => []
def Sd3_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 1, 5, 6, 7]]
  | _ => []
def Sd3_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd3_1_stT_L3
  | 4 => Sd3_1_stT_L4
  | 5 => Sd3_1_stT_L5
  | 6 => Sd3_1_stT_L6
  | 7 => Sd3_1_stT_L7
  | 8 => Sd3_1_stT_L8
  | _ => fun _ => []
def Sd3_1_SS (s j : Nat) : List Nat := ((Sd3_1_stT s (j / 64)).getD (j % 64) []).map Sd3_1_wireAt
def Sd3_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd3_1_SS s j).map (fun w => (w, projBit Sd3_1_r1sG w, projBit Sd3_1_r2sG w))
theorem Sd3_1_SD_eq (s j : Nat) :
    Sd3_1_SD s j = (Sd3_1_SS s j).map (fun w => (w, projBit Sd3_1_r1sG w, projBit Sd3_1_r2sG w)) := rfl
def Sd3_1_htAt (s i : Nat) : Nat := hk 0 (Sd3_1_SS s i)
def Sd3_1_BM : Nat → Nat
  | 3 => 2
  | 4 => 17
  | 5 => 131
  | 6 => 167
  | 7 => 31
  | 8 => 2
  | _ => 1
def Sd3_1_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 1, 2, 2, 4, 6, 6, 6, 6, 7, 8, 8, 8, 9, 9, 10]
  | _ => []
def Sd3_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 1, 2, 3, 3, 4, 7, 7, 7, 8, 8, 8, 8, 9, 11, 11, 11, 12, 12, 14, 15, 16, 16, 18, 20, 21, 23, 24, 24, 25, 27, 27, 27, 28, 28, 28, 28, 29, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 34, 34, 34, 36, 38, 40, 42, 43]
  | 1 => [44, 44, 44, 44, 45, 46, 46, 48, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 52, 56, 57, 57, 57, 57, 58, 58, 58, 58, 58, 58, 58, 58, 58, 59, 59, 60, 61, 61, 63, 63, 64, 67, 67, 70, 70, 70, 70, 71, 73, 74, 74, 74, 75, 75, 77, 77, 78, 78, 79, 80, 80]
  | 2 => [84, 86, 87]
  | _ => []
def Sd3_1_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 7, 8, 8, 9, 10, 12, 14, 15, 15, 17, 19, 19, 19, 19, 19, 19, 20, 22, 23, 24, 28, 28, 29, 29, 29, 30, 30, 31, 31, 32, 32, 32, 32, 33, 33, 33, 34, 34, 35, 36, 37, 38, 38, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 43, 43, 43, 43, 44]
  | 1 => [45, 46, 48, 48, 48, 48, 50, 50, 51, 53, 53, 53, 53, 53, 53, 54, 57, 58, 59, 60, 60, 62, 64, 64, 64, 65, 66, 67, 68, 69, 69, 70, 71, 72, 73, 74, 74, 74, 75, 75, 77, 79, 79, 79, 82, 85, 85, 85, 86, 87, 88, 89, 91, 91, 91, 91, 91, 91, 91, 93, 93, 94, 96, 96]
  | 2 => [96, 96, 97, 98, 99, 100, 102, 102, 102, 103, 103, 105, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 111]
  | _ => []
def Sd3_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 4, 5, 5, 6, 6, 6, 6, 6, 6, 7, 8, 9, 9, 10, 12, 13, 14, 16, 16, 17, 18, 18, 18, 18, 19, 20, 20]
  | _ => []
def Sd3_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd3_1_btT : Nat → Nat → List Nat
  | 3 => Sd3_1_btT_L3
  | 4 => Sd3_1_btT_L4
  | 5 => Sd3_1_btT_L5
  | 6 => Sd3_1_btT_L6
  | 7 => Sd3_1_btT_L7
  | 8 => Sd3_1_btT_L8
  | _ => fun _ => []
def Sd3_1_btAt (s b : Nat) : Nat := (Sd3_1_btT s (b / 64)).getD (b % 64) 0
def Sd3_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd3_1_htAt s) (Sd3_1_NN s) h1 4 (Sd3_1_btAt s (h1 % Sd3_1_BM s))
def Sd3_1_idx (s : Nat) (zs : List Nat) : Nat := Sd3_1_idxH s (hk 0 zs)
def Sd3_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (827068931, 0), (6, 0), (5, 0), (8, 0), (10, 0), (2, 0), (1, 0), (340525568, 0), (272892416, 0), (268702208, 0), (4, 0), (608961024, 0), (823552, 0), (608977408, 0), (1091310080, 0), (843874816, 0), (7, 0), (807171, 0), (1108087296, 0), (810287616, 0), (807169, 0), (541590016, 0), (3, 0), (558383616, 0), (57600, 0), (1095533056, 0), (24832, 0), (315651, 0), (9, 0), (823554, 0), (577795, 0), (786688, 0), (1091342848, 0), (540928, 0), (823555, 0), (16644, 0), (41216, 0), (262400, 0), (524544, 0), (8448, 0), (803072, 0), (528640, 0), (823558, 0), (790787, 0), (53507, 0), (315649, 0), (262404, 0), (577793, 0), (790784, 0), (266496, 0), (16640, 0), (545030, 0), (819456, 0)]
  | _ => []
def Sd3_1_CM : Nat → Nat
  | 3 => 2
  | 4 => 38
  | 5 => 311
  | 6 => 214
  | 7 => 3
  | _ => 1
def Sd3_1_cpT_L3 : Nat → List Nat
  | 0 => [54538325458944, 56353719189505]
  | _ => []
def Sd3_1_cpT_L4 : Nat → List Nat
  | 0 => [6775097458699, 214005317632, 392668446724, 2001783947267, 3183159934992, 1810107006988, 7216255860756, 252362358787, 2619171209221, 7213887979524, 5457942872070, 5044256899092, 6430075846663, 1633539588099, 2919067090959, 3843625386001, 4004288724995, 5853475307524, 6416602955776, 2364258975755, 2904577540100, 312054054912, 2425374048258, 1737201025027, 6053885116420, 6811455914005, 7394725199894, 1151209111561, 2262125707264, 1852083208197, 4807805566995, 6214185451525, 1463687774218, 2078175068174, 5652205600768, 6855551680514, 3717438242834, 4547818029056, 6355575898112, 6545272143883, 2420519796739, 3262181015561, 3530516332561, 75060609026, 1432466882560, 5389882884099, 5998668349447, 7271118798849, 570860503046, 3215083962376, 1090182053897, 2548305690629, 493276495877, 1604394614787, 5507599695872, 2035095568384, 5927479607307, 1043085000712, 2256421715971, 4724213612555, 1653588885515, 2928138452997, 5159157760015, 2029146603525]
  | 1 => [2457903038464, 3303671726085, 5373467426820, 780015960070, 1028999282695, 2987158798351, 1862446284813, 3626181591044, 6274004353027, 6300944826383]
  | _ => []
def Sd3_1_cpT_L5_g0 : Nat → List Nat
  | 0 => [825764020262, 872289665035, 297642295307, 379885584407, 412690743307, 556594888711, 588996935686, 279289659426, 287979274249, 893317480450, 581569871895, 394611195931, 838353420299, 335786410021, 346867302400, 559243067430, 849641668611, 221170630667, 384448725009, 809821405187, 258857041925, 465264967685, 482020950027, 261405343756, 736847986699, 842034315275, 259220439047, 516232380442, 698932265002, 322385739776, 156487188482, 458956144687, 194769190923, 314003423235, 615600357378, 267809980422, 584244330526, 88080711712, 167328153612, 238209204230, 356305403904, 492749324291, 530992332807, 568193318929, 670520180787, 100939333658, 284867821568, 422155190298, 437508767750, 736069419011, 473380814851, 65094811651, 750388314115, 59573796871, 90548731907, 340073906193, 738217623579, 87213473815, 133205524487, 329048588296, 782601224203, 807673659409, 904888647683, 394055843843]
  | 1 => [165418434571, 173440237577, 426268753931, 678597034019, 34761277454, 53748563979, 185003737088, 74704158720, 353657815043, 376718098438, 10888937478, 56481349649, 622484389888, 771113811988, 841900490775, 171781652515, 292773953566, 178158174219, 79363047433, 350125621279, 126929534978, 326697353245, 561096753183, 595706576900, 604952657937, 6724780035, 212874428423, 814479704075, 815923789830, 170533781515, 216052596739, 268340625437, 765151608849, 14599061528, 184927322116, 445832953885, 806913245186, 69261787139, 121205686307, 386947153927, 592969924611, 768149815307, 447913066507, 276121387021, 42048618500, 212306165766, 35218522118, 494191181854, 490150952967, 853350350854, 43290263558, 787583336486, 201812410374, 712946286629, 873088483331, 21817851930, 249369329667, 555702747147, 589862731805, 294373425180, 238280900649, 505344557084, 69074419727, 268761759790]
  | 2 => [846698708995, 863172821039, 674167455744, 242248646659, 318573314054, 870667124738, 35534143492, 282098139147, 562497585172, 675087187985, 877235601415, 182822699011, 251922087939, 722606882819, 453274959879, 9813295111, 502951968785, 666230063110, 193066500113, 275042729991, 757779005446, 894890213381, 896776273948, 155152875526, 829523886091, 62471602187, 846933590023, 57125371921, 135158300701, 691679002626, 520309374979, 339531530251, 407460708352, 5492637702, 594358566918, 14289928192, 224562774022, 850022039559, 780126650406, 854907682839, 168098136067, 209896472579, 543586385931, 794195722261, 122136428550, 259321626641, 261541068803, 390843793414, 720401137671, 38706020374, 588305661963, 737954103303, 92239626269, 127070502915, 145923637255, 349387423748, 449966964740, 472870551563, 732465856541, 903367294982, 111137390615, 227973398551, 447199772689, 533185822727]
  | 3 => [229631131659, 380437790723, 694899900420, 869036261399, 119572791330, 251566424067, 36318478342, 60945137675, 215707156509, 710371770389, 823291215909, 36098473984, 283779334155, 761262243843, 400666918923, 702764417035, 282739015691, 291680354307, 310351233047, 634513260546, 192220037120, 31747801117, 34543697931, 53859385361, 166411567115, 176776544263, 233388310565, 407205117952, 612854726663, 144149446659, 386649423902, 449361870855, 519637696529, 668055437337, 838020235288, 373599567901, 693907292177, 750574436369, 136542093348, 184367841320, 319066079239, 865255489576, 304308879407, 460953092134, 549451268100, 190965088297, 756007763974, 375034544130, 577992130563, 672491634692, 692499709969, 354439856145, 192474710021, 320518750215, 343814307876, 643331325963, 5192941579, 48626532358, 704742490119, 904181645323, 26148536320, 40353071107, 501077049350, 630051373063]
  | 4 => [835930488875, 183879467019, 286998855691, 885292204038, 635819524123, 216821661699, 77109002257, 315896365067, 791814995974, 167439630350, 224731725827, 278141730845, 292605329437, 895498059783, 186956251140, 825602670599, 199010549763, 12519407639, 138126688293, 253371351051, 656027353095, 672055033868, 700379234311, 896713490450, 23510908939, 186789003270, 825096929284, 904937406514, 642235367424, 839336198146, 210300239899, 385775894539, 22271885335, 196590829575, 227565764637, 401087463431, 437750005771, 903508262915, 411844739077, 583271514115, 692577042443, 86497689607, 282224623624, 291185688605, 478253285399, 544709410819, 903400783889, 642120876035, 270331936791, 798765088820, 810942398470, 239994798091, 512557842461, 804066754571, 168979529731, 629703507997, 723528974342, 805916442647, 264716156946, 821113454619, 457153642499, 611743825956, 366074658834, 610013937681]
  | 5 => [813506101273, 424373452811, 456473378819, 123853537286, 560021635074, 679200489483, 743228375043, 546572009481, 381997809675, 793579618315, 680397701143, 759885070338, 436172488706, 744633663499, 536822546435, 581761761283, 804704681990, 127450873863, 577104248859, 388301193227, 466133385259, 735394791426, 757506375698, 122652655619, 167685586952, 368857186331, 241399693315, 469857665029, 567959617543, 714930454551, 80312008715, 567491887121, 336408346627, 397740539929, 849693048854, 20212809753, 191284051991, 368621256715, 79307210758, 689796546571, 73608396808, 244486570028, 599038623747, 704289177647, 832577798144, 503588585472, 879110324226, 18484363287, 80829218823, 145945788422, 515286564901, 248650924035, 388939120646, 519764181007, 639548457010, 61972611078, 44365578269, 307929874462, 422493290502, 648651341831, 148454965252, 429760446475, 772282122251, 303752806404]
  | 6 => [829528866833, 144509435934, 225790525443, 335096643600, 614309625863, 256405864493, 92141846531, 322568650759, 341620293637, 467376996397, 183110926336, 808731148295, 555724505115, 815511764995, 56496226306, 548117151769, 295735197701, 479865995277, 509347102750, 863929434114, 77544554503, 142409465859, 893404577837, 696869781524, 97188249607, 232002158598, 364990431255, 135859273739, 198798540807, 539260026886, 625840750609, 112367566881, 405225144335, 186842546183, 294615646237, 602785382406, 858808713261, 871107657735, 345926664222, 628406812679, 838198820875, 159535529995, 373908570114, 393470476294, 517894111249, 749661061126, 588972038, 282473988125, 631316545543, 697031589891, 868248059953, 311147954191, 488684060685, 451254812675, 132351590425, 483045146631, 586232627200, 546844180500, 771384082449, 781903986717, 749842202647, 871490191397, 84153532447, 286709972995]
  | 7 => [563602522115, 88371232774, 409232211985, 201674129425, 98542288923, 742066225175, 690091458567, 33533394946, 361998385159, 493945421847, 628256997423, 201492725767, 704916553751, 245811773451, 250409648130, 29709631491, 490433609757, 329580547, 312476237831, 375817830411, 834487255064, 320423985172, 630644867083, 350591188995, 488127201309, 513917124631, 247549263883, 13720748038, 28401336348, 282831814674, 303417327622, 558199275549, 189707321344, 349416390667, 483127263239, 600182226947, 456261632, 20947468288, 173219184658, 494883176451, 25903300617, 211427393578, 732902653967, 234950623275, 56367513604, 220530278423, 242727911435, 327491780612, 439515021312, 212491436035, 511523553303, 742623019014, 691850838045, 892864823299, 241860673553, 287852724227, 801137426461, 188116172806, 771658940419, 624799252503, 239413493760, 602859110449, 750164180995, 684627263511]
  | _ => []
def Sd3_1_cpT_L5_g1 : Nat → List Nat
  | 0 => [784022175744, 340736933890, 511479906310, 248661147648, 444145139723, 460714737667, 509511467033, 646771769367, 494215102466, 130994405399, 213973991456, 270110162947, 318116921349, 404716191746, 367521628163, 432043786269, 657093820439, 744863170560, 106512842755, 701540663300, 483351330852, 583900135447, 210172248064, 275852886033, 726155722759, 204264177664, 266868752391, 326605406242, 517333975067, 94003658755, 260131258379, 286541021213, 770643656727, 41397977118, 153282609191, 172679102466, 202099458050, 228857217047, 638630559746, 75185651730, 842069442564, 140451315750, 395499012099, 578335277064, 706182119435, 556873089027, 713729441792, 440185651229, 707310256134, 762256424967, 702933762055, 344030248971, 776565489664, 204764938263, 554229760006, 804839096323, 241855365126, 785668374535, 816800202752, 397431209989, 353469595680, 336887087121, 392500215811, 768349634571]
  | 1 => [55499423762, 681223651335, 429689929731, 738076590080, 47464185887, 839823523856, 27807121435, 70844416003, 191279398918, 302291222539, 383126536203, 71889321991, 330653696011, 794236878884, 289805500445, 721015144451, 400778395696, 873743187984, 634237943814, 713407791115, 903888633881, 375944314892, 831712460806, 153118507025, 630771351578, 29953490969, 545490993181, 54287663115, 139221663760, 488042004487, 4175298563, 897786445835, 581840732183, 641753808903, 743659339783, 368551526423, 573001302023, 657608081414, 631674306566, 471163535363, 815874834447, 250691715095, 294722338823, 653974700038, 382827036702]
  | _ => []
def Sd3_1_cpT_L5 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd3_1_cpT_L5_g0 (c % 8)
  | 1 => Sd3_1_cpT_L5_g1 (c % 8)
  | _ => []
def Sd3_1_cpT_L6 : Nat → List Nat
  | 0 => [773655232519, 783297478685, 855992827941, 762959429632, 934612566023, 876117753879, 1104386392075, 222761254918, 517808324608, 118382919686, 885920563200, 226383626269, 1155897098244, 15824584710, 712916860965, 922119766018, 1190866321431, 537509822481, 412783935515, 1186704588803, 51923386397, 380908077059, 431936569344, 273298227206, 457747988497, 544120373259, 99438559245, 344731680791, 893219438599, 1083098923008, 401279221789, 773498142770, 934589694001, 281233195047, 537894322203, 763822669824, 1021307191307, 1231138062347, 122545504263, 878120927232, 1297758486555, 48910696459, 99939188761, 295702298631, 686347583505, 1260031967232, 417270988825, 962518646826, 347366555671, 712322187271, 1139292438530, 1237719056384, 94041997315, 303604563970, 377572163611, 803730817047, 1097669410822, 5838405655, 7271415831, 546460598309, 234757357579, 144800743430, 210011422731, 1038987755531]
  | 1 => [468513849344, 363216175111, 521733210112, 992684212226, 507091353611, 825980944407, 740832903171, 992757809159, 122487832613, 783262416928, 1021553344519, 1131302223899, 1263697920003, 50144083981, 136516468761, 786860212235, 220339503111, 250814726169, 372746027014, 1063524302871, 410167803927, 633993756678, 1005499252765, 1091871637515, 1308523495427, 585355952128, 176144711697, 422354878470, 52630585344, 729370656795, 1204195229713, 1290567614481, 454862831627, 513531707392, 697375391746, 935118635021, 1021491019801, 1128560197632, 1024181862407, 30317674496, 251326562333, 979628851203, 669889789954, 675395207197, 765653090304, 229013651498, 279005626397, 280575868939, 66283307012, 425479897117, 796562817035, 798308892679, 283052408843, 592297656320, 63983648791, 1187032137728, 479271845894, 824536268807, 975357607959, 1024938999819, 1101838221315, 1108018659367, 1111311384587, 155274248229]
  | 2 => [210195251253, 555175903235, 597800976395, 48733159426, 855357980695, 378193051659, 475851063303, 636169420811, 1055487754278, 379749335057, 473581289472, 1032362721283, 768662372365, 855034757145, 655920398336, 49757421600, 1305745948675, 54818897943, 1136355901440, 863764086790, 300015616011, 1076253032471, 245036679200, 955480932358, 532005715985, 1062926417926, 1222821150743, 262929121280, 851189563442, 1078423388183, 43738988597, 442243284995, 496044343325, 881293000727, 1025828913158, 227936501764, 1101447757827, 1298550751239, 502733864966, 247831789579, 660053622801, 694740320262, 119297605634, 425663725605, 925922426922, 147571998747, 352749486091, 359539343371, 729222873111, 1102927167491, 628007501831, 152408948738, 676994809879, 897596981265, 983969366033, 23638310935, 287794855936, 1128505278471, 717253050375, 1285622398999, 200735522822, 272682385435, 96472858624, 439685021730]
  | 3 => [1032546549787, 217688899607, 244922843142, 1154181627907, 30490361863, 277987590167, 602570162193, 127650496541, 333493567488, 413990125568, 1063790641163, 1227800051719, 807618347015, 172673597457, 259207462949, 532189544490, 1176532353041, 72275197955, 487231782914, 591779397632, 897493303302, 473689096230, 923813216256, 1122366914563, 108565364736, 690556633094, 188798074886, 389248581635, 475620966403, 115254886411, 423313932299, 307261341719, 873707339783, 38184747008, 866090287131, 225479163910, 1070132559895, 622009909271, 1151758499869, 1255203930129, 269390905394, 352933314592, 708792549382, 167037304832, 225407467522, 878018494503, 1224746074115, 135101743110, 297966108675, 551874134022, 822430400519, 1193195667462, 365733281834, 759994253315, 811022745625, 1004019122199, 1154365456434, 128005111819, 894418812928, 1276594356235, 73949052957, 388142071837, 801738063875, 1169454006283]
  | 4 => [288227655683, 994377662464, 1143245897765, 1199824437271, 446071504945, 1192207384614, 210149900294, 929437253639, 972621021184, 760507400215, 915329449990, 1040138108928, 1244635856902, 186477051936, 321668382726, 1274861060119, 14261354502, 1150721785862, 1244185821207, 296043610118, 348916285451, 1222322946101, 257124532247, 511067488259, 597439873027, 1056343851031, 39882653707, 295971913728, 844811403266, 847600025625, 1119695077382, 1206067462161, 702348525591, 987909193778, 600030576646, 710082822144, 1241143443479, 288838844419, 354631221259, 1215851069440, 166826409990, 598552150022, 668444590091, 779805327366, 156336652295, 494667890711, 225591296000, 775121403953, 964983259136, 1206428368903, 562339053575, 797869998129, 1165946388491, 1297369726978, 144513499175, 173771653122, 177497309190, 363881758743, 556351488029, 1191880687623, 1192445673478, 208343728151, 347932721152, 384704315394]
  | 5 => [555146346507, 198938591232, 642784034843, 1235312377863, 1048128192523, 1275056816128, 394771693574, 499969228811, 1226989109248, 663093248, 1033338814471, 432053813277, 315411660823, 409740902437, 184625528843, 390506217495, 1192518746154, 59135033344, 485551374343, 659999096838, 212066566151, 452041113607, 1116843802647, 778381754379, 979747995648, 1100862062609, 447505563677, 12775653399, 412579004416, 994582528027, 1194663084032, 310962225154, 986057670679, 1149464477703, 114095030297, 419165372454, 626915934210, 455268761602, 625710792715, 812793593863, 1244840722435, 269503037440, 1013262516256, 277980839942, 353725579267, 364353224715, 1297553555456, 610240167942, 640524288053, 674973941771, 403303497734, 312436588567, 586646224919, 1089748140035, 1282003566621, 43359993894, 442527318053, 641440546818, 1028677107719, 395750277143, 608495403015, 743318945798, 1072625352704, 331607113734]
  | 6 => [124033105922, 159959941143, 264347648002, 361372057600, 806004195334, 953919209479, 216071340081, 856029855755, 293288083462, 684704399367, 1050312441856, 1213409263639, 473648136192, 1171426508817, 518070009885, 626917965835, 696506843139, 654255587357, 342826221574, 693258158080, 108138397719, 264620998662, 807556415488, 1300570636294, 29374677003, 1131097292800, 133180358659, 426541645831, 716765986822, 1101045891121, 352707018763, 447689392167, 631942676493, 718315061273, 937663529013, 209891950615, 965788303383, 1167154544640, 882200870918, 900746182658, 968573255691, 1257450700802]
  | _ => []
def Sd3_1_cpT_L7 : Nat → List Nat
  | 0 => [74922291888128, 84674960424960, 2723847798784, 33420655198208]
  | _ => []
def Sd3_1_cpT : Nat → Nat → List Nat
  | 3 => Sd3_1_cpT_L3
  | 4 => Sd3_1_cpT_L4
  | 5 => Sd3_1_cpT_L5
  | 6 => Sd3_1_cpT_L6
  | 7 => Sd3_1_cpT_L7
  | _ => fun _ => []
def Sd3_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 2, 2]
  | _ => []
def Sd3_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 5, 5, 7, 10, 10, 11, 13, 19, 21, 23, 27, 27, 28, 29, 29, 32, 36, 40, 43, 46, 48, 50, 52, 55, 57, 60, 60, 61, 61, 63, 66, 67, 67, 70, 72, 74]
  | _ => []
def Sd3_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 7, 10, 11, 13, 17, 20, 23, 26, 29, 30, 32, 35, 35, 36, 37, 45, 49, 50, 51, 52, 53, 57, 63, 64, 66, 67, 68, 71, 74, 79, 81, 82, 83, 84, 89, 93, 93, 95, 97, 101, 103, 106, 107, 107, 108, 110, 112, 114, 116, 116, 119, 123, 124, 126, 130, 130, 130, 131, 131, 134, 139, 139]
  | 1 => [140, 142, 143, 146, 151, 153, 154, 155, 158, 158, 159, 161, 163, 166, 168, 172, 177, 178, 180, 188, 189, 189, 192, 192, 192, 195, 196, 196, 198, 203, 206, 207, 208, 212, 213, 221, 227, 229, 230, 234, 235, 237, 237, 239, 240, 243, 244, 248, 252, 257, 259, 260, 261, 262, 265, 269, 270, 272, 273, 273, 280, 284, 286, 288]
  | 2 => [288, 292, 294, 297, 297, 302, 303, 304, 307, 310, 314, 316, 317, 318, 321, 323, 326, 326, 326, 327, 328, 330, 332, 333, 334, 337, 339, 343, 346, 350, 352, 352, 354, 355, 358, 360, 361, 362, 365, 367, 369, 369, 371, 375, 376, 380, 380, 380, 383, 385, 385, 385, 385, 389, 390, 394, 396, 398, 398, 398, 400, 404, 407, 408]
  | 3 => [411, 415, 417, 420, 422, 425, 427, 430, 431, 435, 436, 437, 437, 438, 440, 441, 443, 444, 445, 446, 449, 450, 451, 452, 454, 455, 455, 457, 459, 461, 462, 463, 463, 465, 469, 471, 474, 474, 475, 480, 484, 488, 491, 492, 496, 497, 500, 500, 500, 501, 502, 504, 505, 507, 508, 511, 511, 513, 515, 516, 520, 521, 526, 526]
  | 4 => [528, 529, 530, 532, 534, 537, 541, 543, 545, 547, 551, 551, 553, 553, 553, 557, 557, 559, 561, 562, 563, 565, 568, 571, 571, 572, 573, 576, 576, 577, 578, 580, 582, 587, 590, 591, 592, 593, 594, 597, 597, 599, 601, 603, 606, 608, 609, 611, 614, 614, 614, 615, 615, 617, 620, 621]
  | _ => []
def Sd3_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 5, 7, 9, 11, 13, 17, 18, 20, 23, 26, 29, 30, 33, 34, 38, 41, 43, 46, 47, 48, 49, 50, 52, 54, 57, 60, 61, 61, 64, 65, 68, 70, 72, 74, 75, 76, 77, 80, 84, 89, 89, 90, 92, 94, 96, 101, 102, 103, 106, 106, 106, 109, 109, 112, 116, 118, 118, 120, 127, 131, 133, 133]
  | 1 => [134, 137, 140, 142, 143, 144, 145, 147, 148, 148, 150, 152, 155, 157, 158, 158, 158, 163, 165, 166, 166, 167, 170, 173, 173, 174, 175, 178, 179, 183, 186, 188, 190, 193, 196, 198, 198, 199, 201, 201, 203, 204, 205, 209, 213, 214, 216, 218, 218, 219, 221, 223, 225, 227, 229, 229, 232, 235, 236, 239, 240, 240, 244, 247]
  | 2 => [248, 249, 251, 252, 253, 254, 256, 259, 260, 262, 265, 265, 269, 272, 275, 276, 276, 278, 282, 283, 288, 290, 293, 296, 300, 302, 304, 306, 310, 311, 317, 321, 324, 326, 329, 331, 332, 332, 332, 333, 333, 334, 334, 334, 337, 337, 340, 343, 345, 346, 347, 351, 353, 354, 356, 357, 361, 362, 363, 367, 368, 370, 370, 371]
  | 3 => [371, 371, 375, 379, 383, 383, 384, 390, 392, 396, 398, 401, 402, 404, 408, 410, 414, 418, 418, 419, 420, 422, 426]
  | _ => []
def Sd3_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 3, 4]
  | _ => []
def Sd3_1_cbT : Nat → Nat → List Nat
  | 3 => Sd3_1_cbT_L3
  | 4 => Sd3_1_cbT_L4
  | 5 => Sd3_1_cbT_L5
  | 6 => Sd3_1_cbT_L6
  | 7 => Sd3_1_cbT_L7
  | _ => fun _ => []
def Sd3_1_cbAt (s b : Nat) : Nat := (Sd3_1_cbT s (b / 64)).getD (b % 64) 0
def Sd3_1_cpAt (s i : Nat) : Nat := (Sd3_1_cpT s (i / 64)).getD (i % 64) 0
def Sd3_1_cvAt (k : Nat) : Nat :=
  let e := (Sd3_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd3_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_1 roots_d19_1 6 s ws hint
  | 1 => checkCutEntry dom_d11_9 roots_d11_9 5 s ws hint
  | 2 => checkCutEntry dom_d35_1 roots_d35_1 5 s ws hint
  | 3 => checkCutEntry dom_d7_5 roots_d7_5 5 s ws hint
  | 4 => checkCutEntry dom_d67_1 roots_d67_1 5 s ws hint
  | 5 => checkCutEntry dom_d75_9 roots_d75_9 4 s ws hint
  | 6 => checkCutEntry dom_d19_17 roots_d19_17 5 s ws hint
  | 7 => checkCutEntry dom_d71_5 roots_d71_5 4 s ws hint
  | 8 => checkCutEntry dom_d7_1 roots_d7_1 4 s ws hint
  | 9 => checkCutEntry dom_d51_17 roots_d51_17 4 s ws hint
  | 10 => checkCutEntry dom_d11_1 roots_d11_1 4 s ws hint
  | _ => false
def Sd3_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd3_1_cpAt s) (fun k => Sd3_1_checkCutByIdx s ws (Sd3_1_cvAt k)) (h1 / Sd3_1_CM s) 12
    (Sd3_1_cbAt s (h1 % Sd3_1_CM s)) (Sd3_1_cbAt s (h1 % Sd3_1_CM s + 1))
def Sd3_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd3_1_cutHitH s (hk 0 ws) ws
theorem Sd3_1_cutHitH_sound {u ys} (h : Sd3_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := by
  unfold Sd3_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd3_1_checkCutByIdx u ys (Sd3_1_cvAt k) = true := hk1
  unfold Sd3_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d75_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d71_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d51_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d11_1 _ hc
  · contradiction
theorem Sd3_1_cutHit_sound {u ys} (h : Sd3_1_cutHit u ys = true) : ¬ RunD dom_d3_1 Sd3_1_goalM u ys := Sd3_1_cutHitH_sound h
def Sd3_1_symsG : List (List (Nat × Nat)) := []
theorem Sd3_1_symsG_ok : Sd3_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d3_1 == dom_d3_1) && (applyMoves ms Sd3_1_goalM == Sd3_1_goalM)) = true := by decide +kernel
def Sd3_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
set_option maxRecDepth 100000 in
def Sd3_1_xsG : List Nat := [(2314885530818453536 * 18446744073709551616 + 2314885530818453536), (2449995581255328256 * 18446744073709551616 + 2449995581255328256)]
def Sd3_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd3_1_symsG cz (hk 0 cz)
def Sd3_1_oriC (zs : List Nat) : List Nat := capply dom_d3_1 Sd3_1_goalM (csel (ckeys Sd3_1_xsG Sd3_1_goalM zs) Sd3_1_netG) zs
def Sd3_1_ori (zs : List Nat) : List Nat := Sd3_1_oriP (Sd3_1_oriC zs)
theorem Sd3_1_ori_ok {u ys} (h : RunD dom_d3_1 Sd3_1_goalM u ys) : RunD dom_d3_1 Sd3_1_goalM u (Sd3_1_ori ys) :=
  pickMin_runD 0 (Sd3_1_oriC ys) (capply_runD (csel (ckeys Sd3_1_xsG Sd3_1_goalM ys) Sd3_1_netG) ys h) Sd3_1_symsG (Sd3_1_oriC ys) (hk 0 (Sd3_1_oriC ys)) Sd3_1_symsG_ok (capply_runD (csel (ckeys Sd3_1_xsG Sd3_1_goalM ys) Sd3_1_netG) ys h)
def Sd3_1_Z (s : Nat) := bar dom_d3_1 Sd3_1_goalM Sd3_1_pairsG Sd3_1_r1sG Sd3_1_r2sG Sd3_1_mpG Sd3_1_SD Sd3_1_SS Sd3_1_NN Sd3_1_htAt Sd3_1_idxH Sd3_1_ori 0 Sd3_1_pool6G Sd3_1_cutHitH s
theorem Sd3_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 0 i = true := by omega
theorem Sd3_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 1 i = true := by omega
theorem Sd3_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd3_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 3) 1 0 = true)
theorem Sd3_1_z4_0 : span (Sd3_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd3_1_z4_1 : span (Sd3_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd3_1_z4_2 : span (Sd3_1_Z 4) 3 8 = true := by decide +kernel
theorem Sd3_1_z4 : ∀ i, 0 ≤ i → i < 11 → Sd3_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd3_1_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd3_1_z4_1 i (by omega) (by omega) else span_ok Sd3_1_z4_2 i (by omega) (by omega)))
theorem Sd3_1_z5_0 : span (Sd3_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd3_1_z5_1 : span (Sd3_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd3_1_z5_2 : span (Sd3_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd3_1_z5_3 : span (Sd3_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd3_1_z5_4 : span (Sd3_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd3_1_z5_5 : span (Sd3_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd3_1_z5_6 : span (Sd3_1_Z 5) 4 24 = true := by decide +kernel
theorem Sd3_1_z5_7 : span (Sd3_1_Z 5) 4 28 = true := by decide +kernel
theorem Sd3_1_z5_8 : span (Sd3_1_Z 5) 4 32 = true := by decide +kernel
theorem Sd3_1_z5_9 : span (Sd3_1_Z 5) 4 36 = true := by decide +kernel
theorem Sd3_1_z5_10 : span (Sd3_1_Z 5) 4 40 = true := by decide +kernel
theorem Sd3_1_z5_11 : span (Sd3_1_Z 5) 4 44 = true := by decide +kernel
theorem Sd3_1_z5_12 : span (Sd3_1_Z 5) 4 48 = true := by decide +kernel
theorem Sd3_1_z5_13 : span (Sd3_1_Z 5) 4 52 = true := by decide +kernel
theorem Sd3_1_z5_14 : span (Sd3_1_Z 5) 4 56 = true := by decide +kernel
theorem Sd3_1_z5_15 : span (Sd3_1_Z 5) 4 60 = true := by decide +kernel
theorem Sd3_1_z5_16 : span (Sd3_1_Z 5) 4 64 = true := by decide +kernel
theorem Sd3_1_z5_17 : span (Sd3_1_Z 5) 4 68 = true := by decide +kernel
theorem Sd3_1_z5_18 : span (Sd3_1_Z 5) 4 72 = true := by decide +kernel
theorem Sd3_1_z5_19 : span (Sd3_1_Z 5) 4 76 = true := by decide +kernel
theorem Sd3_1_z5_20 : span (Sd3_1_Z 5) 4 80 = true := by decide +kernel
theorem Sd3_1_z5_21 : span (Sd3_1_Z 5) 3 84 = true := by decide +kernel
theorem Sd3_1_z5 : ∀ i, 0 ≤ i → i < 87 → Sd3_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 44 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd3_1_z5_0 i (by omega) (by omega) else span_ok Sd3_1_z5_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd3_1_z5_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd3_1_z5_3 i (by omega) (by omega) else span_ok Sd3_1_z5_4 i (by omega) (by omega)))) else (if h2 : i < 32 then (if h3 : i < 24 then span_ok Sd3_1_z5_5 i (by omega) (by omega) else (if h4 : i < 28 then span_ok Sd3_1_z5_6 i (by omega) (by omega) else span_ok Sd3_1_z5_7 i (by omega) (by omega))) else (if h3 : i < 36 then span_ok Sd3_1_z5_8 i (by omega) (by omega) else (if h4 : i < 40 then span_ok Sd3_1_z5_9 i (by omega) (by omega) else span_ok Sd3_1_z5_10 i (by omega) (by omega))))) else (if h1 : i < 64 then (if h2 : i < 52 then (if h3 : i < 48 then span_ok Sd3_1_z5_11 i (by omega) (by omega) else span_ok Sd3_1_z5_12 i (by omega) (by omega)) else (if h3 : i < 56 then span_ok Sd3_1_z5_13 i (by omega) (by omega) else (if h4 : i < 60 then span_ok Sd3_1_z5_14 i (by omega) (by omega) else span_ok Sd3_1_z5_15 i (by omega) (by omega)))) else (if h2 : i < 76 then (if h3 : i < 68 then span_ok Sd3_1_z5_16 i (by omega) (by omega) else (if h4 : i < 72 then span_ok Sd3_1_z5_17 i (by omega) (by omega) else span_ok Sd3_1_z5_18 i (by omega) (by omega))) else (if h3 : i < 80 then span_ok Sd3_1_z5_19 i (by omega) (by omega) else (if h4 : i < 84 then span_ok Sd3_1_z5_20 i (by omega) (by omega) else span_ok Sd3_1_z5_21 i (by omega) (by omega))))))
theorem Sd3_1_z6_0 : span (Sd3_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd3_1_z6_1 : span (Sd3_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd3_1_z6_2 : span (Sd3_1_Z 6) 4 8 = true := by decide +kernel
theorem Sd3_1_z6_3 : span (Sd3_1_Z 6) 4 12 = true := by decide +kernel
theorem Sd3_1_z6_4 : span (Sd3_1_Z 6) 4 16 = true := by decide +kernel
theorem Sd3_1_z6_5 : span (Sd3_1_Z 6) 4 20 = true := by decide +kernel
theorem Sd3_1_z6_6 : span (Sd3_1_Z 6) 4 24 = true := by decide +kernel
theorem Sd3_1_z6_7 : span (Sd3_1_Z 6) 4 28 = true := by decide +kernel
theorem Sd3_1_z6_8 : span (Sd3_1_Z 6) 4 32 = true := by decide +kernel
theorem Sd3_1_z6_9 : span (Sd3_1_Z 6) 4 36 = true := by decide +kernel
theorem Sd3_1_z6_10 : span (Sd3_1_Z 6) 4 40 = true := by decide +kernel
theorem Sd3_1_z6_11 : span (Sd3_1_Z 6) 4 44 = true := by decide +kernel
theorem Sd3_1_z6_12 : span (Sd3_1_Z 6) 4 48 = true := by decide +kernel
theorem Sd3_1_z6_13 : span (Sd3_1_Z 6) 4 52 = true := by decide +kernel
theorem Sd3_1_z6_14 : span (Sd3_1_Z 6) 4 56 = true := by decide +kernel
theorem Sd3_1_z6_15 : span (Sd3_1_Z 6) 4 60 = true := by decide +kernel
theorem Sd3_1_z6_16 : span (Sd3_1_Z 6) 4 64 = true := by decide +kernel
theorem Sd3_1_z6_17 : span (Sd3_1_Z 6) 4 68 = true := by decide +kernel
theorem Sd3_1_z6_18 : span (Sd3_1_Z 6) 4 72 = true := by decide +kernel
theorem Sd3_1_z6_19 : span (Sd3_1_Z 6) 4 76 = true := by decide +kernel
theorem Sd3_1_z6_20 : span (Sd3_1_Z 6) 4 80 = true := by decide +kernel
theorem Sd3_1_z6_21 : span (Sd3_1_Z 6) 4 84 = true := by decide +kernel
theorem Sd3_1_z6_22 : span (Sd3_1_Z 6) 4 88 = true := by decide +kernel
theorem Sd3_1_z6_23 : span (Sd3_1_Z 6) 4 92 = true := by decide +kernel
theorem Sd3_1_z6_24 : span (Sd3_1_Z 6) 4 96 = true := by decide +kernel
theorem Sd3_1_z6_25 : span (Sd3_1_Z 6) 4 100 = true := by decide +kernel
theorem Sd3_1_z6_26 : span (Sd3_1_Z 6) 4 104 = true := by decide +kernel
theorem Sd3_1_z6_27 : span (Sd3_1_Z 6) 3 108 = true := by decide +kernel
theorem Sd3_1_z6 : ∀ i, 0 ≤ i → i < 111 → Sd3_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd3_1_z6_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd3_1_z6_1 i (by omega) (by omega) else span_ok Sd3_1_z6_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok Sd3_1_z6_3 i (by omega) (by omega) else span_ok Sd3_1_z6_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok Sd3_1_z6_5 i (by omega) (by omega) else span_ok Sd3_1_z6_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok Sd3_1_z6_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd3_1_z6_8 i (by omega) (by omega) else span_ok Sd3_1_z6_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok Sd3_1_z6_10 i (by omega) (by omega) else span_ok Sd3_1_z6_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok Sd3_1_z6_12 i (by omega) (by omega) else span_ok Sd3_1_z6_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok Sd3_1_z6_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd3_1_z6_15 i (by omega) (by omega) else span_ok Sd3_1_z6_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok Sd3_1_z6_17 i (by omega) (by omega) else span_ok Sd3_1_z6_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok Sd3_1_z6_19 i (by omega) (by omega) else span_ok Sd3_1_z6_20 i (by omega) (by omega)))) else (if h2 : i < 96 then (if h3 : i < 88 then span_ok Sd3_1_z6_21 i (by omega) (by omega) else (if h4 : i < 92 then span_ok Sd3_1_z6_22 i (by omega) (by omega) else span_ok Sd3_1_z6_23 i (by omega) (by omega))) else (if h3 : i < 104 then (if h4 : i < 100 then span_ok Sd3_1_z6_24 i (by omega) (by omega) else span_ok Sd3_1_z6_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok Sd3_1_z6_26 i (by omega) (by omega) else span_ok Sd3_1_z6_27 i (by omega) (by omega))))))
theorem Sd3_1_z7_0 : span (Sd3_1_Z 7) 4 0 = true := by decide +kernel
theorem Sd3_1_z7_1 : span (Sd3_1_Z 7) 4 4 = true := by decide +kernel
theorem Sd3_1_z7_2 : span (Sd3_1_Z 7) 4 8 = true := by decide +kernel
theorem Sd3_1_z7_3 : span (Sd3_1_Z 7) 4 12 = true := by decide +kernel
theorem Sd3_1_z7_4 : span (Sd3_1_Z 7) 4 16 = true := by decide +kernel
theorem Sd3_1_z7 : ∀ i, 0 ≤ i → i < 20 → Sd3_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd3_1_z7_0 i (by omega) (by omega) else span_ok Sd3_1_z7_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd3_1_z7_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd3_1_z7_3 i (by omega) (by omega) else span_ok Sd3_1_z7_4 i (by omega) (by omega))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_z8 : ∀ i, 0 ≤ i → i < 1 → Sd3_1_Z 8 i = true :=
  span_ok (by decide +kernel : span (Sd3_1_Z 8) 1 0 = true)
theorem Sd3_1_checked (s : Nat) (hs : s ≤ 8) : ∀ i < Sd3_1_NN s, Sd3_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd3_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd3_1_z8 i (Nat.zero_le i) hi
def Sd3_1_RootG (s : Nat) : Bool :=
  scr dom_d3_1 Sd3_1_goalM s Sd3_1_pool6G Sd3_1_xsM || Sd3_1_cutHit s (Sd3_1_ori Sd3_1_xsM) || found Sd3_1_SS Sd3_1_NN Sd3_1_idx s (Sd3_1_ori Sd3_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd3_1_rootChecked : span Sd3_1_RootG 5 4 = true := by decide +kernel
theorem Sd3_1_proper_failG : ∀ zs ∈ Sd3_1_xsM.sublists, zs ≠ Sd3_1_xsM → unorientedCov Sd3_1_pairsG zs = false := by decide +kernel
theorem Sd3_1_noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_d3_1 Sd3_1_goalM s Sd3_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd3_1_rootChecked s hmin (by omega)
  unfold Sd3_1_RootG at hr
  rw [scr_no Sd3_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd3_1_cutHit_sound hcut (Sd3_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd3_1_SD_eq (by decide +kernel) Sd3_1_ori_ok Sd3_1_cutHitH_sound Sd3_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd3_1_ori_ok h))
theorem Sd3_1_noCircuit : Lower dom_d3_1 roots_d3_1 goalT 9 :=
  noCircuit_gen (cap := 8) (pairs := Sd3_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd3_1_proper_failG Sd3_1_noRunFull
theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 9 := Sd3_1_noCircuit

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 10 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 9838263505978427528), 25, 27)] (by decide +kernel) (by decide +kernel) low_d3_1

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 72, 73)] (by decide +kernel) (by decide +kernel) low_d1_1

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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 fn t → 11 ≤ t :=
  lower_to_circuitN fn goalT 11 hTN (by unfold IsConst; decide +kernel) low_127

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 13]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_105615__k11_aux

theorem PEqualNP.Outside.V_meta_105615__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920610839567191381362176163840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920610839567191381362176163840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_105615__k11_aux.upper, PEqualNP.Outside.V_meta_105615__k11_aux.lower⟩
