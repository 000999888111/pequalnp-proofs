import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103228__k11_aux

def tabT : ℕ := 0xfffffffffff80000 * 2 ^ 64 + 0xffc0000000000000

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

def dom_d25_17 : Nat := (47850746051952640 * 18446744073709551616 + 47850746051952640)
set_option maxRecDepth 100000 in
def roots_d25_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd25_17_pairsG : List (Nat × Nat) := [(19, 83), (21, 85), (23, 55), (23, 87), (49, 113), (51, 55), (51, 115), (53, 55), (53, 117), (81, 83), (81, 85), (81, 113)]
set_option maxRecDepth 100000 in
def Sd25_17_r1sG : List Nat := [19, 21, 23, 23, 49, 51, 51, 53, 53, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd25_17_r2sG : List Nat := [83, 85, 55, 87, 113, 55, 115, 55, 117, 83, 85, 113]
def Sd25_17_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd25_17_pool6G : List Nat := []
def Sd25_17_xsM : List Nat := roots_d25_17.map (· &&& dom_d25_17)
def Sd25_17_goalM : Nat := goalT &&& dom_d25_17
def Sd25_17_NN : Nat → Nat
  | 3 => 5
  | 4 => 9
  | 5 => 1
  | _ => 0
def Sd25_17_dictT : Nat → List Nat
  | 0 => [(38280596841562112 * 18446744073709551616 + 38280596841562112), (45035996284190720 * 18446744073709551616 + 45035996284190720), (47850746040811520 * 18446744073709551616 + 47850746040811520), (47850746051952640 * 18446744073709551616 + 0), (45035996273704960 * 18446744073709551616 + 45035996273704960), (47850746051297280 * 18446744073709551616 + 47850746051297280), (47850746040811520 * 18446744073709551616 + 0), (47850746051952640 * 18446744073709551616 + 47850746040811520), (47850746040811520 * 18446744073709551616 + 45035996273704960), (47850746049724416 * 18446744073709551616 + 47850746040811520), 47850746051952640, (47850746051952640 * 18446744073709551616 + 38280596841562112), (11141120 * 18446744073709551616 + 11141120)]
  | _ => []
def Sd25_17_wireAt (i : Nat) : Nat := (Sd25_17_dictT (i / 64)).getD (i % 64) 0
def Sd25_17_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [0, 4, 5, 3], [0, 1, 6, 7], [0, 1, 8, 3], [0, 1, 9, 3]]
  | _ => []
def Sd25_17_stT_L4 : Nat → List (List Nat)
  | 0 => [[10, 0, 1, 2, 3], [0, 1, 6, 2, 3], [0, 1, 2, 5, 3], [0, 1, 2, 3, 11], [12, 0, 1, 3], [12, 0, 1, 2, 3], [0, 1, 2, 3], [0, 4, 1, 2, 3], [10, 0, 1, 2]]
  | _ => []
def Sd25_17_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd25_17_stT : Nat → Nat → List (List Nat)
  | 3 => Sd25_17_stT_L3
  | 4 => Sd25_17_stT_L4
  | 5 => Sd25_17_stT_L5
  | _ => fun _ => []
def Sd25_17_SS (s j : Nat) : List Nat := ((Sd25_17_stT s (j / 64)).getD (j % 64) []).map Sd25_17_wireAt
def Sd25_17_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd25_17_SS s j).map (fun w => (w, projBit Sd25_17_r1sG w, projBit Sd25_17_r2sG w))
theorem Sd25_17_SD_eq (s j : Nat) :
    Sd25_17_SD s j = (Sd25_17_SS s j).map (fun w => (w, projBit Sd25_17_r1sG w, projBit Sd25_17_r2sG w)) := rfl
def Sd25_17_htAt (s i : Nat) : Nat := hk 0 (Sd25_17_SS s i)
def Sd25_17_BM : Nat → Nat
  | 3 => 8
  | 4 => 14
  | 5 => 2
  | _ => 1
def Sd25_17_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 2, 4]
  | _ => []
def Sd25_17_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 4, 4, 4, 4, 6, 6, 8, 8, 9, 9]
  | _ => []
def Sd25_17_btT_L5 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd25_17_btT : Nat → Nat → List Nat
  | 3 => Sd25_17_btT_L3
  | 4 => Sd25_17_btT_L4
  | 5 => Sd25_17_btT_L5
  | _ => fun _ => []
def Sd25_17_btAt (s b : Nat) : Nat := (Sd25_17_btT s (b / 64)).getD (b % 64) 0
def Sd25_17_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd25_17_htAt s) (Sd25_17_NN s) h1 4 (Sd25_17_btAt s (h1 % Sd25_17_BM s))
def Sd25_17_idx (s : Nat) (zs : List Nat) : Nat := Sd25_17_idxH s (hk 0 zs)
def Sd25_17_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd25_17_CM : Nat → Nat
  | _ => 1
def Sd25_17_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd25_17_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd25_17_cbAt (s b : Nat) : Nat := (Sd25_17_cbT s (b / 64)).getD (b % 64) 0
def Sd25_17_cpAt (s i : Nat) : Nat := (Sd25_17_cpT s (i / 64)).getD (i % 64) 0
def Sd25_17_cvAt (k : Nat) : Nat :=
  let e := (Sd25_17_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd25_17_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd25_17_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd25_17_cpAt s) (fun k => Sd25_17_checkCutByIdx s ws (Sd25_17_cvAt k)) (h1 / Sd25_17_CM s) 12
    (Sd25_17_cbAt s (h1 % Sd25_17_CM s)) (Sd25_17_cbAt s (h1 % Sd25_17_CM s + 1))
def Sd25_17_cutHit (s : Nat) (ws : List Nat) : Bool := Sd25_17_cutHitH s (hk 0 ws) ws
theorem Sd25_17_cutHitH_sound {u ys} (h : Sd25_17_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d25_17 Sd25_17_goalM u ys := by
  unfold Sd25_17_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd25_17_checkCutByIdx u ys (Sd25_17_cvAt k) = true := hk1
  unfold Sd25_17_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd25_17_cutHit_sound {u ys} (h : Sd25_17_cutHit u ys = true) : ¬ RunD dom_d25_17 Sd25_17_goalM u ys := Sd25_17_cutHitH_sound h
def Sd25_17_symsG : List (List (Nat × Nat)) := []
theorem Sd25_17_symsG_ok : Sd25_17_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d25_17 == dom_d25_17) && (applyMoves ms Sd25_17_goalM == Sd25_17_goalM)) = true := by decide +kernel
def Sd25_17_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2), (1, 2, (4042322160 * 18446744073709551616 + 4042322160), 28), (0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd25_17_xsG : List Nat := [(38280596841562112 * 18446744073709551616 + 38280596841562112), (45035996284190720 * 18446744073709551616 + 45035996284190720), (47850746040811520 * 18446744073709551616 + 47850746040811520)]
def Sd25_17_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd25_17_symsG cz (hk 0 cz)
def Sd25_17_oriC (zs : List Nat) : List Nat := capply dom_d25_17 Sd25_17_goalM (csel (ckeys Sd25_17_xsG Sd25_17_goalM zs) Sd25_17_netG) zs
def Sd25_17_ori (zs : List Nat) : List Nat := Sd25_17_oriP (Sd25_17_oriC zs)
theorem Sd25_17_ori_ok {u ys} (h : RunD dom_d25_17 Sd25_17_goalM u ys) : RunD dom_d25_17 Sd25_17_goalM u (Sd25_17_ori ys) :=
  pickMin_runD 0 (Sd25_17_oriC ys) (capply_runD (csel (ckeys Sd25_17_xsG Sd25_17_goalM ys) Sd25_17_netG) ys h) Sd25_17_symsG (Sd25_17_oriC ys) (hk 0 (Sd25_17_oriC ys)) Sd25_17_symsG_ok (capply_runD (csel (ckeys Sd25_17_xsG Sd25_17_goalM ys) Sd25_17_netG) ys h)
def Sd25_17_Z (s : Nat) := bar dom_d25_17 Sd25_17_goalM Sd25_17_pairsG Sd25_17_r1sG Sd25_17_r2sG Sd25_17_mpG Sd25_17_SD Sd25_17_SS Sd25_17_NN Sd25_17_htAt Sd25_17_idxH Sd25_17_ori 0 Sd25_17_pool6G Sd25_17_cutHitH s
theorem Sd25_17_z0 : ∀ i, 0 ≤ i → i < 0 → Sd25_17_Z 0 i = true := by omega
theorem Sd25_17_z1 : ∀ i, 0 ≤ i → i < 0 → Sd25_17_Z 1 i = true := by omega
theorem Sd25_17_z2 : ∀ i, 0 ≤ i → i < 0 → Sd25_17_Z 2 i = true := by omega
theorem Sd25_17_z3_0 : span (Sd25_17_Z 3) 4 0 = true := by decide +kernel
theorem Sd25_17_z3_1 : span (Sd25_17_Z 3) 1 4 = true := by decide +kernel
theorem Sd25_17_z3 : ∀ i, 0 ≤ i → i < 5 → Sd25_17_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd25_17_z3_0 i (by omega) (by omega) else span_ok Sd25_17_z3_1 i (by omega) (by omega))
theorem Sd25_17_z4_0 : span (Sd25_17_Z 4) 4 0 = true := by decide +kernel
theorem Sd25_17_z4_1 : span (Sd25_17_Z 4) 4 4 = true := by decide +kernel
theorem Sd25_17_z4_2 : span (Sd25_17_Z 4) 1 8 = true := by decide +kernel
theorem Sd25_17_z4 : ∀ i, 0 ≤ i → i < 9 → Sd25_17_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd25_17_z4_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd25_17_z4_1 i (by omega) (by omega) else span_ok Sd25_17_z4_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_17_z5 : ∀ i, 0 ≤ i → i < 1 → Sd25_17_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd25_17_Z 5) 1 0 = true)
theorem Sd25_17_checked (s : Nat) (hs : s ≤ 5) : ∀ i < Sd25_17_NN s, Sd25_17_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd25_17_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_17_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_17_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_17_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_17_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd25_17_z5 i (Nat.zero_le i) hi
def Sd25_17_RootG (s : Nat) : Bool :=
  scr dom_d25_17 Sd25_17_goalM s Sd25_17_pool6G Sd25_17_xsM || Sd25_17_cutHit s (Sd25_17_ori Sd25_17_xsM) || found Sd25_17_SS Sd25_17_NN Sd25_17_idx s (Sd25_17_ori Sd25_17_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd25_17_rootChecked : span Sd25_17_RootG 3 3 = true := by decide +kernel
theorem Sd25_17_proper_failG : ∀ zs ∈ Sd25_17_xsM.sublists, zs ≠ Sd25_17_xsM → unorientedCov Sd25_17_pairsG zs = false := by decide +kernel
theorem Sd25_17_noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_d25_17 Sd25_17_goalM s Sd25_17_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd25_17_rootChecked s hmin (by omega)
  unfold Sd25_17_RootG at hr
  rw [scr_no Sd25_17_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd25_17_cutHit_sound hcut (Sd25_17_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd25_17_SD_eq (by decide +kernel) Sd25_17_ori_ok Sd25_17_cutHitH_sound Sd25_17_checked s hs _ hf.1 (Run.perm hf.2 (Sd25_17_ori_ok h))
theorem Sd25_17_noCircuit : Lower dom_d25_17 roots_d25_17 goalT 6 :=
  noCircuit_gen (cap := 5) (pairs := Sd25_17_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd25_17_proper_failG Sd25_17_noRunFull
theorem low_d25_17 : Lower dom_d25_17 roots_d25_17 goalT 6 := Sd25_17_noCircuit

def dom_d15_7 : Nat := (36029346783166592 * 18446744073709551616 + 36029346783166592)
set_option maxRecDepth 100000 in
def roots_d15_7 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_7_pairsG : List (Nat × Nat) := [(23, 55), (23, 87), (39, 55), (39, 103), (71, 87), (71, 103)]
set_option maxRecDepth 100000 in
def Sd15_7_r1sG : List Nat := [23, 23, 39, 39, 71, 71]
set_option maxRecDepth 100000 in
def Sd15_7_r2sG : List Nat := [55, 87, 55, 103, 87, 103]
def Sd15_7_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_7_pool6G : List Nat := []
def Sd15_7_xsM : List Nat := roots_d15_7.map (· &&& dom_d15_7)
def Sd15_7_goalM : Nat := goalT &&& dom_d15_7
def Sd15_7_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_7_dictT : Nat → List Nat
  | 0 => [(36028797027352576 * 18446744073709551616 + 36028797027352576), (36029346774777856 * 18446744073709551616 + 36029346774777856), (36029346783166592 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_7_wireAt (i : Nat) : Nat := (Sd15_7_dictT (i / 64)).getD (i % 64) 0
def Sd15_7_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_7_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_7_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_7_stT_L2
  | 3 => Sd15_7_stT_L3
  | _ => fun _ => []
def Sd15_7_SS (s j : Nat) : List Nat := ((Sd15_7_stT s (j / 64)).getD (j % 64) []).map Sd15_7_wireAt
def Sd15_7_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_7_SS s j).map (fun w => (w, projBit Sd15_7_r1sG w, projBit Sd15_7_r2sG w))
theorem Sd15_7_SD_eq (s j : Nat) :
    Sd15_7_SD s j = (Sd15_7_SS s j).map (fun w => (w, projBit Sd15_7_r1sG w, projBit Sd15_7_r2sG w)) := rfl
def Sd15_7_htAt (s i : Nat) : Nat := hk 0 (Sd15_7_SS s i)
def Sd15_7_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_7_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_7_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_7_btT : Nat → Nat → List Nat
  | 2 => Sd15_7_btT_L2
  | 3 => Sd15_7_btT_L3
  | _ => fun _ => []
def Sd15_7_btAt (s b : Nat) : Nat := (Sd15_7_btT s (b / 64)).getD (b % 64) 0
def Sd15_7_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_7_htAt s) (Sd15_7_NN s) h1 4 (Sd15_7_btAt s (h1 % Sd15_7_BM s))
def Sd15_7_idx (s : Nat) (zs : List Nat) : Nat := Sd15_7_idxH s (hk 0 zs)
def Sd15_7_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_7_CM : Nat → Nat
  | _ => 1
def Sd15_7_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_7_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_7_cbAt (s b : Nat) : Nat := (Sd15_7_cbT s (b / 64)).getD (b % 64) 0
def Sd15_7_cpAt (s i : Nat) : Nat := (Sd15_7_cpT s (i / 64)).getD (i % 64) 0
def Sd15_7_cvAt (k : Nat) : Nat :=
  let e := (Sd15_7_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_7_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_7_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_7_cpAt s) (fun k => Sd15_7_checkCutByIdx s ws (Sd15_7_cvAt k)) (h1 / Sd15_7_CM s) 12
    (Sd15_7_cbAt s (h1 % Sd15_7_CM s)) (Sd15_7_cbAt s (h1 % Sd15_7_CM s + 1))
def Sd15_7_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_7_cutHitH s (hk 0 ws) ws
theorem Sd15_7_cutHitH_sound {u ys} (h : Sd15_7_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_7 Sd15_7_goalM u ys := by
  unfold Sd15_7_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_7_checkCutByIdx u ys (Sd15_7_cvAt k) = true := hk1
  unfold Sd15_7_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_7_cutHit_sound {u ys} (h : Sd15_7_cutHit u ys = true) : ¬ RunD dom_d15_7 Sd15_7_goalM u ys := Sd15_7_cutHitH_sound h
def Sd15_7_symsG : List (List (Nat × Nat)) := []
theorem Sd15_7_symsG_ok : Sd15_7_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_7 == dom_d15_7) && (applyMoves ms Sd15_7_goalM == Sd15_7_goalM)) = true := by decide +kernel
def Sd15_7_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_7_xsG : List Nat := [(36028797027352576 * 18446744073709551616 + 36028797027352576), (36029346774777856 * 18446744073709551616 + 36029346774777856), (36029346783166592 * 18446744073709551616 + 0)]
def Sd15_7_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_7_symsG cz (hk 0 cz)
def Sd15_7_oriC (zs : List Nat) : List Nat := capply dom_d15_7 Sd15_7_goalM (csel (ckeys Sd15_7_xsG Sd15_7_goalM zs) Sd15_7_netG) zs
def Sd15_7_ori (zs : List Nat) : List Nat := Sd15_7_oriP (Sd15_7_oriC zs)
theorem Sd15_7_ori_ok {u ys} (h : RunD dom_d15_7 Sd15_7_goalM u ys) : RunD dom_d15_7 Sd15_7_goalM u (Sd15_7_ori ys) :=
  pickMin_runD 0 (Sd15_7_oriC ys) (capply_runD (csel (ckeys Sd15_7_xsG Sd15_7_goalM ys) Sd15_7_netG) ys h) Sd15_7_symsG (Sd15_7_oriC ys) (hk 0 (Sd15_7_oriC ys)) Sd15_7_symsG_ok (capply_runD (csel (ckeys Sd15_7_xsG Sd15_7_goalM ys) Sd15_7_netG) ys h)
def Sd15_7_Z (s : Nat) := bar dom_d15_7 Sd15_7_goalM Sd15_7_pairsG Sd15_7_r1sG Sd15_7_r2sG Sd15_7_mpG Sd15_7_SD Sd15_7_SS Sd15_7_NN Sd15_7_htAt Sd15_7_idxH Sd15_7_ori 0 Sd15_7_pool6G Sd15_7_cutHitH s
theorem Sd15_7_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_7_Z 0 i = true := by omega
theorem Sd15_7_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_7_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_7_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_7_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_7_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_7_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_7_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_7_Z 3) 1 0 = true)
theorem Sd15_7_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_7_NN s, Sd15_7_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_7_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_7_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_7_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_7_z3 i (Nat.zero_le i) hi
def Sd15_7_RootG (s : Nat) : Bool :=
  scr dom_d15_7 Sd15_7_goalM s Sd15_7_pool6G Sd15_7_xsM || Sd15_7_cutHit s (Sd15_7_ori Sd15_7_xsM) || found Sd15_7_SS Sd15_7_NN Sd15_7_idx s (Sd15_7_ori Sd15_7_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_7_rootChecked : span Sd15_7_RootG 2 2 = true := by decide +kernel
theorem Sd15_7_proper_failG : ∀ zs ∈ Sd15_7_xsM.sublists, zs ≠ Sd15_7_xsM → unorientedCov Sd15_7_pairsG zs = false := by decide +kernel
theorem Sd15_7_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_7 Sd15_7_goalM s Sd15_7_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_7_rootChecked s hmin (by omega)
  unfold Sd15_7_RootG at hr
  rw [scr_no Sd15_7_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_7_cutHit_sound hcut (Sd15_7_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_7_SD_eq (by decide +kernel) Sd15_7_ori_ok Sd15_7_cutHitH_sound Sd15_7_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_7_ori_ok h))
theorem Sd15_7_noCircuit : Lower dom_d15_7 roots_d15_7 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_7_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_7_proper_failG Sd15_7_noRunFull
theorem low_d15_7 : Lower dom_d15_7 roots_d15_7 goalT 4 := Sd15_7_noCircuit

def dom_d13_5 : Nat := (45036683478958240 * 18446744073709551616 + 45036683478958240)
set_option maxRecDepth 100000 in
def roots_d13_5 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_5 : Lower dom_d13_5 roots_d13_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((36029346783166592 * 18446744073709551616 + 36029346783166592), 53, 55)] (by decide +kernel) (by decide +kernel) low_d15_7

def dom_d9_1 : Nat := (47851476196393130 * 18446744073709551616 + 47851476196393130)
set_option maxRecDepth 100000 in
def roots_d9_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd9_1_pairsG : List (Nat × Nat) := [(19, 83), (21, 85), (23, 55), (23, 87), (33, 97), (35, 99), (37, 101), (39, 55), (39, 103), (49, 113), (51, 55), (51, 115), (53, 55), (53, 117), (65, 97), (67, 83), (67, 99), (69, 85), (69, 101), (71, 87), (71, 103), (81, 83), (81, 85), (81, 113)]
set_option maxRecDepth 100000 in
def Sd9_1_r1sG : List Nat := [19, 21, 23, 23, 33, 35, 37, 39, 39, 49, 51, 51, 53, 53, 65, 67, 67, 69, 69, 71, 71, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd9_1_r2sG : List Nat := [83, 85, 55, 87, 97, 99, 101, 55, 103, 113, 55, 115, 55, 117, 97, 83, 99, 85, 101, 87, 103, 83, 85, 113]
def Sd9_1_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd9_1_pool6G : List Nat := []
def Sd9_1_xsM : List Nat := roots_d9_1.map (· &&& dom_d9_1)
def Sd9_1_goalM : Nat := goalT &&& dom_d9_1
def Sd9_1_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd9_1_dictT : Nat → List Nat
  | 0 => [(38280596841562112 * 18446744073709551616 + 38280596832649216), (45035996284190720 * 18446744073709551616 + 45035996273704960), (47851476185251840 * 18446744073709551616 + 0), (38281180957114504 * 18446744073709551616 + 38281180957114504), (45036683478958240 * 18446744073709551616 + 45036683468472320), (47850746051952640 * 18446744073709551616 + 47850746040811520), (45036683478958240 * 18446744073709551616 + 45036683478958240), (47851476194164872 * 18446744073709551616 + 38281180957114504), (47850746051952640 * 18446744073709551616 + 38280596832649216), (38281180957114504 * 18446744073709551616 + 38281180948201472), (47850746051952640 * 18446744073709551616 + 47850746051952640), (47851476185251840 * 18446744073709551616 + 47851476185251840), (47851476196393130 * 18446744073709551616 + 0), (38281180957114504 * 18446744073709551616 + 36029346774777856), (2251834173947912 * 18446744073709551616 + 38281180957114504), (8913032 * 18446744073709551616 + 38281180957114504), (47851476196393130 * 18446744073709551616 + 47851476185251840), (38281180948201472 * 18446744073709551616 + 38281180948201472), (47851476194164872 * 18446744073709551616 + 47851476185251840), (38281180957114504 * 18446744073709551616 + 0), (47851476196393130 * 18446744073709551616 + 38281180948201472), (47851476196393130 * 18446744073709551616 + 45036683468472320), (11141120 * 18446744073709551616 + 47850746051952640), (11141290 * 18446744073709551616 + 0), (11141290 * 18446744073709551616 + 47851476196393130), (9570295248191658 * 18446744073709551616 + 9570295248191658), (8913032 * 18446744073709551616 + 8913032), 11141290, (47851476195737760 * 18446744073709551616 + 47851476185251840), 47851476196393130, (2814792717434890 * 18446744073709551616 + 2814792717434890), 47851476185251840, (47851476185251840 * 18446744073709551616 + 47851476196393130), (11141290 * 18446744073709551616 + 11141290), (2814792717434890 * 18446744073709551616 + 47851476196393130), 38281180957114504, (47851476196393130 * 18446744073709551616 + 11141290), (45036683468472320 * 18446744073709551616 + 0)]
  | _ => []
def Sd9_1_wireAt (i : Nat) : Nat := (Sd9_1_dictT (i / 64)).getD (i % 64) 0
def Sd9_1_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd9_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 5, 2], [3, 1, 5, 2], [6, 5, 2, 7], [3, 6, 8, 2], [9, 4, 10, 2], [0, 1, 11, 12]]
  | _ => []
def Sd9_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[13, 6, 10, 11, 12], [3, 6, 5, 2], [3, 6, 8, 11, 12], [3, 4, 10, 11, 12], [3, 1, 5, 11, 12], [14, 6, 10, 11, 12], [15, 6, 10, 11, 12], [3, 4, 10, 2, 16], [9, 4, 10, 11, 12], [3, 4, 10, 2, 12], [17, 6, 10, 18, 12], [3, 6, 5, 2, 12], [6, 10, 2, 7, 16], [19, 6, 10, 11, 20], [3, 6, 10, 2, 21], [22, 3, 6, 11, 12], [3, 4, 5, 11, 12], [3, 6, 5, 2, 16], [3, 6, 5, 2, 11]]
  | _ => []
def Sd9_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[3, 4, 10, 11, 12], [23, 3, 6, 10, 11, 12], [3, 6, 10, 11, 12, 21], [17, 19, 6, 10, 11, 12], [24, 3, 6, 10, 11, 12], [3, 6, 10, 2, 16], [6, 10, 2, 11, 7, 12], [3, 6, 10, 2, 11, 16], [3, 6, 5, 11, 12, 16], [25, 3, 6, 10, 11, 12], [26, 3, 6, 10, 11, 12], [27, 3, 6, 10, 11, 12], [3, 6, 10, 11, 28, 12], [29, 30, 3, 10, 11], [31, 3, 6, 10, 11, 12], [3, 4, 10, 11, 12, 16], [3, 6, 10, 11, 32, 12], [33, 30, 3, 10, 12], [34, 3, 6, 10, 11, 12], [35, 3, 6, 10, 11, 12], [17, 3, 6, 10, 2, 12], [3, 6, 10, 11, 12, 36], [3, 6, 10, 2, 12, 16], [29, 33, 3, 6, 10], [3, 6, 5, 11, 12], [3, 37, 6, 10, 11, 12], [3, 4, 6, 10, 11, 12]]
  | _ => []
def Sd9_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[29, 3, 6, 10, 11], [30, 3, 10, 11, 12], [33, 3, 6, 10, 12], [29, 3, 6, 10, 11, 12], [33, 3, 6, 10, 11, 12], [17, 3, 6, 10, 11, 12], [3, 6, 10, 2, 11, 12], [19, 3, 6, 10, 11, 12], [3, 6, 10, 11, 12, 16]]
  | _ => []
def Sd9_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[3, 6, 10, 11, 12]]
  | _ => []
def Sd9_1_stT : Nat → Nat → List (List Nat)
  | 2 => Sd9_1_stT_L2
  | 3 => Sd9_1_stT_L3
  | 4 => Sd9_1_stT_L4
  | 5 => Sd9_1_stT_L5
  | 6 => Sd9_1_stT_L6
  | 7 => Sd9_1_stT_L7
  | _ => fun _ => []
def Sd9_1_SS (s j : Nat) : List Nat := ((Sd9_1_stT s (j / 64)).getD (j % 64) []).map Sd9_1_wireAt
def Sd9_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd9_1_SS s j).map (fun w => (w, projBit Sd9_1_r1sG w, projBit Sd9_1_r2sG w))
theorem Sd9_1_SD_eq (s j : Nat) :
    Sd9_1_SD s j = (Sd9_1_SS s j).map (fun w => (w, projBit Sd9_1_r1sG w, projBit Sd9_1_r2sG w)) := rfl
def Sd9_1_htAt (s i : Nat) : Nat := hk 0 (Sd9_1_SS s i)
def Sd9_1_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd9_1_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd9_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 2, 3, 5, 5]
  | _ => []
def Sd9_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 3, 3, 4, 4, 5, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 10, 12, 13, 15, 15, 17, 17, 17, 18]
  | _ => []
def Sd9_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 3, 5, 6, 7, 7, 8, 9, 11, 11, 11, 12, 12, 13, 14, 14, 15, 16, 16, 17, 17, 17, 18, 18, 19, 19, 20, 20, 21, 23, 23, 23, 23, 24, 24, 25, 26, 26, 27]
  | _ => []
def Sd9_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 2, 2, 3, 3, 3, 3, 4, 7, 9, 9]
  | _ => []
def Sd9_1_btT_L7 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_1_btT : Nat → Nat → List Nat
  | 2 => Sd9_1_btT_L2
  | 3 => Sd9_1_btT_L3
  | 4 => Sd9_1_btT_L4
  | 5 => Sd9_1_btT_L5
  | 6 => Sd9_1_btT_L6
  | 7 => Sd9_1_btT_L7
  | _ => fun _ => []
def Sd9_1_btAt (s b : Nat) : Nat := (Sd9_1_btT s (b / 64)).getD (b % 64) 0
def Sd9_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd9_1_htAt s) (Sd9_1_NN s) h1 4 (Sd9_1_btAt s (h1 % Sd9_1_BM s))
def Sd9_1_idx (s : Nat) (zs : List Nat) : Nat := Sd9_1_idxH s (hk 0 zs)
def Sd9_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(843874816, 0), (0, 0), (2, 0), (1091342848, 0), (1, 0), (1078755840, 0), (839684608, 0), (524545, 0), (57600, 0), (524544, 0), (819456, 0), (823552, 0), (786688, 0), (41216, 0), (24832, 0), (540928, 0), (803072, 0)]
  | _ => []
def Sd9_1_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd9_1_cpT_L3 : Nat → List Nat
  | 0 => [212837742215168]
  | _ => []
def Sd9_1_cpT_L4 : Nat → List Nat
  | 0 => [895601541121, 10166868770820, 21001001041921, 31020699353091, 6981443387395, 23397176115206, 7686539640832, 338171789313, 15250793103364, 31016717385735, 25601402011652, 11105321353221, 27544104861698, 1971152814082, 10409809281026, 23364732977152]
  | _ => []
def Sd9_1_cpT_L5 : Nat → List Nat
  | 0 => [411068661770, 4555661115394, 4916165672962, 5789512957966, 8854852468738, 9870987165698, 9871275261954, 1051860926475, 2247229767682, 2609931485197, 4358278610953, 5450487955466, 6761533669378, 108698075137, 5876836204559, 6259009323010, 6393001345037, 7367423098890, 7887540060172, 351902957570, 2493287694349, 9025335394306, 42912186376, 3412832223234, 9083665842190, 6867981041671, 9330951323656, 2002187452426, 6674804506638, 55046242305, 3521886683137, 4652889604098, 2749710794754, 8178259722242, 331054055433, 3090702991362, 7636721270785, 1862086819852, 2531516088328, 3225610354689, 6264037965834, 551927349249, 3288102731777, 6094222065666, 8625627004936, 5969480187918, 1721776275458, 3904397377549, 4229719457800, 6101708308491, 8578802778113, 159589662722, 1219629285378, 7297326317584, 3198611947533]
  | _ => []
def Sd9_1_cpT_L6 : Nat → List Nat
  | 0 => [380443295745, 5777926455297, 9090557018113, 7044325900292, 9433788186625, 11071850938369, 31196138110978, 212972011522, 5127595687937, 3687976140802, 6621921935361, 10952524300289, 19349453537281, 31792830480388, 27404372934657]
  | _ => []
def Sd9_1_cpT : Nat → Nat → List Nat
  | 3 => Sd9_1_cpT_L3
  | 4 => Sd9_1_cpT_L4
  | 5 => Sd9_1_cpT_L5
  | 6 => Sd9_1_cpT_L6
  | _ => fun _ => []
def Sd9_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd9_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 4, 6, 7, 7, 10, 11, 13, 14, 16]
  | _ => []
def Sd9_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 7, 9, 11, 13, 17, 19, 19, 19, 22, 25, 27, 29, 32, 34, 35, 37, 37, 41, 41, 45, 46, 46, 46, 47, 50, 51, 54, 55]
  | _ => []
def Sd9_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 4, 7, 9, 9, 14, 15, 15]
  | _ => []
def Sd9_1_cbT : Nat → Nat → List Nat
  | 3 => Sd9_1_cbT_L3
  | 4 => Sd9_1_cbT_L4
  | 5 => Sd9_1_cbT_L5
  | 6 => Sd9_1_cbT_L6
  | _ => fun _ => []
def Sd9_1_cbAt (s b : Nat) : Nat := (Sd9_1_cbT s (b / 64)).getD (b % 64) 0
def Sd9_1_cpAt (s i : Nat) : Nat := (Sd9_1_cpT s (i / 64)).getD (i % 64) 0
def Sd9_1_cvAt (k : Nat) : Nat :=
  let e := (Sd9_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd9_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d25_17 roots_d25_17 6 s ws hint
  | 1 => checkCutEntry dom_d13_5 roots_d13_5 5 s ws hint
  | 2 => checkCutEntry dom_d15_7 roots_d15_7 4 s ws hint
  | _ => false
def Sd9_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd9_1_cpAt s) (fun k => Sd9_1_checkCutByIdx s ws (Sd9_1_cvAt k)) (h1 / Sd9_1_CM s) 12
    (Sd9_1_cbAt s (h1 % Sd9_1_CM s)) (Sd9_1_cbAt s (h1 % Sd9_1_CM s + 1))
def Sd9_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd9_1_cutHitH s (hk 0 ws) ws
theorem Sd9_1_cutHitH_sound {u ys} (h : Sd9_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d9_1 Sd9_1_goalM u ys := by
  unfold Sd9_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd9_1_checkCutByIdx u ys (Sd9_1_cvAt k) = true := hk1
  unfold Sd9_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_7 _ hc
  · contradiction
theorem Sd9_1_cutHit_sound {u ys} (h : Sd9_1_cutHit u ys = true) : ¬ RunD dom_d9_1 Sd9_1_goalM u ys := Sd9_1_cutHitH_sound h
def Sd9_1_symsG : List (List (Nat × Nat)) := []
theorem Sd9_1_symsG_ok : Sd9_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d9_1 == dom_d9_1) && (applyMoves ms Sd9_1_goalM == Sd9_1_goalM)) = true := by decide +kernel
def Sd9_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd9_1_xsG : List Nat := [(38281180957114504 * 18446744073709551616 + 38281180957114504), (45036683478958240 * 18446744073709551616 + 45036683478958240)]
def Sd9_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd9_1_symsG cz (hk 0 cz)
def Sd9_1_oriC (zs : List Nat) : List Nat := capply dom_d9_1 Sd9_1_goalM (csel (ckeys Sd9_1_xsG Sd9_1_goalM zs) Sd9_1_netG) zs
def Sd9_1_ori (zs : List Nat) : List Nat := Sd9_1_oriP (Sd9_1_oriC zs)
theorem Sd9_1_ori_ok {u ys} (h : RunD dom_d9_1 Sd9_1_goalM u ys) : RunD dom_d9_1 Sd9_1_goalM u (Sd9_1_ori ys) :=
  pickMin_runD 0 (Sd9_1_oriC ys) (capply_runD (csel (ckeys Sd9_1_xsG Sd9_1_goalM ys) Sd9_1_netG) ys h) Sd9_1_symsG (Sd9_1_oriC ys) (hk 0 (Sd9_1_oriC ys)) Sd9_1_symsG_ok (capply_runD (csel (ckeys Sd9_1_xsG Sd9_1_goalM ys) Sd9_1_netG) ys h)
def Sd9_1_Z (s : Nat) := bar dom_d9_1 Sd9_1_goalM Sd9_1_pairsG Sd9_1_r1sG Sd9_1_r2sG Sd9_1_mpG Sd9_1_SD Sd9_1_SS Sd9_1_NN Sd9_1_htAt Sd9_1_idxH Sd9_1_ori 0 Sd9_1_pool6G Sd9_1_cutHitH s
theorem Sd9_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd9_1_Z 0 i = true := by omega
theorem Sd9_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd9_1_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z2 : ∀ i, 0 ≤ i → i < 1 → Sd9_1_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 2) 1 0 = true)
theorem Sd9_1_z3_0 : span (Sd9_1_Z 3) 4 0 = true := by decide +kernel
theorem Sd9_1_z3_1 : span (Sd9_1_Z 3) 2 4 = true := by decide +kernel
theorem Sd9_1_z3 : ∀ i, 0 ≤ i → i < 6 → Sd9_1_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd9_1_z3_0 i (by omega) (by omega) else span_ok Sd9_1_z3_1 i (by omega) (by omega))
theorem Sd9_1_z4_0 : span (Sd9_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd9_1_z4_1 : span (Sd9_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd9_1_z4_2 : span (Sd9_1_Z 4) 4 8 = true := by decide +kernel
theorem Sd9_1_z4_3 : span (Sd9_1_Z 4) 4 12 = true := by decide +kernel
theorem Sd9_1_z4_4 : span (Sd9_1_Z 4) 3 16 = true := by decide +kernel
theorem Sd9_1_z4 : ∀ i, 0 ≤ i → i < 19 → Sd9_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd9_1_z4_0 i (by omega) (by omega) else span_ok Sd9_1_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd9_1_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd9_1_z4_3 i (by omega) (by omega) else span_ok Sd9_1_z4_4 i (by omega) (by omega))))
theorem Sd9_1_z5_0 : span (Sd9_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd9_1_z5_1 : span (Sd9_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd9_1_z5_2 : span (Sd9_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd9_1_z5_3 : span (Sd9_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd9_1_z5_4 : span (Sd9_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd9_1_z5_5 : span (Sd9_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd9_1_z5_6 : span (Sd9_1_Z 5) 3 24 = true := by decide +kernel
theorem Sd9_1_z5 : ∀ i, 0 ≤ i → i < 27 → Sd9_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd9_1_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd9_1_z5_1 i (by omega) (by omega) else span_ok Sd9_1_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd9_1_z5_3 i (by omega) (by omega) else span_ok Sd9_1_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd9_1_z5_5 i (by omega) (by omega) else span_ok Sd9_1_z5_6 i (by omega) (by omega))))
theorem Sd9_1_z6_0 : span (Sd9_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd9_1_z6_1 : span (Sd9_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd9_1_z6_2 : span (Sd9_1_Z 6) 1 8 = true := by decide +kernel
theorem Sd9_1_z6 : ∀ i, 0 ≤ i → i < 9 → Sd9_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd9_1_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd9_1_z6_1 i (by omega) (by omega) else span_ok Sd9_1_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_z7 : ∀ i, 0 ≤ i → i < 1 → Sd9_1_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd9_1_Z 7) 1 0 = true)
theorem Sd9_1_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd9_1_NN s, Sd9_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd9_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd9_1_z7 i (Nat.zero_le i) hi
def Sd9_1_RootG (s : Nat) : Bool :=
  scr dom_d9_1 Sd9_1_goalM s Sd9_1_pool6G Sd9_1_xsM || Sd9_1_cutHit s (Sd9_1_ori Sd9_1_xsM) || found Sd9_1_SS Sd9_1_NN Sd9_1_idx s (Sd9_1_ori Sd9_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd9_1_rootChecked : span Sd9_1_RootG 4 4 = true := by decide +kernel
theorem Sd9_1_proper_failG : ∀ zs ∈ Sd9_1_xsM.sublists, zs ≠ Sd9_1_xsM → unorientedCov Sd9_1_pairsG zs = false := by decide +kernel
theorem Sd9_1_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d9_1 Sd9_1_goalM s Sd9_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd9_1_rootChecked s hmin (by omega)
  unfold Sd9_1_RootG at hr
  rw [scr_no Sd9_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd9_1_cutHit_sound hcut (Sd9_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd9_1_SD_eq (by decide +kernel) Sd9_1_ori_ok Sd9_1_cutHitH_sound Sd9_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd9_1_ori_ok h))
theorem Sd9_1_noCircuit : Lower dom_d9_1 roots_d9_1 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd9_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd9_1_proper_failG Sd9_1_noRunFull
theorem low_d9_1 : Lower dom_d9_1 roots_d9_1 goalT 8 := Sd9_1_noCircuit

def dom_d15_9 : Nat := (144117387132666368 * 18446744073709551616 + 144117387132666368)
set_option maxRecDepth 100000 in
def roots_d15_9 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd15_9_pairsG : List (Nat × Nat) := [(25, 57), (25, 89), (41, 57), (41, 105), (73, 89), (73, 105)]
set_option maxRecDepth 100000 in
def Sd15_9_r1sG : List Nat := [25, 25, 41, 41, 73, 73]
set_option maxRecDepth 100000 in
def Sd15_9_r2sG : List Nat := [57, 89, 57, 105, 89, 105]
def Sd15_9_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd15_9_pool6G : List Nat := []
def Sd15_9_xsM : List Nat := roots_d15_9.map (· &&& dom_d15_9)
def Sd15_9_goalM : Nat := goalT &&& dom_d15_9
def Sd15_9_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd15_9_dictT : Nat → List Nat
  | 0 => [(144115188109410304 * 18446744073709551616 + 144115188109410304), (144117387099111424 * 18446744073709551616 + 144117387099111424), (144117387132666368 * 18446744073709551616 + 0)]
  | _ => []
def Sd15_9_wireAt (i : Nat) : Nat := (Sd15_9_dictT (i / 64)).getD (i % 64) 0
def Sd15_9_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_9_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd15_9_stT : Nat → Nat → List (List Nat)
  | 2 => Sd15_9_stT_L2
  | 3 => Sd15_9_stT_L3
  | _ => fun _ => []
def Sd15_9_SS (s j : Nat) : List Nat := ((Sd15_9_stT s (j / 64)).getD (j % 64) []).map Sd15_9_wireAt
def Sd15_9_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd15_9_SS s j).map (fun w => (w, projBit Sd15_9_r1sG w, projBit Sd15_9_r2sG w))
theorem Sd15_9_SD_eq (s j : Nat) :
    Sd15_9_SD s j = (Sd15_9_SS s j).map (fun w => (w, projBit Sd15_9_r1sG w, projBit Sd15_9_r2sG w)) := rfl
def Sd15_9_htAt (s i : Nat) : Nat := hk 0 (Sd15_9_SS s i)
def Sd15_9_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd15_9_btT_L2 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_9_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd15_9_btT : Nat → Nat → List Nat
  | 2 => Sd15_9_btT_L2
  | 3 => Sd15_9_btT_L3
  | _ => fun _ => []
def Sd15_9_btAt (s b : Nat) : Nat := (Sd15_9_btT s (b / 64)).getD (b % 64) 0
def Sd15_9_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd15_9_htAt s) (Sd15_9_NN s) h1 4 (Sd15_9_btAt s (h1 % Sd15_9_BM s))
def Sd15_9_idx (s : Nat) (zs : List Nat) : Nat := Sd15_9_idxH s (hk 0 zs)
def Sd15_9_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd15_9_CM : Nat → Nat
  | _ => 1
def Sd15_9_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_9_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd15_9_cbAt (s b : Nat) : Nat := (Sd15_9_cbT s (b / 64)).getD (b % 64) 0
def Sd15_9_cpAt (s i : Nat) : Nat := (Sd15_9_cpT s (i / 64)).getD (i % 64) 0
def Sd15_9_cvAt (k : Nat) : Nat :=
  let e := (Sd15_9_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd15_9_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd15_9_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd15_9_cpAt s) (fun k => Sd15_9_checkCutByIdx s ws (Sd15_9_cvAt k)) (h1 / Sd15_9_CM s) 12
    (Sd15_9_cbAt s (h1 % Sd15_9_CM s)) (Sd15_9_cbAt s (h1 % Sd15_9_CM s + 1))
def Sd15_9_cutHit (s : Nat) (ws : List Nat) : Bool := Sd15_9_cutHitH s (hk 0 ws) ws
theorem Sd15_9_cutHitH_sound {u ys} (h : Sd15_9_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d15_9 Sd15_9_goalM u ys := by
  unfold Sd15_9_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd15_9_checkCutByIdx u ys (Sd15_9_cvAt k) = true := hk1
  unfold Sd15_9_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd15_9_cutHit_sound {u ys} (h : Sd15_9_cutHit u ys = true) : ¬ RunD dom_d15_9 Sd15_9_goalM u ys := Sd15_9_cutHitH_sound h
def Sd15_9_symsG : List (List (Nat × Nat)) := []
theorem Sd15_9_symsG_ok : Sd15_9_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d15_9 == dom_d15_9) && (applyMoves ms Sd15_9_goalM == Sd15_9_goalM)) = true := by decide +kernel
def Sd15_9_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16), (1, 2, 18446744069414584320, 32), (0, 1, (4294901760 * 18446744073709551616 + 4294901760), 16)]
set_option maxRecDepth 100000 in
def Sd15_9_xsG : List Nat := [(144115188109410304 * 18446744073709551616 + 144115188109410304), (144117387099111424 * 18446744073709551616 + 144117387099111424), (144117387132666368 * 18446744073709551616 + 0)]
def Sd15_9_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd15_9_symsG cz (hk 0 cz)
def Sd15_9_oriC (zs : List Nat) : List Nat := capply dom_d15_9 Sd15_9_goalM (csel (ckeys Sd15_9_xsG Sd15_9_goalM zs) Sd15_9_netG) zs
def Sd15_9_ori (zs : List Nat) : List Nat := Sd15_9_oriP (Sd15_9_oriC zs)
theorem Sd15_9_ori_ok {u ys} (h : RunD dom_d15_9 Sd15_9_goalM u ys) : RunD dom_d15_9 Sd15_9_goalM u (Sd15_9_ori ys) :=
  pickMin_runD 0 (Sd15_9_oriC ys) (capply_runD (csel (ckeys Sd15_9_xsG Sd15_9_goalM ys) Sd15_9_netG) ys h) Sd15_9_symsG (Sd15_9_oriC ys) (hk 0 (Sd15_9_oriC ys)) Sd15_9_symsG_ok (capply_runD (csel (ckeys Sd15_9_xsG Sd15_9_goalM ys) Sd15_9_netG) ys h)
def Sd15_9_Z (s : Nat) := bar dom_d15_9 Sd15_9_goalM Sd15_9_pairsG Sd15_9_r1sG Sd15_9_r2sG Sd15_9_mpG Sd15_9_SD Sd15_9_SS Sd15_9_NN Sd15_9_htAt Sd15_9_idxH Sd15_9_ori 0 Sd15_9_pool6G Sd15_9_cutHitH s
theorem Sd15_9_z0 : ∀ i, 0 ≤ i → i < 0 → Sd15_9_Z 0 i = true := by omega
theorem Sd15_9_z1 : ∀ i, 0 ≤ i → i < 0 → Sd15_9_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_9_z2 : ∀ i, 0 ≤ i → i < 1 → Sd15_9_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd15_9_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_9_z3 : ∀ i, 0 ≤ i → i < 1 → Sd15_9_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd15_9_Z 3) 1 0 = true)
theorem Sd15_9_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd15_9_NN s, Sd15_9_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd15_9_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_9_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_9_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd15_9_z3 i (Nat.zero_le i) hi
def Sd15_9_RootG (s : Nat) : Bool :=
  scr dom_d15_9 Sd15_9_goalM s Sd15_9_pool6G Sd15_9_xsM || Sd15_9_cutHit s (Sd15_9_ori Sd15_9_xsM) || found Sd15_9_SS Sd15_9_NN Sd15_9_idx s (Sd15_9_ori Sd15_9_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd15_9_rootChecked : span Sd15_9_RootG 2 2 = true := by decide +kernel
theorem Sd15_9_proper_failG : ∀ zs ∈ Sd15_9_xsM.sublists, zs ≠ Sd15_9_xsM → unorientedCov Sd15_9_pairsG zs = false := by decide +kernel
theorem Sd15_9_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d15_9 Sd15_9_goalM s Sd15_9_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd15_9_rootChecked s hmin (by omega)
  unfold Sd15_9_RootG at hr
  rw [scr_no Sd15_9_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd15_9_cutHit_sound hcut (Sd15_9_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd15_9_SD_eq (by decide +kernel) Sd15_9_ori_ok Sd15_9_cutHitH_sound Sd15_9_checked s hs _ hf.1 (Run.perm hf.2 (Sd15_9_ori_ok h))
theorem Sd15_9_noCircuit : Lower dom_d15_9 roots_d15_9 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_9_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_9_proper_failG Sd15_9_noRunFull
theorem low_d15_9 : Lower dom_d15_9 roots_d15_9 goalT 4 := Sd15_9_noCircuit

def dom_d7_1 : Nat := (144680345676153346 * 18446744073709551616 + 144680345676153346)
set_option maxRecDepth 100000 in
def roots_d7_1 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_1 : Lower dom_d7_1 roots_d7_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((144117387132666368 * 18446744073709551616 + 144117387132666368), 49, 57)] (by decide +kernel) (by decide +kernel) low_d15_9

def dom_d15_11 : Nat := (576469548530665472 * 18446744073709551616 + 576469548530665472)
set_option maxRecDepth 100000 in
def roots_d15_11 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_11 : List (Nat × Nat) := [((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d15_11 : Lower dom_d15_7 roots_d15_7 (applyMoves isoMv_d15_11 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_7
theorem low_d15_11 : Lower dom_d15_11 roots_d15_11 goalT 4 :=
  lower_iso isoMv_d15_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_11

def dom_d7_3 : Nat := (578721382704613384 * 18446744073709551616 + 578721382704613384)
set_option maxRecDepth 100000 in
def roots_d7_3 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_3 : Lower dom_d7_3 roots_d7_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((576469548530665472 * 18446744073709551616 + 576469548530665472), 51, 59)] (by decide +kernel) (by decide +kernel) low_d15_11

def dom_d23_17 : Nat := (144678138062962688 * 18446744073709551616 + 144678138062962688)
set_option maxRecDepth 100000 in
def roots_d23_17 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_17 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_17 : Lower dom_d15_9 roots_d15_9 (applyMoves isoMv_d23_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_9
theorem low_d23_17 : Lower dom_d23_17 roots_d23_17 goalT 4 :=
  lower_iso isoMv_d23_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_17

def dom_d21_17 : Nat := (723390690314813440 * 18446744073709551616 + 723390690314813440)
set_option maxRecDepth 100000 in
def roots_d21_17 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_17 : Lower dom_d21_17 roots_d21_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((578712552251850752 * 18446744073709551616 + 578712552251850752), 81, 83)] (by decide +kernel) (by decide +kernel) low_d23_17

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd5_1_pairsG : List (Nat × Nat) := [(19, 83), (25, 57), (25, 89), (27, 59), (27, 91), (33, 97), (35, 99), (41, 57), (41, 105), (43, 59), (43, 107), (49, 57), (49, 113), (51, 59), (51, 115), (65, 97), (67, 83), (67, 99), (73, 89), (73, 105), (75, 91), (75, 107), (81, 83), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd5_1_r1sG : List Nat := [19, 25, 25, 27, 27, 33, 35, 41, 41, 43, 43, 49, 49, 51, 51, 65, 67, 67, 73, 73, 75, 75, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd5_1_r2sG : List Nat := [83, 57, 89, 59, 91, 97, 99, 57, 105, 59, 107, 57, 113, 59, 115, 97, 83, 99, 89, 105, 91, 107, 83, 89, 113]
def Sd5_1_mpG : Nat := 2 ^ 25 - 1
set_option maxRecDepth 100000 in
def Sd5_1_pool6G : List Nat := []
def Sd5_1_xsM : List Nat := roots_d5_1.map (· &&& dom_d5_1)
def Sd5_1_goalM : Nat := goalT &&& dom_d5_1
def Sd5_1_NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 6
  | 6 => 1
  | _ => 0
def Sd5_1_dictT : Nat → List Nat
  | 0 => [(578721382704613384 * 18446744073709551616 + 578721382704613384), (720586935663331840 * 18446744073709551616 + 720586935663331840), (723390690314813440 * 18446744073709551616 + 723390690146385920), (723401728212336640 * 18446744073709551616 + 0), (723401728212336640 * 18446744073709551616 + 723401728212336640), (723401728380766730 * 18446744073709551616 + 0), (723390690314813440 * 18446744073709551616 + 723390690314813440), (723401728380766730 * 18446744073709551616 + 723401728212336640), (720586935663331840 * 18446744073709551616 + 720586935495557120), 723401728380766730, (168430090 * 18446744073709551616 + 168430090)]
  | _ => []
def Sd5_1_wireAt (i : Nat) : Nat := (Sd5_1_dictT (i / 64)).getD (i % 64) 0
def Sd5_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd5_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 4, 5], [0, 1, 6, 3, 7], [0, 8, 6, 4, 5]]
  | _ => []
def Sd5_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 3, 4, 5], [9, 0, 1, 6, 4, 5], [10, 0, 1, 6, 4, 5], [0, 1, 6, 4, 5, 7], [9, 0, 1, 6, 4], [10, 0, 1, 6, 5]]
  | _ => []
def Sd5_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 1, 6, 4, 5]]
  | _ => []
def Sd5_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd5_1_stT_L3
  | 4 => Sd5_1_stT_L4
  | 5 => Sd5_1_stT_L5
  | 6 => Sd5_1_stT_L6
  | _ => fun _ => []
def Sd5_1_SS (s j : Nat) : List Nat := ((Sd5_1_stT s (j / 64)).getD (j % 64) []).map Sd5_1_wireAt
def Sd5_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd5_1_SS s j).map (fun w => (w, projBit Sd5_1_r1sG w, projBit Sd5_1_r2sG w))
theorem Sd5_1_SD_eq (s j : Nat) :
    Sd5_1_SD s j = (Sd5_1_SS s j).map (fun w => (w, projBit Sd5_1_r1sG w, projBit Sd5_1_r2sG w)) := rfl
def Sd5_1_htAt (s i : Nat) : Nat := hk 0 (Sd5_1_SS s i)
def Sd5_1_BM : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 2
  | _ => 1
def Sd5_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd5_1_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3]
  | _ => []
def Sd5_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 0, 2, 2, 3, 3]
  | _ => []
def Sd5_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd5_1_btT : Nat → Nat → List Nat
  | 3 => Sd5_1_btT_L3
  | 4 => Sd5_1_btT_L4
  | 5 => Sd5_1_btT_L5
  | 6 => Sd5_1_btT_L6
  | _ => fun _ => []
def Sd5_1_btAt (s b : Nat) : Nat := (Sd5_1_btT s (b / 64)).getD (b % 64) 0
def Sd5_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd5_1_htAt s) (Sd5_1_NN s) h1 4 (Sd5_1_btAt s (h1 % Sd5_1_BM s))
def Sd5_1_idx (s : Nat) (zs : List Nat) : Nat := Sd5_1_idxH s (hk 0 zs)
def Sd5_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(3, 0), (0, 0), (1, 0), (2, 0)]
  | _ => []
def Sd5_1_CM : Nat → Nat
  | 4 => 4
  | 5 => 16
  | _ => 1
def Sd5_1_cpT_L4 : Nat → List Nat
  | 0 => [12814970519553, 24668862414849, 56233460891649, 9534094180352, 19576887312386, 40812892651523, 47869321543682]
  | _ => []
def Sd5_1_cpT_L5 : Nat → List Nat
  | 0 => [48786309121, 2729690857475, 2861007175680, 7047573340161, 12209792090113, 15664453779459, 8264110309377, 10032006430720, 12523899453442, 16297662283777, 1091239018496, 6077174644739, 417060356099, 2724888576002, 4390200082432, 10137867452417, 15300086202369, 11354404421633, 15614193565697, 16749694812163, 6565906939905, 13845636907008, 14058365190145, 777108062209, 5815182688257, 11684279877632, 16127204524035, 12488813772803, 12172372738051, 4432617340928]
  | _ => []
def Sd5_1_cpT : Nat → Nat → List Nat
  | 4 => Sd5_1_cpT_L4
  | 5 => Sd5_1_cpT_L5
  | _ => fun _ => []
def Sd5_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 3, 7]
  | _ => []
def Sd5_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 5, 6, 10, 11, 12, 17, 17, 19, 20, 23, 25, 26, 27, 28, 29, 30]
  | _ => []
def Sd5_1_cbT : Nat → Nat → List Nat
  | 4 => Sd5_1_cbT_L4
  | 5 => Sd5_1_cbT_L5
  | _ => fun _ => []
def Sd5_1_cbAt (s b : Nat) : Nat := (Sd5_1_cbT s (b / 64)).getD (b % 64) 0
def Sd5_1_cpAt (s i : Nat) : Nat := (Sd5_1_cpT s (i / 64)).getD (i % 64) 0
def Sd5_1_cvAt (k : Nat) : Nat :=
  let e := (Sd5_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd5_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d7_1 roots_d7_1 5 s ws hint
  | 1 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 2 => checkCutEntry dom_d15_9 roots_d15_9 4 s ws hint
  | 3 => checkCutEntry dom_d21_17 roots_d21_17 5 s ws hint
  | _ => false
def Sd5_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd5_1_cpAt s) (fun k => Sd5_1_checkCutByIdx s ws (Sd5_1_cvAt k)) (h1 / Sd5_1_CM s) 12
    (Sd5_1_cbAt s (h1 % Sd5_1_CM s)) (Sd5_1_cbAt s (h1 % Sd5_1_CM s + 1))
def Sd5_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd5_1_cutHitH s (hk 0 ws) ws
theorem Sd5_1_cutHitH_sound {u ys} (h : Sd5_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := by
  unfold Sd5_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd5_1_checkCutByIdx u ys (Sd5_1_cvAt k) = true := hk1
  unfold Sd5_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_17 _ hc
  · contradiction
theorem Sd5_1_cutHit_sound {u ys} (h : Sd5_1_cutHit u ys = true) : ¬ RunD dom_d5_1 Sd5_1_goalM u ys := Sd5_1_cutHitH_sound h
def Sd5_1_symsG : List (List (Nat × Nat)) := []
theorem Sd5_1_symsG_ok : Sd5_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d5_1 == dom_d5_1) && (applyMoves ms Sd5_1_goalM == Sd5_1_goalM)) = true := by decide +kernel
def Sd5_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd5_1_xsG : List Nat := []
def Sd5_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd5_1_symsG cz (hk 0 cz)
def Sd5_1_oriC (zs : List Nat) : List Nat := capply dom_d5_1 Sd5_1_goalM (csel (ckeys Sd5_1_xsG Sd5_1_goalM zs) Sd5_1_netG) zs
def Sd5_1_ori (zs : List Nat) : List Nat := Sd5_1_oriP (Sd5_1_oriC zs)
theorem Sd5_1_ori_ok {u ys} (h : RunD dom_d5_1 Sd5_1_goalM u ys) : RunD dom_d5_1 Sd5_1_goalM u (Sd5_1_ori ys) :=
  pickMin_runD 0 (Sd5_1_oriC ys) (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h) Sd5_1_symsG (Sd5_1_oriC ys) (hk 0 (Sd5_1_oriC ys)) Sd5_1_symsG_ok (capply_runD (csel (ckeys Sd5_1_xsG Sd5_1_goalM ys) Sd5_1_netG) ys h)
def Sd5_1_Z (s : Nat) := bar dom_d5_1 Sd5_1_goalM Sd5_1_pairsG Sd5_1_r1sG Sd5_1_r2sG Sd5_1_mpG Sd5_1_SD Sd5_1_SS Sd5_1_NN Sd5_1_htAt Sd5_1_idxH Sd5_1_ori 0 Sd5_1_pool6G Sd5_1_cutHitH s
theorem Sd5_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 0 i = true := by omega
theorem Sd5_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 1 i = true := by omega
theorem Sd5_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd5_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd5_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z4 : ∀ i, 0 ≤ i → i < 3 → Sd5_1_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 4) 3 0 = true)
theorem Sd5_1_z5_0 : span (Sd5_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd5_1_z5_1 : span (Sd5_1_Z 5) 2 4 = true := by decide +kernel
theorem Sd5_1_z5 : ∀ i, 0 ≤ i → i < 6 → Sd5_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd5_1_z5_0 i (by omega) (by omega) else span_ok Sd5_1_z5_1 i (by omega) (by omega))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd5_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd5_1_Z 6) 1 0 = true)
theorem Sd5_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd5_1_NN s, Sd5_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd5_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd5_1_z6 i (Nat.zero_le i) hi
def Sd5_1_RootG (s : Nat) : Bool :=
  scr dom_d5_1 Sd5_1_goalM s Sd5_1_pool6G Sd5_1_xsM || Sd5_1_cutHit s (Sd5_1_ori Sd5_1_xsM) || found Sd5_1_SS Sd5_1_NN Sd5_1_idx s (Sd5_1_ori Sd5_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd5_1_rootChecked : span Sd5_1_RootG 3 4 = true := by decide +kernel
theorem Sd5_1_proper_failG : ∀ zs ∈ Sd5_1_xsM.sublists, zs ≠ Sd5_1_xsM → unorientedCov Sd5_1_pairsG zs = false := by decide +kernel
theorem Sd5_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d5_1 Sd5_1_goalM s Sd5_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd5_1_rootChecked s hmin (by omega)
  unfold Sd5_1_RootG at hr
  rw [scr_no Sd5_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd5_1_cutHit_sound hcut (Sd5_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd5_1_SD_eq (by decide +kernel) Sd5_1_ori_ok Sd5_1_cutHitH_sound Sd5_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd5_1_ori_ok h))
theorem Sd5_1_noCircuit : Lower dom_d5_1 roots_d5_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd5_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd5_1_proper_failG Sd5_1_noRunFull
theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 7 := Sd5_1_noCircuit

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_17_pairsG : List (Nat × Nat) := [(19, 83), (21, 85), (23, 55), (23, 87), (25, 57), (25, 89), (27, 59), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (49, 57), (49, 113), (51, 55), (51, 59), (51, 115), (53, 55), (53, 61), (53, 117), (81, 83), (81, 85), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd17_17_r1sG : List Nat := [19, 21, 23, 23, 25, 25, 27, 27, 29, 29, 31, 31, 49, 49, 51, 51, 51, 53, 53, 53, 81, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd17_17_r2sG : List Nat := [83, 85, 55, 87, 57, 89, 59, 91, 61, 93, 63, 95, 57, 113, 55, 59, 115, 55, 61, 117, 83, 85, 89, 113]
def Sd17_17_mpG : Nat := 2 ^ 24 - 1
set_option maxRecDepth 100000 in
def Sd17_17_pool6G : List Nat := []
def Sd17_17_xsM : List Nat := roots_d17_17.map (· &&& dom_d17_17)
def Sd17_17_goalM : Nat := goalT &&& dom_d17_17
def Sd17_17_NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 19
  | 5 => 27
  | 6 => 9
  | 7 => 1
  | _ => 0
def Sd17_17_dictT : Nat → List Nat
  | 0 => [(12297641735349600256 * 18446744073709551616 + 12288071586141437952), (12297641735351173120 * 18446744073709551616 + 12294826985584066560), (12297641735351828480 * 18446744073709551616 + 12297641732488560640), (9838113388281462784 * 18446744073709551616 + 9838113385990848512), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12297641735340687360 * 18446744073709551616 + 12249790989299875840), (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (12297641735183400960 * 18446744073709551616 + 11574251045037015040), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12297641734779174912 * 18446744073709551616 + 9838113388281462784), (12297641735349600256 * 18446744073709551616 + 12249790989299875840), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297641735351828480 * 18446744073709551616 + 0), (12297641732488560640 * 18446744073709551616 + 0), (11574251045037015040 * 18446744073709551616 + 11718929183099977728), (11574251045037015040 * 18446744073709551616 + 11574251045205442560), (12297641735318142976 * 18446744073709551616 + 11574251045037015040), (12297641734779174912 * 18446744073709551616 + 0), (12297641735351828480 * 18446744073709551616 + 9838113388281462784), (12297641732488560640 * 18446744073709551616 + 9838113385990848512), (12297641734779174912 * 18446744073709551616 + 12297641734779174912), (12249790989299875840 * 18446744073709551616 + 12249790989311016960), (2863267840 * 18446744073709551616 + 12297641735351828480), (12297641735351828480 * 18446744073709551616 + 12297641734779174912), 2459528347070365696, (2863267840 * 18446744073709551616 + 0), 2863267840, 12297641735351828480, (2863267840 * 18446744073709551616 + 2863267840), (723390690314813440 * 18446744073709551616 + 723390690314813440), (12297641732488560640 * 18446744073709551616 + 12297641735351828480), 12297641732488560640, (9838113388281462784 * 18446744073709551616 + 12297641735351828480), (12297641735351828480 * 18446744073709551616 + 2863267840), (11574251045205442560 * 18446744073709551616 + 11574251045205442560), (12297641732488560640 * 18446744073709551616 + 11574251042342174720), (168427520 * 18446744073709551616 + 168427520)]
  | _ => []
def Sd17_17_wireAt (i : Nat) : Nat := (Sd17_17_dictT (i / 64)).getD (i % 64) 0
def Sd17_17_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd17_17_stT_L3 : Nat → List (List Nat)
  | 0 => [[3, 4, 5, 2], [6, 7, 5, 2], [8, 9, 7, 2], [4, 5, 0, 2], [6, 4, 10, 2], [11, 0, 1, 12]]
  | _ => []
def Sd17_17_stT_L4 : Nat → List (List Nat)
  | 0 => [[6, 4, 13, 5, 2], [6, 8, 11, 7, 12], [6, 8, 7, 12, 2], [8, 11, 9, 7, 12], [6, 4, 11, 5, 2], [6, 11, 7, 5, 12], [6, 8, 13, 7, 2], [6, 4, 5, 2], [4, 11, 5, 0, 12], [6, 14, 8, 11, 12], [6, 15, 8, 11, 12], [6, 8, 11, 16, 12], [3, 4, 8, 13, 2], [4, 8, 11, 17, 18], [6, 4, 5, 12, 2], [4, 8, 19, 20, 12], [6, 4, 21, 11, 12], [6, 4, 11, 10, 12], [6, 4, 8, 17, 2]]
  | _ => []
def Sd17_17_stT_L5 : Nat → List (List Nat)
  | 0 => [[6, 4, 8, 13, 12, 2], [22, 6, 4, 8, 11, 12], [6, 4, 8, 11, 12, 23], [24, 6, 4, 8, 11, 12], [25, 6, 4, 8, 11, 12], [26, 6, 4, 8, 11, 12], [6, 4, 11, 5, 12], [6, 4, 8, 11, 17, 12], [27, 28, 6, 4, 8], [6, 4, 8, 13, 2], [27, 29, 6, 8, 11], [3, 4, 8, 11, 12, 2], [4, 8, 11, 20, 12, 18], [6, 4, 8, 11, 30, 12], [6, 8, 11, 7, 12], [28, 29, 6, 8, 12], [6, 4, 13, 11, 5, 12], [31, 6, 4, 8, 11, 12], [6, 4, 8, 11, 7, 12], [6, 32, 4, 8, 11, 12], [6, 4, 8, 11, 12, 33], [6, 4, 8, 20, 12, 2], [6, 4, 34, 8, 11, 12], [6, 4, 8, 13, 11, 2], [6, 4, 8, 35, 11, 12], [6, 8, 13, 11, 7, 12], [36, 6, 4, 8, 11, 12]]
  | _ => []
def Sd17_17_stT_L6 : Nat → List (List Nat)
  | 0 => [[27, 6, 4, 8, 11, 12], [28, 6, 4, 8, 11, 12], [6, 4, 8, 13, 11, 12], [27, 6, 4, 8, 11], [28, 6, 4, 8, 12], [6, 4, 8, 11, 12, 18], [6, 4, 8, 11, 12, 2], [29, 6, 8, 11, 12], [6, 4, 8, 11, 20, 12]]
  | _ => []
def Sd17_17_stT_L7 : Nat → List (List Nat)
  | 0 => [[6, 4, 8, 11, 12]]
  | _ => []
def Sd17_17_stT : Nat → Nat → List (List Nat)
  | 2 => Sd17_17_stT_L2
  | 3 => Sd17_17_stT_L3
  | 4 => Sd17_17_stT_L4
  | 5 => Sd17_17_stT_L5
  | 6 => Sd17_17_stT_L6
  | 7 => Sd17_17_stT_L7
  | _ => fun _ => []
def Sd17_17_SS (s j : Nat) : List Nat := ((Sd17_17_stT s (j / 64)).getD (j % 64) []).map Sd17_17_wireAt
def Sd17_17_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_17_SS s j).map (fun w => (w, projBit Sd17_17_r1sG w, projBit Sd17_17_r2sG w))
theorem Sd17_17_SD_eq (s j : Nat) :
    Sd17_17_SD s j = (Sd17_17_SS s j).map (fun w => (w, projBit Sd17_17_r1sG w, projBit Sd17_17_r2sG w)) := rfl
def Sd17_17_htAt (s i : Nat) : Nat := hk 0 (Sd17_17_SS s i)
def Sd17_17_BM : Nat → Nat
  | 2 => 2
  | 3 => 10
  | 4 => 29
  | 5 => 41
  | 6 => 14
  | 7 => 2
  | _ => 1
def Sd17_17_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_17_btT_L3 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 1, 1, 1, 2, 4, 4]
  | _ => []
def Sd17_17_btT_L4 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 8, 9, 10, 11, 12, 14, 15, 15, 16, 17, 18, 18, 19, 19]
  | _ => []
def Sd17_17_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 5, 6, 6, 7, 8, 8, 10, 11, 11, 12, 14, 14, 14, 14, 15, 17, 18, 18, 18, 19, 21, 21, 21, 23, 24, 24, 27, 27, 27, 27]
  | _ => []
def Sd17_17_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 4, 5, 6, 6, 7, 7, 7, 7, 7, 8, 9]
  | _ => []
def Sd17_17_btT_L7 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_17_btT : Nat → Nat → List Nat
  | 2 => Sd17_17_btT_L2
  | 3 => Sd17_17_btT_L3
  | 4 => Sd17_17_btT_L4
  | 5 => Sd17_17_btT_L5
  | 6 => Sd17_17_btT_L6
  | 7 => Sd17_17_btT_L7
  | _ => fun _ => []
def Sd17_17_btAt (s b : Nat) : Nat := (Sd17_17_btT s (b / 64)).getD (b % 64) 0
def Sd17_17_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_17_htAt s) (Sd17_17_NN s) h1 4 (Sd17_17_btAt s (h1 % Sd17_17_BM s))
def Sd17_17_idx (s : Nat) (zs : List Nat) : Nat := Sd17_17_idxH s (hk 0 zs)
def Sd17_17_hdT : Nat → List (Nat × Nat)
  | 0 => [(843874816, 0), (2, 0), (1095533056, 0), (0, 0), (1078755840, 0), (528641, 0), (1074565632, 0), (1, 0), (24832, 0), (823552, 0), (57600, 0), (807168, 0), (41216, 0), (819456, 0), (790784, 0), (545024, 0), (528640, 0)]
  | _ => []
def Sd17_17_CM : Nat → Nat
  | 3 => 1
  | 4 => 9
  | 5 => 28
  | 6 => 8
  | _ => 1
def Sd17_17_cpT_L3 : Nat → List Nat
  | 0 => [90615718739968]
  | _ => []
def Sd17_17_cpT_L4 : Nat → List Nat
  | 0 => [2093848592386, 2920565374979, 181093072896, 1477004754945, 5844169850884, 8916037140485, 11647671861249, 19312299671553, 5786340950016, 6055999111168, 7872910393347, 12036057464838, 25239632216071, 24199828537345, 24821235580929, 25635944071171]
  | _ => []
def Sd17_17_cpT_L5 : Nat → List Nat
  | 0 => [6295973462030, 2173814308872, 2501080580099, 7939399483393, 3423938478089, 4290401468428, 161931001857, 2702569111564, 8361230204931, 5298581143553, 1452751978499, 491709399047, 4201934684161, 3878152634369, 4311712006145, 7987486982145, 9145671680003, 938753130499, 2316891652106, 6494163697679, 10000441212936, 1221593595914, 1535575785481, 1641556869125, 6661716115465, 316819963912, 2993163599873, 4499195691018, 5986031894531, 6802061459457, 904401780743, 447962611719, 4764195553293, 9219765174284, 3227957788675, 3570529665031, 355460186119, 3241264480263, 6409836953610, 1846481321995, 6920764129283, 1370702020609, 5035250548745, 7036111355911, 8530590629903, 8832714342401, 3483245084680, 5242546552846, 7384702386188, 2108097363980, 4850871369741, 7738789658634, 8886964453377, 10018262155280, 347047002121]
  | _ => []
def Sd17_17_cpT_L6 : Nat → List Nat
  | 0 => [6628319559681, 7608350081031, 30356358823939, 4211607863299, 3285636022275, 30831943942147, 24068087021571, 8021757591555, 19354909868035, 28372553302017, 32467148668935, 295466369025, 15826081677315, 23187522584579, 26601245179907]
  | _ => []
def Sd17_17_cpT : Nat → Nat → List Nat
  | 3 => Sd17_17_cpT_L3
  | 4 => Sd17_17_cpT_L4
  | 5 => Sd17_17_cpT_L5
  | 6 => Sd17_17_cpT_L6
  | _ => fun _ => []
def Sd17_17_cbT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_17_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 6, 6, 8, 8, 13, 16, 16]
  | _ => []
def Sd17_17_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 4, 6, 9, 10, 11, 11, 13, 15, 15, 17, 21, 22, 25, 25, 30, 31, 34, 36, 39, 39, 40, 41, 43, 46, 49, 54, 55]
  | _ => []
def Sd17_17_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 3, 4, 6, 7, 8, 11, 15]
  | _ => []
def Sd17_17_cbT : Nat → Nat → List Nat
  | 3 => Sd17_17_cbT_L3
  | 4 => Sd17_17_cbT_L4
  | 5 => Sd17_17_cbT_L5
  | 6 => Sd17_17_cbT_L6
  | _ => fun _ => []
def Sd17_17_cbAt (s b : Nat) : Nat := (Sd17_17_cbT s (b / 64)).getD (b % 64) 0
def Sd17_17_cpAt (s i : Nat) : Nat := (Sd17_17_cpT s (i / 64)).getD (i % 64) 0
def Sd17_17_cvAt (k : Nat) : Nat :=
  let e := (Sd17_17_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_17_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d25_17 roots_d25_17 6 s ws hint
  | 1 => checkCutEntry dom_d21_17 roots_d21_17 5 s ws hint
  | 2 => checkCutEntry dom_d23_17 roots_d23_17 4 s ws hint
  | _ => false
def Sd17_17_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd17_17_cpAt s) (fun k => Sd17_17_checkCutByIdx s ws (Sd17_17_cvAt k)) (h1 / Sd17_17_CM s) 12
    (Sd17_17_cbAt s (h1 % Sd17_17_CM s)) (Sd17_17_cbAt s (h1 % Sd17_17_CM s + 1))
def Sd17_17_cutHit (s : Nat) (ws : List Nat) : Bool := Sd17_17_cutHitH s (hk 0 ws) ws
theorem Sd17_17_cutHitH_sound {u ys} (h : Sd17_17_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d17_17 Sd17_17_goalM u ys := by
  unfold Sd17_17_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd17_17_checkCutByIdx u ys (Sd17_17_cvAt k) = true := hk1
  unfold Sd17_17_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d23_17 _ hc
  · contradiction
theorem Sd17_17_cutHit_sound {u ys} (h : Sd17_17_cutHit u ys = true) : ¬ RunD dom_d17_17 Sd17_17_goalM u ys := Sd17_17_cutHitH_sound h
def Sd17_17_symsG : List (List (Nat × Nat)) := []
theorem Sd17_17_symsG_ok : Sd17_17_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_17 == dom_d17_17) && (applyMoves ms Sd17_17_goalM == Sd17_17_goalM)) = true := by decide +kernel
def Sd17_17_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd17_17_xsG : List Nat := [(9838113388281462784 * 18446744073709551616 + 9838113388281462784), (11574251045037015040 * 18446744073709551616 + 11574251045037015040)]
def Sd17_17_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_17_symsG cz (hk 0 cz)
def Sd17_17_oriC (zs : List Nat) : List Nat := capply dom_d17_17 Sd17_17_goalM (csel (ckeys Sd17_17_xsG Sd17_17_goalM zs) Sd17_17_netG) zs
def Sd17_17_ori (zs : List Nat) : List Nat := Sd17_17_oriP (Sd17_17_oriC zs)
theorem Sd17_17_ori_ok {u ys} (h : RunD dom_d17_17 Sd17_17_goalM u ys) : RunD dom_d17_17 Sd17_17_goalM u (Sd17_17_ori ys) :=
  pickMin_runD 0 (Sd17_17_oriC ys) (capply_runD (csel (ckeys Sd17_17_xsG Sd17_17_goalM ys) Sd17_17_netG) ys h) Sd17_17_symsG (Sd17_17_oriC ys) (hk 0 (Sd17_17_oriC ys)) Sd17_17_symsG_ok (capply_runD (csel (ckeys Sd17_17_xsG Sd17_17_goalM ys) Sd17_17_netG) ys h)
def Sd17_17_Z (s : Nat) := bar dom_d17_17 Sd17_17_goalM Sd17_17_pairsG Sd17_17_r1sG Sd17_17_r2sG Sd17_17_mpG Sd17_17_SD Sd17_17_SS Sd17_17_NN Sd17_17_htAt Sd17_17_idxH Sd17_17_ori 0 Sd17_17_pool6G Sd17_17_cutHitH s
theorem Sd17_17_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 0 i = true := by omega
theorem Sd17_17_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z2 : ∀ i, 0 ≤ i → i < 1 → Sd17_17_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 2) 1 0 = true)
theorem Sd17_17_z3_0 : span (Sd17_17_Z 3) 4 0 = true := by decide +kernel
theorem Sd17_17_z3_1 : span (Sd17_17_Z 3) 2 4 = true := by decide +kernel
theorem Sd17_17_z3 : ∀ i, 0 ≤ i → i < 6 → Sd17_17_Z 3 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_17_z3_0 i (by omega) (by omega) else span_ok Sd17_17_z3_1 i (by omega) (by omega))
theorem Sd17_17_z4_0 : span (Sd17_17_Z 4) 4 0 = true := by decide +kernel
theorem Sd17_17_z4_1 : span (Sd17_17_Z 4) 4 4 = true := by decide +kernel
theorem Sd17_17_z4_2 : span (Sd17_17_Z 4) 4 8 = true := by decide +kernel
theorem Sd17_17_z4_3 : span (Sd17_17_Z 4) 4 12 = true := by decide +kernel
theorem Sd17_17_z4_4 : span (Sd17_17_Z 4) 3 16 = true := by decide +kernel
theorem Sd17_17_z4 : ∀ i, 0 ≤ i → i < 19 → Sd17_17_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd17_17_z4_0 i (by omega) (by omega) else span_ok Sd17_17_z4_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd17_17_z4_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd17_17_z4_3 i (by omega) (by omega) else span_ok Sd17_17_z4_4 i (by omega) (by omega))))
theorem Sd17_17_z5_0 : span (Sd17_17_Z 5) 4 0 = true := by decide +kernel
theorem Sd17_17_z5_1 : span (Sd17_17_Z 5) 4 4 = true := by decide +kernel
theorem Sd17_17_z5_2 : span (Sd17_17_Z 5) 4 8 = true := by decide +kernel
theorem Sd17_17_z5_3 : span (Sd17_17_Z 5) 4 12 = true := by decide +kernel
theorem Sd17_17_z5_4 : span (Sd17_17_Z 5) 4 16 = true := by decide +kernel
theorem Sd17_17_z5_5 : span (Sd17_17_Z 5) 4 20 = true := by decide +kernel
theorem Sd17_17_z5_6 : span (Sd17_17_Z 5) 3 24 = true := by decide +kernel
theorem Sd17_17_z5 : ∀ i, 0 ≤ i → i < 27 → Sd17_17_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd17_17_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd17_17_z5_1 i (by omega) (by omega) else span_ok Sd17_17_z5_2 i (by omega) (by omega))) else (if h1 : i < 20 then (if h2 : i < 16 then span_ok Sd17_17_z5_3 i (by omega) (by omega) else span_ok Sd17_17_z5_4 i (by omega) (by omega)) else (if h2 : i < 24 then span_ok Sd17_17_z5_5 i (by omega) (by omega) else span_ok Sd17_17_z5_6 i (by omega) (by omega))))
theorem Sd17_17_z6_0 : span (Sd17_17_Z 6) 4 0 = true := by decide +kernel
theorem Sd17_17_z6_1 : span (Sd17_17_Z 6) 4 4 = true := by decide +kernel
theorem Sd17_17_z6_2 : span (Sd17_17_Z 6) 1 8 = true := by decide +kernel
theorem Sd17_17_z6 : ∀ i, 0 ≤ i → i < 9 → Sd17_17_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd17_17_z6_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd17_17_z6_1 i (by omega) (by omega) else span_ok Sd17_17_z6_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z7 : ∀ i, 0 ≤ i → i < 1 → Sd17_17_Z 7 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 7) 1 0 = true)
theorem Sd17_17_checked (s : Nat) (hs : s ≤ 7) : ∀ i < Sd17_17_NN s, Sd17_17_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_17_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z7 i (Nat.zero_le i) hi
def Sd17_17_RootG (s : Nat) : Bool :=
  scr dom_d17_17 Sd17_17_goalM s Sd17_17_pool6G Sd17_17_xsM || Sd17_17_cutHit s (Sd17_17_ori Sd17_17_xsM) || found Sd17_17_SS Sd17_17_NN Sd17_17_idx s (Sd17_17_ori Sd17_17_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_rootChecked : span Sd17_17_RootG 4 4 = true := by decide +kernel
theorem Sd17_17_proper_failG : ∀ zs ∈ Sd17_17_xsM.sublists, zs ≠ Sd17_17_xsM → unorientedCov Sd17_17_pairsG zs = false := by decide +kernel
theorem Sd17_17_noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_d17_17 Sd17_17_goalM s Sd17_17_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_17_rootChecked s hmin (by omega)
  unfold Sd17_17_RootG at hr
  rw [scr_no Sd17_17_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_17_cutHit_sound hcut (Sd17_17_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_17_SD_eq (by decide +kernel) Sd17_17_ori_ok Sd17_17_cutHitH_sound Sd17_17_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_17_ori_ok h))
theorem Sd17_17_noCircuit : Lower dom_d17_17 roots_d17_17 goalT 8 :=
  noCircuit_gen (cap := 7) (pairs := Sd17_17_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_17_proper_failG Sd17_17_noRunFull
theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 8 := Sd17_17_noCircuit

def dom_d3_1 : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
set_option maxRecDepth 100000 in
def roots_d3_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d3_1 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d3_1 : Lower dom_d5_1 roots_d5_1 (applyMoves isoMv_d3_1 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d5_1
theorem low_d3_1 : Lower dom_d3_1 roots_d3_1 goalT 7 :=
  lower_iso isoMv_d3_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d3_1

def dom_d15_13 : Nat := (2305878194122661888 * 18446744073709551616 + 2305878194122661888)
set_option maxRecDepth 100000 in
def roots_d15_13 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d15_13 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
theorem lowT_d15_13 : Lower dom_d15_7 roots_d15_7 (applyMoves isoMv_d15_13 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_7
theorem low_d15_13 : Lower dom_d15_13 roots_d15_13 goalT 4 :=
  lower_iso isoMv_d15_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d15_13

def dom_d7_5 : Nat := (2314885530818453536 * 18446744073709551616 + 2314885530818453536)
set_option maxRecDepth 100000 in
def roots_d7_5 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d7_5 : Lower dom_d7_5 roots_d7_5 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2305878194122661888 * 18446744073709551616 + 2305878194122661888), 53, 61)] (by decide +kernel) (by decide +kernel) low_d15_13

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 53, 55)] (by decide +kernel) (by decide +kernel) low_d7_5

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(19, 83), (21, 85), (23, 55), (23, 87), (25, 57), (25, 89), (27, 59), (27, 91), (29, 61), (29, 93), (31, 63), (31, 95), (33, 97), (35, 99), (37, 101), (39, 55), (39, 103), (41, 57), (41, 105), (43, 59), (43, 107), (45, 61), (45, 109), (47, 63), (47, 111), (49, 57), (49, 113), (51, 55), (51, 59), (51, 115), (53, 55), (53, 61), (53, 117), (65, 97), (67, 83), (67, 99), (69, 85), (69, 101), (71, 87), (71, 103), (73, 89), (73, 105), (75, 91), (75, 107), (77, 93), (77, 109), (79, 95), (79, 111), (81, 83), (81, 85), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [19, 21, 23, 23, 25, 25, 27, 27, 29, 29, 31, 31, 33, 35, 37, 39, 39, 41, 41, 43, 43, 45, 45, 47, 47, 49, 49, 51, 51, 51, 53, 53, 53, 65, 67, 67, 69, 69, 71, 71, 73, 73, 75, 75, 77, 77, 79, 79, 81, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [83, 85, 55, 87, 57, 89, 59, 91, 61, 93, 63, 95, 97, 99, 101, 55, 103, 57, 105, 59, 107, 61, 109, 63, 111, 57, 113, 55, 59, 115, 55, 61, 117, 97, 83, 99, 85, 101, 87, 103, 89, 105, 91, 107, 93, 109, 95, 111, 83, 85, 89, 113]
def Sd1_1_mpG : Nat := 2 ^ 52 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 3 => 3
  | 4 => 22
  | 5 => 66
  | 6 => 92
  | 7 => 72
  | 8 => 10
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(12297641735351828480 * 18446744073709551616 + 12297641732488560640), (12297829379609722880 * 18446744073709551616 + 0), (12297829382470806152 * 18446744073709551616 + 12288259087233755784), (12297829382472379040 * 18446744073709551616 + 12295014589755599520), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297829381900372104 * 18446744073709551616 + 9838263505978427528), (12297829382304563200 * 18446744073709551616 + 11574251042342174720), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (12297829382461893120 * 18446744073709551616 + 12249977906276641280), (9838113388281462784 * 18446744073709551616 + 9838113385990848512), (11574427654092267680 * 18446744073709551616 + 11574427651397386240), (2863267840 * 18446744073709551616 + 12297641732488560640), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829382473034410 * 18446744073709551616 + 12297829379609722880), (11574251045037015040 * 18446744073709551616 + 11574251042342174720), (12297829382304604320 * 18446744073709551616 + 11574427654092267680), (12297829379609722880 * 18446744073709551616 + 2863311530), (12297641735183400960 * 18446744073709551616 + 11574251042342174720), (11574427654092267680 * 18446744073709551616 + 11574427654260697770), (12249977906276641280 * 18446744073709551616 + 12249977906287782570), (12249978636421081770 * 18446744073709551616 + 12249978636432222890), (9838263505978427528 * 18446744073709551616 + 9838263503687778304), (12297829382473034410 * 18446744073709551616 + 0), (11574438692158220970 * 18446744073709551616 + 11574438692326648490), (12297829382304604320 * 18446744073709551616 + 11574427651397386240), (12297641735340687360 * 18446744073709551616 + 12249790986447749120), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 11574427654092267680), (12297829382473034410 * 18446744073709551616 + 12297829381900372104), (2694840320 * 18446744073709551616 + 11574251045037015040), (2863267840 * 18446744073709551616 + 12297641735351828480), (2863311530 * 18446744073709551616 + 12297829382473034410), 12297829382473034410, (12297641735351828480 * 18446744073709551616 + 12297641734779174912), (12297829382473034410 * 18446744073709551616 + 2863311530), (723401728380766730 * 18446744073709551616 + 723401728380766730), (2694881440 * 18446744073709551616 + 11574427654092267680), (12297829379609722880 * 18446744073709551616 + 9838263503687778304), (187647121205930 * 18446744073709551616 + 187649984473770), (12297829379609722880 * 18446744073709551616 + 12297829382473034410), 2863311530, (12297829381900372104 * 18446744073709551616 + 0), (2863311530 * 18446744073709551616 + 12297829379609722880), (12297829381900372104 * 18446744073709551616 + 12297829381900372104), (12153149036796881064 * 18446744073709551616 + 12153149036796881064), (12297791853048793224 * 18446744073709551616 + 12297791852476139656), (2863311530 * 18446744073709551616 + 2863311530), 12297829382304604320, 12297829379609722880, (2863311530 * 18446744073709551616 + 2459565878785256106), (2863311530 * 18446744073709551616 + 0), (572662306 * 18446744073709551616 + 12297829382473034410), (2863311530 * 18446744073709551616 + 2290649224), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), (11574427654260697770 * 18446744073709551616 + 11574427654260697770), (11574427654092267680 * 18446744073709551616 + 12297829382473034410)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3], [4, 0, 5, 6], [7, 0, 6, 8]]
  | _ => []
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[9, 10, 4, 0, 1], [11, 7, 12, 4, 1], [7, 0, 1, 8, 3], [13, 1, 2, 3, 14], [15, 4, 0, 1, 5], [7, 15, 0, 1, 8], [4, 0, 1, 5, 16], [7, 12, 4, 0, 17], [7, 0, 1, 16, 8], [10, 4, 0, 1, 5], [7, 4, 18, 0, 1], [7, 10, 0, 1, 8], [7, 19, 4, 0, 1], [7, 12, 20, 0, 1], [7, 12, 21, 0, 1], [7, 4, 0, 1, 6], [22, 10, 4, 0, 1], [7, 4, 0, 6, 23], [7, 24, 4, 0, 1], [9, 15, 4, 0, 1], [7, 4, 0, 1, 25], [7, 12, 26, 0, 1]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[22, 10, 4, 13, 1, 14], [7, 4, 13, 1, 25, 14], [7, 15, 4, 0, 1, 27], [7, 12, 0, 1, 8, 14], [7, 13, 1, 16, 8, 14], [7, 12, 4, 0, 1, 28], [7, 15, 4, 0, 1, 23], [7, 12, 4, 0, 1, 29], [9, 15, 4, 0, 27, 23], [7, 12, 20, 0, 27, 23], [7, 12, 4, 13, 17], [10, 4, 13, 1, 5, 14], [7, 10, 4, 0, 1, 14], [30, 31, 7, 4, 27, 23], [32, 7, 12, 4, 0, 1], [7, 12, 20, 13, 1, 14], [7, 4, 0, 1, 16], [7, 10, 13, 1, 8, 14], [33, 7, 12, 4, 0, 1], [7, 12, 4, 34, 1, 14], [7, 4, 0, 1, 27, 16], [7, 12, 4, 0, 1, 5], [7, 12, 4, 0, 27, 35], [7, 12, 0, 1, 8], [36, 7, 4, 0, 1], [32, 7, 12, 4, 0], [7, 4, 0, 1, 16, 23], [37, 31, 7, 4, 27, 23], [7, 15, 4, 0, 1, 14], [13, 1, 27, 2, 3, 23], [7, 19, 4, 0, 27, 23], [7, 12, 0, 1, 27, 8], [7, 12, 4, 0, 38, 23], [7, 12, 0, 1, 8, 23], [7, 10, 4, 0, 1], [39, 7, 12, 4, 1], [7, 12, 4, 0, 40, 23], [7, 19, 4, 13, 1, 14], [7, 12, 21, 0, 27, 23], [41, 7, 12, 4, 0, 1], [39, 7, 12, 4, 0, 1], [7, 24, 4, 0, 27, 23], [31, 7, 12, 4, 27, 23], [31, 7, 4, 27, 16, 23], [7, 12, 4, 0, 27, 42], [7, 10, 4, 0, 1, 27], [43, 7, 12, 4, 13, 1], [7, 12, 4, 13, 17, 14], [7, 13, 1, 8, 3, 14], [7, 12, 4, 0, 1, 44], [7, 10, 4, 0, 1, 23], [7, 12, 45, 4, 0, 1], [31, 7, 12, 4, 1, 14], [9, 10, 4, 0, 27, 23], [7, 4, 0, 27, 16, 23], [31, 7, 12, 27, 8, 23], [7, 12, 4, 0, 46, 1], [4, 13, 1, 5, 16, 14], [47, 7, 12, 4, 0, 1], [13, 27, 5, 16, 8, 23], [22, 10, 4, 0, 27, 23], [7, 4, 0, 1, 16, 14], [7, 4, 13, 27, 25, 23], [7, 15, 4, 0, 1]]
  | 1 => [[7, 12, 0, 27, 8, 23], [43, 7, 12, 4, 13]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[48, 7, 12, 4, 13, 27, 23], [31, 7, 12, 4, 27, 23], [49, 7, 12, 4, 13, 1, 23], [7, 12, 4, 13, 40, 23, 14], [37, 32, 7, 4, 13, 27, 23], [47, 7, 4, 13, 27, 16, 23], [50, 7, 12, 4, 13, 27, 23], [39, 7, 12, 4, 27, 23], [7, 13, 1, 27, 16, 8, 23], [7, 12, 4, 0, 1, 23], [7, 12, 4, 0, 27, 23, 29], [47, 7, 12, 13, 8, 23], [7, 10, 4, 0, 27, 23, 14], [51, 7, 12, 4, 13, 35], [7, 12, 4, 13, 27, 40, 23], [33, 7, 12, 13, 27, 8, 23], [7, 15, 4, 0, 27, 23, 14], [7, 12, 4, 0, 1], [7, 12, 4, 13, 1, 14, 29], [7, 4, 13, 1, 27, 16, 14], [7, 12, 13, 1, 8, 23, 14], [41, 7, 12, 4, 0, 27, 23], [33, 47, 36, 7, 4, 13], [31, 7, 12, 4, 1, 27, 23], [41, 7, 19, 4, 13, 27, 23], [7, 12, 45, 4, 0, 27, 23], [32, 7, 12, 13, 27, 8, 23], [7, 19, 4, 13, 27, 23, 14], [33, 7, 12, 13, 27, 8], [7, 12, 13, 1, 8, 14], [7, 12, 4, 34, 27, 23, 14], [41, 7, 12, 4, 13, 1, 14], [47, 7, 4, 13, 16, 23], [7, 12, 4, 0, 46, 27, 23], [7, 12, 45, 4, 13, 1, 14], [52, 7, 12, 4, 13, 27, 23], [53, 7, 12, 4, 13, 27, 23], [33, 7, 4, 13, 27, 16, 23], [41, 7, 10, 4, 13, 27, 23], [7, 4, 13, 1, 16, 23, 14], [7, 10, 4, 13, 1, 27, 14], [47, 7, 12, 4, 0, 27, 23], [39, 7, 12, 4, 0, 27, 23], [32, 7, 4, 13, 27, 16, 23], [7, 12, 4, 13, 38, 23, 14], [33, 7, 4, 13, 27, 16], [41, 7, 12, 4, 13, 27, 23], [7, 4, 13, 1, 16, 14], [7, 12, 4, 0, 27, 23, 28], [47, 36, 54, 4, 13, 23], [47, 7, 12, 4, 13, 1, 14], [49, 7, 12, 4, 13, 40], [7, 12, 4, 13, 27, 35, 14], [41, 7, 12, 20, 13, 27, 23], [7, 12, 4, 13, 1, 28, 14], [7, 12, 4, 0, 1, 27, 14], [7, 10, 4, 0, 27, 23], [49, 7, 12, 4, 13, 27, 23], [7, 12, 20, 13, 27, 23, 14], [33, 36, 54, 4, 13, 27], [7, 15, 4, 0, 27, 23], [7, 12, 4, 0, 27, 44, 23], [32, 7, 12, 4, 13, 14], [7, 10, 4, 13, 1, 14]]
  | 1 => [[47, 7, 12, 4, 0, 23], [7, 12, 4, 13, 1, 44, 14], [32, 7, 12, 4, 13, 27, 23], [41, 7, 12, 4, 13, 1], [33, 7, 12, 4, 0, 27, 23], [7, 12, 4, 0, 1, 23, 14], [22, 10, 4, 13, 27, 23, 14], [7, 12, 13, 27, 8, 23, 14], [7, 12, 13, 1, 27, 8, 14], [49, 7, 12, 4, 13, 40, 23], [33, 7, 12, 4, 13, 1, 14], [33, 7, 12, 4, 0, 27], [7, 12, 4, 13, 1, 5, 14], [7, 12, 4, 0, 1, 14], [7, 12, 4, 13, 27, 42, 14], [7, 10, 4, 13, 1, 23, 14], [32, 7, 12, 4, 13, 1, 14], [7, 13, 1, 27, 8, 3, 23], [31, 32, 7, 12, 4, 27, 23], [51, 7, 12, 4, 13, 1, 27], [36, 7, 4, 0, 27, 23], [7, 12, 4, 0, 1, 27, 23], [7, 4, 13, 27, 16, 23, 14], [47, 7, 12, 13, 27, 8, 23], [51, 7, 12, 4, 13, 27, 35], [36, 7, 4, 13, 1, 14], [7, 12, 4, 0, 1, 27], [4, 13, 1, 27, 5, 16, 23]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[33, 7, 12, 4, 13, 27, 23, 28], [49, 7, 12, 4, 13, 27, 23], [7, 12, 4, 13, 27, 40, 23], [47, 7, 12, 4, 13, 1, 23], [47, 7, 12, 4, 13, 1, 27, 23], [7, 4, 13, 27, 16, 23], [32, 7, 12, 4, 13, 27, 23], [7, 12, 4, 13, 27, 23, 28, 14], [33, 47, 7, 12, 4, 13, 23], [7, 12, 45, 4, 13, 1, 27, 23], [36, 54, 4, 13, 27, 23], [33, 7, 12, 4, 13, 27, 44, 23], [47, 7, 12, 4, 13, 23, 28], [7, 12, 4, 13, 27, 42, 23], [33, 7, 12, 45, 4, 13, 27, 23], [47, 7, 12, 4, 13, 27, 23, 28], [7, 12, 4, 0, 27, 23], [33, 7, 12, 4, 13, 27, 14], [33, 36, 7, 4, 13, 27, 23], [7, 4, 13, 1, 27, 16, 23], [47, 7, 12, 4, 13, 23, 35], [32, 7, 12, 4, 13, 1, 27, 23], [47, 7, 12, 4, 13, 27, 23, 35], [49, 33, 7, 12, 4, 13, 27, 23], [33, 47, 7, 12, 4, 13], [33, 7, 12, 4, 13, 27, 40, 23], [33, 7, 12, 4, 13, 27, 44], [33, 47, 7, 12, 4, 13, 27], [47, 7, 12, 4, 13, 44, 23], [36, 7, 4, 13, 27, 23, 14], [47, 7, 12, 4, 13, 27, 44, 23], [33, 7, 12, 4, 13, 27, 23, 14], [33, 7, 12, 45, 4, 13, 27], [47, 7, 12, 45, 4, 13, 23], [33, 36, 7, 4, 13, 27], [47, 36, 7, 4, 13, 23], [7, 10, 4, 13, 27, 23, 14], [47, 36, 7, 4, 13, 27, 23], [7, 12, 13, 27, 8, 23], [33, 47, 7, 12, 4, 13, 27, 23], [51, 47, 7, 12, 4, 13, 23], [49, 33, 7, 12, 4, 13, 27], [33, 7, 12, 4, 13, 27, 40], [51, 47, 7, 12, 4, 13, 27, 23], [7, 12, 4, 13, 27, 23, 35], [47, 7, 12, 4, 13, 23, 14], [7, 12, 4, 13, 27, 44, 23, 14], [47, 7, 12, 4, 13, 27, 23, 14], [47, 7, 12, 55, 4, 13, 23], [7, 12, 45, 4, 13, 27, 23, 14], [41, 7, 12, 4, 13, 27, 23, 14], [7, 12, 4, 13, 27, 23, 14, 29], [7, 12, 13, 1, 27, 8, 23], [7, 12, 4, 13, 1, 27, 23, 28], [47, 7, 12, 45, 4, 13, 27, 23], [7, 12, 4, 13, 38, 27, 23], [51, 7, 12, 4, 13, 27, 23], [33, 7, 12, 4, 13, 1, 27], [7, 12, 4, 13, 1, 27, 44, 23], [7, 12, 4, 13, 1, 27, 5, 23], [33, 7, 12, 56, 4, 13, 27], [7, 12, 4, 13, 1, 14], [7, 12, 4, 13, 1, 27, 14], [36, 7, 4, 13, 1, 27, 23]]
  | 1 => [[33, 7, 12, 4, 13, 1, 27, 23], [33, 7, 12, 4, 13, 27, 28], [7, 12, 4, 0, 27, 23, 14], [47, 7, 12, 55, 4, 13, 27, 23], [33, 7, 12, 56, 4, 13, 27, 23], [41, 7, 12, 4, 13, 27, 23], [7, 12, 4, 13, 1, 23, 14], [7, 12, 4, 13, 1, 27, 23, 14]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[7, 12, 45, 4, 13, 27, 23], [7, 12, 4, 13, 1, 27, 23], [7, 12, 4, 13, 27, 23, 28], [33, 7, 12, 4, 13, 27], [47, 7, 12, 4, 13, 23], [7, 12, 4, 13, 27, 23, 14], [7, 12, 4, 13, 27, 44, 23], [47, 7, 12, 4, 13, 27, 23], [36, 7, 4, 13, 27, 23], [33, 7, 12, 4, 13, 27, 23]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[7, 12, 4, 13, 27, 23]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd1_1_stT_L3
  | 4 => Sd1_1_stT_L4
  | 5 => Sd1_1_stT_L5
  | 6 => Sd1_1_stT_L6
  | 7 => Sd1_1_stT_L7
  | 8 => Sd1_1_stT_L8
  | 9 => Sd1_1_stT_L9
  | _ => fun _ => []
def Sd1_1_SS (s j : Nat) : List Nat := ((Sd1_1_stT s (j / 64)).getD (j % 64) []).map Sd1_1_wireAt
def Sd1_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w))
theorem Sd1_1_SD_eq (s j : Nat) :
    Sd1_1_SD s j = (Sd1_1_SS s j).map (fun w => (w, projBit Sd1_1_r1sG w, projBit Sd1_1_r2sG w)) := rfl
def Sd1_1_htAt (s i : Nat) : Nat := hk 0 (Sd1_1_SS s i)
def Sd1_1_BM : Nat → Nat
  | 3 => 5
  | 4 => 34
  | 5 => 100
  | 6 => 139
  | 7 => 109
  | 8 => 16
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 3]
  | _ => []
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 8, 9, 11, 13, 15, 15, 15, 17, 17, 18, 19, 19, 20, 20, 22]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 1, 1, 3, 5, 5, 5, 5, 5, 5, 5, 7, 9, 9, 11, 12, 12, 12, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 20, 20, 20, 20, 22, 23, 25, 26, 28, 28, 28, 28, 28, 29, 31, 31, 32, 33, 33, 33, 34, 34]
  | 1 => [36, 38, 38, 39, 39, 39, 40, 42, 43, 43, 47, 47, 48, 48, 49, 49, 49, 50, 52, 54, 55, 55, 56, 57, 57, 57, 59, 59, 59, 60, 61, 63, 65, 65, 66, 66]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 1, 2, 2, 2, 3, 4, 4, 4, 6, 6, 6, 6, 9, 9, 9, 10, 11, 11, 11, 11, 12, 13, 13, 13, 14, 16, 18, 20, 21, 21, 22, 22, 22, 24, 26, 27, 29, 29, 29, 30, 31, 32, 32, 33, 34, 36, 37, 37, 39, 39, 39, 40, 41, 41, 41, 41, 42, 43, 44, 47, 47, 47, 48]
  | 1 => [49, 50, 50, 50, 51, 51, 51, 51, 51, 52, 53, 55, 56, 59, 59, 59, 59, 60, 61, 62, 62, 62, 63, 63, 64, 64, 64, 64, 65, 65, 66, 67, 67, 69, 69, 69, 71, 72, 72, 74, 74, 74, 74, 74, 76, 76, 77, 78, 78, 78, 79, 79, 79, 79, 81, 84, 86, 86, 86, 86, 87, 88, 88, 88]
  | 2 => [88, 89, 89, 91, 91, 91, 91, 91, 91, 92, 92]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 0, 1, 1, 1, 2, 4, 5, 6, 6, 6, 7, 7, 8, 9, 12, 12, 12, 12, 12, 12, 12, 12, 15, 16, 19, 19, 19, 19, 20, 20, 20, 22, 23, 24, 26, 30, 31, 32, 32, 32, 32, 32, 32, 34, 34, 37, 38, 39, 40, 40, 40, 40, 40, 40, 42, 44, 45, 45, 46, 48]
  | 1 => [48, 48, 48, 48, 48, 49, 49, 51, 54, 54, 54, 54, 54, 54, 54, 54, 54, 54, 56, 57, 58, 59, 59, 59, 59, 59, 59, 59, 59, 61, 62, 64, 64, 65, 65, 65, 65, 66, 67, 67, 68, 68, 70, 71, 72]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 0, 0, 3, 3, 4, 4, 4, 4, 5, 7, 8, 8, 9, 9]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
  | 3 => Sd1_1_btT_L3
  | 4 => Sd1_1_btT_L4
  | 5 => Sd1_1_btT_L5
  | 6 => Sd1_1_btT_L6
  | 7 => Sd1_1_btT_L7
  | 8 => Sd1_1_btT_L8
  | 9 => Sd1_1_btT_L9
  | _ => fun _ => []
def Sd1_1_btAt (s b : Nat) : Nat := (Sd1_1_btT s (b / 64)).getD (b % 64) 0
def Sd1_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd1_1_htAt s) (Sd1_1_NN s) h1 4 (Sd1_1_btAt s (h1 % Sd1_1_BM s))
def Sd1_1_idx (s : Nat) (zs : List Nat) : Nat := Sd1_1_idxH s (hk 0 zs)
def Sd1_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(60259290192069890, 1), (2011059666867202, 0), (1184746634789890, 0), (2059974814520322, 0), (2077030381310976, 0), (1184471723328514, 0), (1184488919974914, 0), (55751288219030784, 1), (1712495036253186, 0), (1180344289121280, 0), (1152428069632, 0), (1152428069633, 0), (1152428069635, 0), (1180086574306304, 0), (1156710449922, 0), (1156727227138, 0), (1152411292418, 0), (1993467497600000, 0), (1180069377659904, 0), (1975875311555584, 0), (1180327109252096, 0), (1708092690584576, 0), (1689047323394, 0), (657223373570, 0), (1152411292416, 0), (1129366016, 0), (2, 0), (1, 0), (10, 0), (1672123302658, 0), (1129366017, 0), (1684974654208, 0), (1347469825, 0), (1376834049, 0), (1125175810, 0), (378050495232, 0), (1129366018, 0), (382345466624, 0), (0, 0), (1392912683776, 0), (1364247041, 0), (1671867454210, 0), (1347469827, 0), (1156710449920, 0), (1650644275968, 0), (1667824145152, 0), (4, 0), (1364247040, 0), (1393562112, 0), (1129366019, 0), (652928402176, 0), (5, 0), (1156693672704, 0), (1376834048, 0), (1410109330176, 0), (9, 0), (6, 0), (382345466626, 0), (1097984, 0), (1397211841282, 0), (1156693672706, 0), (1414408487682, 0), (8, 0), (1360056834, 0)]
  | 1 => [(58794498, 0), (1097987, 0), (25240064, 0), (1097985, 0), (57602, 0), (58794496, 0), (266496, 0), (73985, 0), (25223682, 0), (1102081, 0), (1381024258, 0), (1360056832, 0), (356573696, 0), (1347469824, 0), (3, 0), (73984, 0), (1102082, 0), (8413696, 0), (1376834051, 0), (1161880066, 0), (1157685760, 0), (57600, 0), (1364247042, 0), (8413698, 0), (893460992, 0), (7, 0), (93372930, 0), (889266688, 0), (1157685762, 0), (93372928, 0), (1158418946, 0), (73986, 0), (1364247043, 0), (1161880064, 0), (1347469826, 0), (893460994, 0), (25240066, 0), (1158418944, 0), (1102080, 0), (1069312, 0), (8451, 0), (1069314, 0), (57601, 0), (93377024, 0), (1158435328, 0), (1393562114, 0), (25223680, 0), (1052929, 0), (889266690, 0), (790785, 0), (24832, 0), (93377026, 0), (24834, 0), (1393578498, 0), (1347473920, 0), (356590080, 0), (1393578496, 0), (1343279619, 0), (790784, 0), (790786, 0), (266498, 0), (1102083, 0), (1097986, 0), (73987, 0)]
  | 2 => [(807168, 0), (1052930, 0), (790787, 0), (1052928, 0), (1052931, 0), (20736, 0), (57603, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 2 => 1
  | 3 => 5
  | 4 => 24
  | 5 => 75
  | 6 => 214
  | 7 => 209
  | 8 => 14
  | _ => 1
def Sd1_1_cpT_L2 : Nat → List Nat
  | 0 => [35906990768128]
  | _ => []
def Sd1_1_cpT_L3 : Nat → List Nat
  | 0 => [9049156419585, 27816476409860, 40838717702149, 23646574608387, 33339818311681, 51063631380487, 10347914002434, 21352251064320, 47144713715718]
  | _ => []
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [6205604364303, 11259882962954, 6165532442644, 735733940235, 5671389626378, 6013482893323, 363889033224, 392576499721, 5699698622478, 893359816716, 9163952029713, 5108076445698, 4096858718225, 7480756273167, 5994606886927, 6666522918923, 8704401014794, 3983886188561, 4313196003339, 6050199502867, 11440011149334, 11649886126097, 2823678722064, 9491248185360, 6287932129289, 427667816458, 924080865293, 1045952331782, 1220838817801, 7888408281101, 2310310068239, 4209305976843, 7080556429327, 11460327178245, 7828911816725, 7949806010379, 8773866225675, 2098574393355, 5216776224780, 8281718390794, 10553424347147, 1227377541133, 5332468695058, 7822677639178, 1584851255309, 1804404326414, 4837501894657]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [1474787082265, 1506613329954, 2445350731801, 1063757676566, 1866409312267, 1052114092042, 1751159603253, 2183325745162, 36902010895, 1311613976602, 1644947636257, 3149715275830, 457824665633, 3361161805878, 3485786767371, 3749616549951, 1604266557493, 1306232160294, 788641153062, 2310092292121, 1921970143282, 3226643726363, 11231559703, 2196179845130, 209698816027, 481232420897, 901867831337, 1684022755343, 2686172069924, 1074764644388, 3089444241441, 934785974315, 2203880325150, 2295499325487, 2978824650762, 3708647964696, 1329310793777, 2490652753963, 1926261309496, 2163199246361, 919764664362, 1707757928458, 2478105493537, 1584256909342, 2175237685306, 3192763842571, 1217848934447, 1299907412016, 1040165109790, 1596295348264, 331486199838, 1522132910094, 1793229717534, 792150343713, 3549795778585, 2592407027755, 169362259994, 2055261782026, 599196827684, 1205672804398, 1445434818570, 1625300336694, 1113147965485, 2013347840047]
  | 1 => [2341726191650, 982502735887, 52703199256, 1913021202487, 327545520157, 1052041805834, 2990730510352, 561855856650, 3244677791789, 946700681252, 3387905933355, 1073980047404, 746144268325, 1204874772514, 563619889162, 820086046730, 2736186458139, 3173221531684, 3601233870882, 3746141896742, 167094779928, 340371374111, 1908646871073, 2862997700623, 2869115289656, 2930516885519, 3273671966782, 2887978319887, 969867001866, 860240543784, 1977060491274, 2333404823562, 2679067836427, 2695149715466, 1850640957450, 2064615997497, 3737511395378, 1596006203444, 2886258655265, 3185690083338, 3453206200354, 86288039946, 1530952482866, 2467579559966, 1541643173939, 2467578576956, 3210501554191, 447987580961, 807399653415, 439840800800, 1317370855434, 2979633823789, 3573872853038, 1769122103307, 2768627040270, 661313749022, 2761783377930, 241260757020, 528782917642, 1648016556042, 2780665479229, 3241258385464, 3525553160225, 3543891705866]
  | 2 => [1241815253004, 433791893514, 1433591545866, 2151160086552, 228923211792, 1025508114466, 2115163652112, 2745715326986, 100228923417, 1070792572966, 2660312743946, 3140197154828, 2216902590478, 3703948574744, 491850235939, 2360265736251, 2704172187701, 3698817171505, 479081529378, 3246770159670]
  | _ => []
def Sd1_1_cpT_L6 : Nat → List Nat
  | 0 => [541093593124, 117750497361, 1012659912760, 877438369889, 694416048166, 220727607321, 783545401447, 115400900682, 698603012121, 24839979061, 659257426021, 1305475350575, 191510937653, 813425098838, 892360196169, 1165721403498, 1289598468134, 545312669770, 763854454814, 268750749722, 185907609655, 327262470195, 900565106753, 318757142576, 893688742005, 106360668231, 996212932686, 554067558474, 1287650279477, 582936887332, 718834368563, 433060773974, 788966998050, 135071858774, 249552502809, 768073531432, 46143307848, 331830984760, 1026875523099, 1145431982186, 410901741633, 53664874549, 527667560552, 350427611203, 467115311151, 980061651044, 1005833683010, 1268226916474, 271084683291, 338008932379, 436312342629, 755874070628, 906841620531, 962103083094, 1168139354192, 1202159157282, 377828343861, 729275826223, 1215894716483, 8644263970, 115716259887, 386785542170, 473851166804, 549739233353]
  | 1 => [1123670884421, 68882595916, 112993042468, 318877466710, 879386034291, 1212671131714, 15436021827, 187709980758, 1251751821396, 906587537441, 742750158884, 777964748851, 300056182842, 973404307523, 22731489307, 1144054874139, 359488684080, 104931721254, 819314884654, 1280511770709, 526185201700, 571512062058, 263518552106, 545615446102, 746969235530, 221151035471, 1044232929342, 1184841138223, 758173794366, 968024064121, 244004487253, 526536146986, 561763516472, 624214737005, 917352611946, 494545076326, 562980454497, 1103257272426, 1269502115896, 530404278346, 1154496331843, 282910392415, 865943093284, 1021273833537, 1177195708467, 1090417590358, 341753135155, 1128975106136, 873167257647, 476892037167, 504749031527, 838240043073, 1094182699034, 1109360902195, 870162169930, 1096737095794, 1197767262261, 187589853220, 819746570270, 1098444636266, 741769936990, 623858941985, 1276838871066, 519633305625]
  | 2 => [705612546099, 1136602710107, 566508388457, 39083900999, 295214186582, 790586327087, 210690900056, 340035371105, 540295495731, 913485660246, 915598999608, 1043932643434, 426228973631, 489797845066, 734972084331, 5540282432, 158443700297, 191808929866, 823965646888, 1234630934575, 423874920548, 928839303210, 1108454998042, 31312314437, 168234254361, 276392902694, 997301092377, 443063861350, 1208360763439, 906030022744, 1116411985993, 414817910831, 801413464117, 1183908626557, 159393251412, 197009145903, 240227975204, 398941028410, 733821337640, 220536504410, 382142906457, 901633081437, 989430546554, 992292110422, 238149763141, 1223392624691, 322681896987, 761040994391, 786012897338, 849401544742, 1058798174283, 1108299743278, 172453331002, 1161177858095, 101273567309, 698579222614, 536051515463, 1117438672967, 155315208230, 908929531950, 913657626715, 244447051850, 723281772656, 984693080139]
  | 3 => [48723329060, 488290320477, 1051189903483, 471820075105, 114501812291, 316036546609, 498057019443, 598133440548, 1232005759049, 171170201687, 703854084206, 907712462967, 101508251690, 120148918354, 512238813270, 889182421063, 21259812922, 53526462498, 196942233681, 465937170483, 1073224810566, 436288880698, 629495103541, 282043154510, 459677761562, 7805534273, 52942405706, 493648936998, 626348720208, 753128374310, 97155809347, 299388305486, 565461385241, 49477124169, 320255623264, 602352517194, 403779682385, 1134984167548, 11319836738, 36717527110, 330729848879, 451053748299, 1142935584804, 796217638959, 18187485211, 107202478160, 585711222874, 798441537614, 1158723010645, 1201564287050, 807363412081, 947047956560, 1302374580295, 155751153742, 1122839035929, 120053825582, 529410031641, 601122930713, 512763101231, 212951957584, 219270152281, 798993612858, 265345237085, 333522403381]
  | 4 => [645492965459, 135189823550, 387391225894, 858539950158, 121467371603, 1147154661450, 1220482367556, 122215727189, 1214984290330, 26967474244, 795563851882, 365382598742, 662882287652, 981468512362, 1008472096839, 1191569260572, 843104321561, 533629108282, 1211487617123, 391154630703, 728913870901, 966003654692, 1135955017784, 1179257208883, 42689691673, 375277748262, 547455565910, 891157676059, 999780188190, 54699950155, 804236820578, 342516301849, 817940725874, 981357297713, 1296040919118, 369066377262, 803892559905, 223479464027, 249498501166, 1181977346104, 1266951127096, 547948593203, 677500223582, 77610287181, 406731161698, 597992079407, 615930396723, 1294616232051, 78351237145, 249527140377, 391145652323, 970222731338, 1219115221104, 806840172590, 879700082804, 1003999264808, 1159738753075, 53639512117, 976655876202, 1071215935514, 604018180147, 985576374368, 500840333342, 488575533142]
  | 5 => [644490657903, 1260076400667, 446940184624, 113824825408, 304952705057, 1267220676714, 611676913772, 905112256630, 884549287963, 1029122555955, 174798536750, 438879977528, 1049029181514, 73492529179, 241905762396, 646084952111, 505059409960, 226026848336, 279730454622, 983046094923, 1030478037045, 1197148995637, 733086482495, 1177901006922, 596675067960, 1262874787914, 170393927747, 602329972808, 1101603864627, 749352452163, 1081585696834, 570802831450, 852036681803, 1123262464079, 383247843353, 458396794905, 568975884362, 628102004846, 1018707640395, 522674241592, 848735633433, 378142392392, 30480465945, 187360215093, 262509166645, 652848005173, 784527261722, 796873457771, 637715611675, 775666794547, 1243436351580, 1185021821023, 86755180623, 834939453550, 561756045363, 760103305287, 1311508922454, 647973896228, 66142011417, 427249696861, 457321218121, 693300756586, 723045122094, 1274687914090]
  | 6 => [512368312371, 534936289310, 832535003243, 417900593188, 948891811950, 970495426611, 339048661025, 121500860500, 383067881570, 443672625177, 569500172344, 215327178823, 60851355699, 127901368356, 191926894647, 1124347805804, 86190784590, 1149602496590, 499947339855, 581223252051, 690232098902, 1173295464519, 422119669834, 520442806328, 541702160432, 910437056632, 479334170649, 594373640291, 650510073881, 941195329607, 393635627064, 573928374379, 666579828763, 955639332927, 283446542389, 454622445621, 855673012339, 1119176360045, 450117500981, 267390156856, 1212764979251, 1221773033539, 962161934378]
  | _ => []
def Sd1_1_cpT_L7 : Nat → List Nat
  | 0 => [327099220098, 1234415517764, 113786486907, 795107655809, 1104391766118, 130368667718, 733555064917, 1150173904966, 728795381806, 1332023984186, 517768675399, 352742932507, 556881281051, 1019239399558, 107271946325, 1133259784250, 198281855079, 800994033778, 950197878907, 511572312142, 868352589935, 1191398015055, 554665312323, 891420672085, 1149928996949, 914830000207, 1012422148164, 1274171097158, 576543129726, 33097842715, 62770380870, 356198776927, 951164797013, 265137553446, 304313139246, 545054523508, 1194888134767, 604680552527, 612380246095, 1271776149599, 1212760981589, 164643209339, 754881003547, 1305635389566, 372570325098, 1129458237554, 128056688719, 574164238404, 21847605372, 397512146990, 572188590203, 774605439092, 834106687621, 330170426, 94691524679, 986882506886, 1049721241627, 1225326264366, 1304428085361, 69733843047, 988904947807, 85005303934, 300618940443, 76003409966]
  | 1 => [941177176102, 1123540402244, 1344309297190, 71806025798, 791766695982, 429417037947, 706040954926, 820212596850, 520080719998, 732029845572, 1172155465799, 1279688704102, 267704926287, 444994617467, 581538545795, 1075841204309, 69740265598, 495386099815, 927626100862, 181603401807, 714377265275, 1201408639055, 189303095375, 496159490143, 1308418572367, 701094232137, 378665041966, 396596150388, 780357533766, 714254450734, 1289835511854, 337985732676, 348083060831, 914716098682, 1336409129088, 255702728810, 1015136649321, 565827797087, 745531113540, 60775923738, 88830705743, 564796194843, 1325405831247, 100686037019, 1069814775934, 146759090278, 866012758130, 70530498611, 349620076676, 88252809294, 538784825460, 1215747522674, 1333166669930, 1054364336250, 1177364398126, 1254669418575, 41671589915, 563407290395, 1054671896614, 1270153609274, 1173167013958, 248462377031, 73082339423, 342614605909]
  | 2 => [431606857852, 651809521734, 777796321402, 885341421647, 1190643105922, 1282818900091, 739123658866, 480309674087, 666509639760, 887719788612, 3933012094, 277715550287, 216169185360, 281545474151, 1134742470779, 395516706939, 1074055020624, 574997921863, 1088058622037, 211381715072, 665801785390, 993067133, 1243269955708, 249841909845, 1288437563419, 1077461778565, 862180147334, 416876527654, 815871688755, 878771896434, 1133233831994, 12782141467, 954715275392, 401712742479, 905918742623, 1126121406543, 131682664550, 602203881586, 831592267855, 1107226460276, 5638979669, 453921079401, 1102204764238, 1035121786993, 1216243695696, 1227706859605, 417626325118, 234093543492, 959150030964, 1046352625749, 929428078643, 168197357670, 824893636739, 951138844757, 1020045754446, 1146871873563, 44569723002, 313095356483, 1064374960250, 86017114180, 205112803444, 151920771143, 471082336302, 878558314610]
  | 3 => [931695755342, 1308084994116, 1136626630779, 1344644186241, 54471360539, 1312105365550, 105294069840, 131000369258, 227186966631, 894303731841, 75911790697, 482841591903, 703044255823, 1062385352774, 1188372152442, 808151285787, 339970949251, 400007233594, 1043432800283, 863621152901, 992603471957, 679127613518, 726724837402, 225129660489, 1123712172158, 59048984603, 393396944922, 888782520434, 1279662751846, 747085758490, 1208464310378, 295489896475, 285026680859, 460631703598, 15649603669, 176626728987, 311713202222, 748307742842, 1293084983425, 217912246357, 961034190964, 1128696512591, 1226772709403, 1237717483605, 312931975274, 564020117626, 972462096411, 737277968440, 218100465769, 611053011075, 895063162983, 1136512925723, 459524276297, 881023647790, 1012779712626, 1035996758140, 173333020698, 1337933037647, 63031607354, 136967094328, 418439299175, 657397841988, 127296077850, 139646795861]
  | 4 => [572473475123, 643852795972, 864055459925, 1240848531583, 214483992654, 291486171262, 383477547087, 1103745253434, 1198106607711, 759338565703, 1053158015054, 1099482792062, 394241179706, 694558589050, 143409741950, 982930489471, 546436153446, 250442088572, 791858118702, 760002248799, 558087536743, 743050182683, 109391183940, 283005157414, 908314738768, 921650266197, 1289707716693, 657987469436, 69812289638, 939614273640, 281519521895, 308179566630, 786542100585, 1113620086863, 14887092337, 205003423823, 800589873230, 914855886927, 38891552872, 1188763795587, 638465671273, 1049996099642, 1078973038672, 877565575195, 43789058115, 518966149234, 642921332782, 1274694008956, 336261414983, 997860704380, 1081058263172, 345807913083, 566010577018, 724753973343, 1238328082478, 317155442815, 858257358933, 1137658822767, 73042231354, 209460527206, 370011799610, 274413518943, 313561055310, 800176144508]
  | 5 => [313526124595, 348545810478, 1132299354207, 1143941693574, 1204101120027, 231974240341, 370324602947, 867901112405, 437915091024, 1212231778350, 1250174173286, 59237400703, 319973031963, 561772953678, 1087231492191, 624997433390, 1000514977862, 289838661712, 538844987419, 991662833786, 1274631290965, 197039423546, 701245423742, 921448087610, 188229615722, 568098160743, 1075867091029, 189926998095, 170215473268, 390418137202, 865380532251, 19559678066, 1274488029279, 645779161167, 246282846266, 301676822623, 497272619114, 1140163215430, 116278231067, 532695482436, 698866532420, 1196425019494, 14944436309, 519150436420, 739353100373, 1061072928891, 1338346111003, 89781633102, 709222203487, 863595200582, 190217977929, 493471334522, 692095352935, 1196301353065, 845896810574, 1220541350012, 1248242696260, 219471151206, 163538403423, 516753522761, 690561089562, 535801626689, 43456725019, 1165005357141]
  | 6 => [103620214810, 252030943335, 976586408058, 1294537982066, 1279891800159, 1335820943476, 527897460838, 777822208122, 851410878559, 222702010447, 491868717102, 1337907085391, 933733400614, 222053466150, 343468343398, 847674343504, 1067877007462, 1201334321217, 317878894706, 462688026692, 1093053972608, 274278514768, 1045706178606, 1051749711951, 1120920666139, 12347572292, 199227736177, 249108365441, 670304370792, 698555760742, 870233407556, 1157886443547, 1182626742299]
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [5609827139622, 10106883276826, 4224863371302, 15609096634394, 1779193282586, 13394194464806, 16115630538790, 728706973734, 7402352410650, 291998859291, 3989762801690, 7918650851355, 13486422753306, 4312356880411, 5166708097051, 15313232527398, 16555852628006, 18599869218854, 19129561317402, 679412760602, 17572496212046, 579262480422, 16556239683622, 19523505225766, 2579807928358, 19748574593062]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 2 => Sd1_1_cpT_L2
  | 3 => Sd1_1_cpT_L3
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd1_1_cbT_L3 : Nat → List Nat
  | 0 => [0, 0, 2, 3, 6, 9]
  | _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 3, 4, 6, 9, 11, 12, 14, 15, 17, 18, 22, 24, 25, 25, 30, 30, 30, 34, 37, 41, 44, 46, 47]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 3, 5, 7, 7, 8, 9, 9, 12, 16, 17, 18, 20, 22, 24, 29, 31, 36, 38, 40, 40, 43, 46, 48, 49, 50, 50, 51, 53, 55, 56, 58, 59, 60, 62, 65, 66, 67, 68, 71, 72, 73, 75, 75, 76, 78, 84, 89, 91, 92, 93, 93, 98, 101, 103, 105, 108, 111, 113, 113, 117, 119, 121]
  | 1 => [122, 128, 129, 131, 132, 136, 138, 140, 142, 144, 146, 148]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 2, 3, 4, 5, 5, 7, 8, 9, 12, 17, 19, 20, 23, 24, 25, 27, 29, 29, 29, 31, 33, 36, 40, 41, 42, 43, 45, 46, 46, 46, 48, 50, 55, 55, 56, 59, 65, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 84, 84, 85, 86, 86, 89, 90, 92, 93, 94, 98, 99]
  | 1 => [103, 104, 105, 107, 109, 109, 109, 110, 112, 112, 113, 113, 117, 118, 121, 123, 124, 125, 127, 127, 130, 131, 134, 134, 140, 143, 148, 150, 151, 152, 155, 157, 159, 162, 166, 166, 167, 172, 174, 174, 180, 182, 184, 186, 189, 192, 195, 196, 201, 204, 205, 208, 213, 214, 215, 216, 217, 222, 225, 228, 228, 230, 235, 236]
  | 2 => [242, 245, 247, 250, 251, 254, 257, 257, 260, 263, 265, 267, 272, 273, 275, 280, 285, 287, 291, 293, 296, 296, 297, 299, 304, 306, 309, 313, 316, 318, 318, 318, 319, 322, 323, 326, 327, 328, 330, 333, 335, 336, 336, 337, 341, 342, 344, 344, 346, 346, 349, 351, 354, 359, 361, 362, 365, 368, 369, 371, 371, 372, 374, 377]
  | 3 => [378, 384, 387, 388, 390, 391, 395, 396, 396, 396, 400, 402, 404, 406, 410, 413, 414, 418, 422, 423, 426, 427, 427]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 5, 8, 10, 11, 14, 16, 19, 20, 20, 21, 22, 22, 23, 25, 28, 29, 33, 37, 38, 40, 41, 44, 44, 46, 48, 53, 59, 60, 61, 62, 62, 63, 67, 67, 69, 72, 76, 76, 80, 81, 83, 86, 89, 90, 93, 93, 95, 99, 99, 99, 101, 103, 104, 106, 107, 108, 109, 111, 113, 113, 117, 120]
  | 1 => [124, 125, 126, 134, 135, 138, 139, 140, 143, 145, 146, 147, 149, 151, 151, 153, 154, 155, 159, 161, 164, 164, 168, 169, 171, 174, 175, 178, 179, 184, 187, 187, 189, 192, 194, 194, 194, 195, 195, 196, 198, 200, 202, 207, 208, 211, 213, 215, 217, 221, 221, 223, 224, 226, 231, 231, 236, 239, 240, 244, 244, 245, 248, 250]
  | 2 => [250, 254, 255, 260, 261, 265, 266, 268, 268, 270, 272, 272, 273, 275, 276, 278, 283, 284, 286, 290, 293, 293, 294, 296, 299, 299, 300, 301, 304, 307, 311, 314, 317, 320, 325, 328, 331, 331, 335, 337, 337, 339, 339, 341, 341, 344, 347, 348, 348, 351, 353, 354, 354, 358, 361, 362, 367, 370, 372, 374, 374, 375, 377, 378]
  | 3 => [378, 378, 381, 382, 382, 384, 388, 389, 390, 393, 396, 397, 402, 405, 407, 409, 413, 417]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 2, 4, 7, 9, 13, 15, 16, 19, 21, 21, 22, 22, 24, 26]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
  | 2 => Sd1_1_cbT_L2
  | 3 => Sd1_1_cbT_L3
  | 4 => Sd1_1_cbT_L4
  | 5 => Sd1_1_cbT_L5
  | 6 => Sd1_1_cbT_L6
  | 7 => Sd1_1_cbT_L7
  | 8 => Sd1_1_cbT_L8
  | _ => fun _ => []
def Sd1_1_cbAt (s b : Nat) : Nat := (Sd1_1_cbT s (b / 64)).getD (b % 64) 0
def Sd1_1_cpAt (s i : Nat) : Nat := (Sd1_1_cpT s (i / 64)).getD (i % 64) 0
def Sd1_1_cvAt (k : Nat) : Nat :=
  let e := (Sd1_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd1_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d9_1 roots_d9_1 8 s ws hint
  | 1 => checkCutEntry dom_d5_1 roots_d5_1 7 s ws hint
  | 2 => checkCutEntry dom_d17_17 roots_d17_17 8 s ws hint
  | 3 => checkCutEntry dom_d3_1 roots_d3_1 7 s ws hint
  | 4 => checkCutEntry dom_d7_3 roots_d7_3 5 s ws hint
  | 5 => checkCutEntry dom_d5_5 roots_d5_5 6 s ws hint
  | 6 => checkCutEntry dom_d15_9 roots_d15_9 4 s ws hint
  | 7 => checkCutEntry dom_d7_5 roots_d7_5 5 s ws hint
  | 8 => checkCutEntry dom_d15_7 roots_d15_7 4 s ws hint
  | 9 => checkCutEntry dom_d15_11 roots_d15_11 4 s ws hint
  | 10 => checkCutEntry dom_d15_13 roots_d15_13 4 s ws hint
  | _ => false
def Sd1_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd1_1_cpAt s) (fun k => Sd1_1_checkCutByIdx s ws (Sd1_1_cvAt k)) (h1 / Sd1_1_CM s) 12
    (Sd1_1_cbAt s (h1 % Sd1_1_CM s)) (Sd1_1_cbAt s (h1 % Sd1_1_CM s + 1))
def Sd1_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd1_1_cutHitH s (hk 0 ws) ws
theorem Sd1_1_cutHitH_sound {u ys} (h : Sd1_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := by
  unfold Sd1_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd1_1_checkCutByIdx u ys (Sd1_1_cvAt k) = true := hk1
  unfold Sd1_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_9 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_13 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := []
theorem Sd1_1_symsG_ok : Sd1_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_1 == dom_d1_1) && (applyMoves ms Sd1_1_goalM == Sd1_1_goalM)) = true := by decide +kernel
def Sd1_1_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (868082074056920076 * 18446744073709551616 + 868082074056920076), 2)]
set_option maxRecDepth 100000 in
def Sd1_1_xsG : List Nat := [(9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574427654092267680 * 18446744073709551616 + 11574427654092267680)]
def Sd1_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_1_symsG cz (hk 0 cz)
def Sd1_1_oriC (zs : List Nat) : List Nat := capply dom_d1_1 Sd1_1_goalM (csel (ckeys Sd1_1_xsG Sd1_1_goalM zs) Sd1_1_netG) zs
def Sd1_1_ori (zs : List Nat) : List Nat := Sd1_1_oriP (Sd1_1_oriC zs)
theorem Sd1_1_ori_ok {u ys} (h : RunD dom_d1_1 Sd1_1_goalM u ys) : RunD dom_d1_1 Sd1_1_goalM u (Sd1_1_ori ys) :=
  pickMin_runD 0 (Sd1_1_oriC ys) (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h) Sd1_1_symsG (Sd1_1_oriC ys) (hk 0 (Sd1_1_oriC ys)) Sd1_1_symsG_ok (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h)
def Sd1_1_Z (s : Nat) := bar dom_d1_1 Sd1_1_goalM Sd1_1_pairsG Sd1_1_r1sG Sd1_1_r2sG Sd1_1_mpG Sd1_1_SD Sd1_1_SS Sd1_1_NN Sd1_1_htAt Sd1_1_idxH Sd1_1_ori 0 Sd1_1_pool6G Sd1_1_cutHitH s
theorem Sd1_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 0 i = true := by omega
theorem Sd1_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 1 i = true := by omega
theorem Sd1_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 3 → Sd1_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 3) 3 0 = true)
theorem Sd1_1_z4_0 : span (Sd1_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_1_z4_1 : span (Sd1_1_Z 4) 4 4 = true := by decide +kernel
theorem Sd1_1_z4_2 : span (Sd1_1_Z 4) 4 8 = true := by decide +kernel
theorem Sd1_1_z4_3 : span (Sd1_1_Z 4) 4 12 = true := by decide +kernel
theorem Sd1_1_z4_4 : span (Sd1_1_Z 4) 4 16 = true := by decide +kernel
theorem Sd1_1_z4_5 : span (Sd1_1_Z 4) 2 20 = true := by decide +kernel
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 22 → Sd1_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_1_z4_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_1_z4_1 i (by omega) (by omega) else span_ok Sd1_1_z4_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_1_z4_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_1_z4_4 i (by omega) (by omega) else span_ok Sd1_1_z4_5 i (by omega) (by omega))))
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_1_z5_5 : span (Sd1_1_Z 5) 4 20 = true := by decide +kernel
theorem Sd1_1_z5_6 : span (Sd1_1_Z 5) 4 24 = true := by decide +kernel
theorem Sd1_1_z5_7 : span (Sd1_1_Z 5) 4 28 = true := by decide +kernel
theorem Sd1_1_z5_8 : span (Sd1_1_Z 5) 4 32 = true := by decide +kernel
theorem Sd1_1_z5_9 : span (Sd1_1_Z 5) 4 36 = true := by decide +kernel
theorem Sd1_1_z5_10 : span (Sd1_1_Z 5) 4 40 = true := by decide +kernel
theorem Sd1_1_z5_11 : span (Sd1_1_Z 5) 4 44 = true := by decide +kernel
theorem Sd1_1_z5_12 : span (Sd1_1_Z 5) 4 48 = true := by decide +kernel
theorem Sd1_1_z5_13 : span (Sd1_1_Z 5) 4 52 = true := by decide +kernel
theorem Sd1_1_z5_14 : span (Sd1_1_Z 5) 4 56 = true := by decide +kernel
theorem Sd1_1_z5_15 : span (Sd1_1_Z 5) 4 60 = true := by decide +kernel
theorem Sd1_1_z5_16 : span (Sd1_1_Z 5) 2 64 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 66 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 32 then (if h1 : i < 16 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else span_ok Sd1_1_z5_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z5_2 i (by omega) (by omega) else span_ok Sd1_1_z5_3 i (by omega) (by omega))) else (if h2 : i < 24 then (if h3 : i < 20 then span_ok Sd1_1_z5_4 i (by omega) (by omega) else span_ok Sd1_1_z5_5 i (by omega) (by omega)) else (if h3 : i < 28 then span_ok Sd1_1_z5_6 i (by omega) (by omega) else span_ok Sd1_1_z5_7 i (by omega) (by omega)))) else (if h1 : i < 48 then (if h2 : i < 40 then (if h3 : i < 36 then span_ok Sd1_1_z5_8 i (by omega) (by omega) else span_ok Sd1_1_z5_9 i (by omega) (by omega)) else (if h3 : i < 44 then span_ok Sd1_1_z5_10 i (by omega) (by omega) else span_ok Sd1_1_z5_11 i (by omega) (by omega))) else (if h2 : i < 56 then (if h3 : i < 52 then span_ok Sd1_1_z5_12 i (by omega) (by omega) else span_ok Sd1_1_z5_13 i (by omega) (by omega)) else (if h3 : i < 60 then span_ok Sd1_1_z5_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_1_z5_15 i (by omega) (by omega) else span_ok Sd1_1_z5_16 i (by omega) (by omega))))))
theorem Sd1_1_z6_0 : span (Sd1_1_Z 6) 4 0 = true := by decide +kernel
theorem Sd1_1_z6_1 : span (Sd1_1_Z 6) 4 4 = true := by decide +kernel
theorem Sd1_1_z6_2 : span (Sd1_1_Z 6) 4 8 = true := by decide +kernel
theorem Sd1_1_z6_3 : span (Sd1_1_Z 6) 4 12 = true := by decide +kernel
theorem Sd1_1_z6_4 : span (Sd1_1_Z 6) 4 16 = true := by decide +kernel
theorem Sd1_1_z6_5 : span (Sd1_1_Z 6) 4 20 = true := by decide +kernel
theorem Sd1_1_z6_6 : span (Sd1_1_Z 6) 4 24 = true := by decide +kernel
theorem Sd1_1_z6_7 : span (Sd1_1_Z 6) 4 28 = true := by decide +kernel
theorem Sd1_1_z6_8 : span (Sd1_1_Z 6) 4 32 = true := by decide +kernel
theorem Sd1_1_z6_9 : span (Sd1_1_Z 6) 4 36 = true := by decide +kernel
theorem Sd1_1_z6_10 : span (Sd1_1_Z 6) 4 40 = true := by decide +kernel
theorem Sd1_1_z6_11 : span (Sd1_1_Z 6) 4 44 = true := by decide +kernel
theorem Sd1_1_z6_12 : span (Sd1_1_Z 6) 4 48 = true := by decide +kernel
theorem Sd1_1_z6_13 : span (Sd1_1_Z 6) 4 52 = true := by decide +kernel
theorem Sd1_1_z6_14 : span (Sd1_1_Z 6) 4 56 = true := by decide +kernel
theorem Sd1_1_z6_15 : span (Sd1_1_Z 6) 4 60 = true := by decide +kernel
theorem Sd1_1_z6_16 : span (Sd1_1_Z 6) 4 64 = true := by decide +kernel
theorem Sd1_1_z6_17 : span (Sd1_1_Z 6) 4 68 = true := by decide +kernel
theorem Sd1_1_z6_18 : span (Sd1_1_Z 6) 4 72 = true := by decide +kernel
theorem Sd1_1_z6_19 : span (Sd1_1_Z 6) 4 76 = true := by decide +kernel
theorem Sd1_1_z6_20 : span (Sd1_1_Z 6) 4 80 = true := by decide +kernel
theorem Sd1_1_z6_21 : span (Sd1_1_Z 6) 4 84 = true := by decide +kernel
theorem Sd1_1_z6_22 : span (Sd1_1_Z 6) 4 88 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 92 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 44 then (if h1 : i < 20 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else span_ok Sd1_1_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z6_2 i (by omega) (by omega) else (if h4 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else span_ok Sd1_1_z6_4 i (by omega) (by omega)))) else (if h2 : i < 32 then (if h3 : i < 24 then span_ok Sd1_1_z6_5 i (by omega) (by omega) else (if h4 : i < 28 then span_ok Sd1_1_z6_6 i (by omega) (by omega) else span_ok Sd1_1_z6_7 i (by omega) (by omega))) else (if h3 : i < 36 then span_ok Sd1_1_z6_8 i (by omega) (by omega) else (if h4 : i < 40 then span_ok Sd1_1_z6_9 i (by omega) (by omega) else span_ok Sd1_1_z6_10 i (by omega) (by omega))))) else (if h1 : i < 68 then (if h2 : i < 56 then (if h3 : i < 48 then span_ok Sd1_1_z6_11 i (by omega) (by omega) else (if h4 : i < 52 then span_ok Sd1_1_z6_12 i (by omega) (by omega) else span_ok Sd1_1_z6_13 i (by omega) (by omega))) else (if h3 : i < 60 then span_ok Sd1_1_z6_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_1_z6_15 i (by omega) (by omega) else span_ok Sd1_1_z6_16 i (by omega) (by omega)))) else (if h2 : i < 80 then (if h3 : i < 72 then span_ok Sd1_1_z6_17 i (by omega) (by omega) else (if h4 : i < 76 then span_ok Sd1_1_z6_18 i (by omega) (by omega) else span_ok Sd1_1_z6_19 i (by omega) (by omega))) else (if h3 : i < 84 then span_ok Sd1_1_z6_20 i (by omega) (by omega) else (if h4 : i < 88 then span_ok Sd1_1_z6_21 i (by omega) (by omega) else span_ok Sd1_1_z6_22 i (by omega) (by omega))))))
theorem Sd1_1_z7_0 : span (Sd1_1_Z 7) 4 0 = true := by decide +kernel
theorem Sd1_1_z7_1 : span (Sd1_1_Z 7) 4 4 = true := by decide +kernel
theorem Sd1_1_z7_2 : span (Sd1_1_Z 7) 4 8 = true := by decide +kernel
theorem Sd1_1_z7_3 : span (Sd1_1_Z 7) 4 12 = true := by decide +kernel
theorem Sd1_1_z7_4 : span (Sd1_1_Z 7) 4 16 = true := by decide +kernel
theorem Sd1_1_z7_5 : span (Sd1_1_Z 7) 4 20 = true := by decide +kernel
theorem Sd1_1_z7_6 : span (Sd1_1_Z 7) 4 24 = true := by decide +kernel
theorem Sd1_1_z7_7 : span (Sd1_1_Z 7) 4 28 = true := by decide +kernel
theorem Sd1_1_z7_8 : span (Sd1_1_Z 7) 4 32 = true := by decide +kernel
theorem Sd1_1_z7_9 : span (Sd1_1_Z 7) 4 36 = true := by decide +kernel
theorem Sd1_1_z7_10 : span (Sd1_1_Z 7) 4 40 = true := by decide +kernel
theorem Sd1_1_z7_11 : span (Sd1_1_Z 7) 4 44 = true := by decide +kernel
theorem Sd1_1_z7_12 : span (Sd1_1_Z 7) 4 48 = true := by decide +kernel
theorem Sd1_1_z7_13 : span (Sd1_1_Z 7) 4 52 = true := by decide +kernel
theorem Sd1_1_z7_14 : span (Sd1_1_Z 7) 4 56 = true := by decide +kernel
theorem Sd1_1_z7_15 : span (Sd1_1_Z 7) 4 60 = true := by decide +kernel
theorem Sd1_1_z7_16 : span (Sd1_1_Z 7) 4 64 = true := by decide +kernel
theorem Sd1_1_z7_17 : span (Sd1_1_Z 7) 4 68 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 72 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 36 then (if h1 : i < 16 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else span_ok Sd1_1_z7_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z7_2 i (by omega) (by omega) else span_ok Sd1_1_z7_3 i (by omega) (by omega))) else (if h2 : i < 24 then (if h3 : i < 20 then span_ok Sd1_1_z7_4 i (by omega) (by omega) else span_ok Sd1_1_z7_5 i (by omega) (by omega)) else (if h3 : i < 28 then span_ok Sd1_1_z7_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else span_ok Sd1_1_z7_8 i (by omega) (by omega))))) else (if h1 : i < 52 then (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_1_z7_9 i (by omega) (by omega) else span_ok Sd1_1_z7_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_1_z7_11 i (by omega) (by omega) else span_ok Sd1_1_z7_12 i (by omega) (by omega))) else (if h2 : i < 60 then (if h3 : i < 56 then span_ok Sd1_1_z7_13 i (by omega) (by omega) else span_ok Sd1_1_z7_14 i (by omega) (by omega)) else (if h3 : i < 64 then span_ok Sd1_1_z7_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok Sd1_1_z7_16 i (by omega) (by omega) else span_ok Sd1_1_z7_17 i (by omega) (by omega))))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 2 8 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 10 → Sd1_1_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z8_0 i (by omega) (by omega) else (if h1 : i < 8 then span_ok Sd1_1_z8_1 i (by omega) (by omega) else span_ok Sd1_1_z8_2 i (by omega) (by omega)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_z9 : ∀ i, 0 ≤ i → i < 1 → Sd1_1_Z 9 i = true :=
  span_ok (by decide +kernel : span (Sd1_1_Z 9) 1 0 = true)
theorem Sd1_1_checked (s : Nat) (hs : s ≤ 9) : ∀ i < Sd1_1_NN s, Sd1_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd1_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z6 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z7 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z8 i (Nat.zero_le i) hi
  · exact fun i hi => Sd1_1_z9 i (Nat.zero_le i) hi
def Sd1_1_RootG (s : Nat) : Bool :=
  scr dom_d1_1 Sd1_1_goalM s Sd1_1_pool6G Sd1_1_xsM || Sd1_1_cutHit s (Sd1_1_ori Sd1_1_xsM) || found Sd1_1_SS Sd1_1_NN Sd1_1_idx s (Sd1_1_ori Sd1_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd1_1_rootChecked : span Sd1_1_RootG 5 5 = true := by decide +kernel
theorem Sd1_1_proper_failG : ∀ zs ∈ Sd1_1_xsM.sublists, zs ≠ Sd1_1_xsM → unorientedCov Sd1_1_pairsG zs = false := by decide +kernel
theorem Sd1_1_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_d1_1 Sd1_1_goalM s Sd1_1_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok Sd1_1_rootChecked s hmin (by omega)
  unfold Sd1_1_RootG at hr
  rw [scr_no Sd1_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd1_1_cutHit_sound hcut (Sd1_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd1_1_SD_eq (by decide +kernel) Sd1_1_ori_ok Sd1_1_cutHitH_sound Sd1_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd1_1_ori_ok h))
theorem Sd1_1_noCircuit : Lower dom_d1_1 roots_d1_1 goalT 10 :=
  noCircuit_gen (cap := 9) (pairs := Sd1_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd1_1_proper_failG Sd1_1_noRunFull
theorem low_d1_1 : Lower dom_d1_1 roots_d1_1 goalT 10 := Sd1_1_noCircuit

def dom_127 : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
set_option maxRecDepth 100000 in
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_127 : Lower dom_127 roots_127 goalT 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 82, 83)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_103228__k11_aux

theorem PEqualNP.Outside.V_meta_103228__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792075246420073570631680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920928792075246420073570631680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_103228__k11_aux.upper, PEqualNP.Outside.V_meta_103228__k11_aux.lower⟩
