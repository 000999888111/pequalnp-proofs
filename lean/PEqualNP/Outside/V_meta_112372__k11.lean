import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112372__k11_aux

def tabT : ℕ := 0xfcf8cc00f0000000 * 2 ^ 64 + 0xc000000000000000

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
theorem Sd15_15_noCircuit : Lower dom_d15_15 roots_d15_15 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd15_15_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd15_15_proper_failG Sd15_15_noRunFull
theorem low_d15_15 : Lower dom_d15_15 roots_d15_15 goalT 4 := Sd15_15_noCircuit

def dom_d39_39 : Nat := (9259542121117908992 * 18446744073709551616 + 9259542121117908992)
set_option maxRecDepth 100000 in
def roots_d39_39 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d39_39 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d39_39 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d39_39 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d39_39 : Lower dom_d39_39 roots_d39_39 goalT 4 :=
  lower_iso isoMv_d39_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d39_39

def dom_d7_7 : Nat := (9259542123273814144 * 18446744073709551616 + 9259542123273814144)
set_option maxRecDepth 100000 in
def roots_d7_7 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd7_7_pairsG : List (Nat × Nat) := [(31, 63), (31, 95), (47, 63), (47, 111), (55, 63), (55, 119), (79, 95), (79, 111), (87, 95), (87, 119), (103, 111), (103, 119)]
set_option maxRecDepth 100000 in
def Sd7_7_r1sG : List Nat := [31, 31, 47, 47, 55, 55, 79, 79, 87, 87, 103, 103]
set_option maxRecDepth 100000 in
def Sd7_7_r2sG : List Nat := [63, 95, 63, 111, 63, 119, 95, 111, 95, 119, 111, 119]
def Sd7_7_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd7_7_pool6G : List Nat := []
def Sd7_7_xsM : List Nat := roots_d7_7.map (· &&& dom_d7_7)
def Sd7_7_goalM : Nat := goalT &&& dom_d7_7
def Sd7_7_NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 1
  | _ => 0
def Sd7_7_dictT : Nat → List Nat
  | 0 => [(9223512776490647552 * 18446744073709551616 + 9223512776490647552), (9259400833873739776 * 18446744073709551616 + 9259400833873739776), (9259400836029612032 * 18446744073709551616 + 0), (9259542121117908992 * 18446744073709551616 + 0), (141287244202112 * 18446744073709551616 + 141287244202112), (36029346783166592 * 18446744073709551616 + 36029346783166592), (9259542121117908992 * 18446744073709551616 + 9259542121117908992), (9259542123273814144 * 18446744073709551616 + 0), (9223372036854775808 * 18446744073709551616 + 9223372036854775808), (9259400836029612032 * 18446744073709551616 + 9259400836029612032), (2155905152 * 18446744073709551616 + 9259542123273814144)]
  | _ => []
def Sd7_7_wireAt (i : Nat) : Nat := (Sd7_7_dictT (i / 64)).getD (i % 64) 0
def Sd7_7_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd7_7_stT_L4 : Nat → List (List Nat)
  | 0 => [[4, 5, 6, 7], [8, 0, 9, 6, 7], [0, 2, 9, 3, 6], [10, 0, 9, 6, 7]]
  | _ => []
def Sd7_7_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 9, 3, 6, 7], [5, 9, 6, 7], [0, 9, 6, 7]]
  | _ => []
def Sd7_7_stT_L6 : Nat → List (List Nat)
  | 0 => [[0, 9, 6, 7]]
  | _ => []
def Sd7_7_stT : Nat → Nat → List (List Nat)
  | 3 => Sd7_7_stT_L3
  | 4 => Sd7_7_stT_L4
  | 5 => Sd7_7_stT_L5
  | 6 => Sd7_7_stT_L6
  | _ => fun _ => []
def Sd7_7_SS (s j : Nat) : List Nat := ((Sd7_7_stT s (j / 64)).getD (j % 64) []).map Sd7_7_wireAt
def Sd7_7_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd7_7_SS s j).map (fun w => (w, projBit Sd7_7_r1sG w, projBit Sd7_7_r2sG w))
theorem Sd7_7_SD_eq (s j : Nat) :
    Sd7_7_SD s j = (Sd7_7_SS s j).map (fun w => (w, projBit Sd7_7_r1sG w, projBit Sd7_7_r2sG w)) := rfl
def Sd7_7_htAt (s i : Nat) : Nat := hk 0 (Sd7_7_SS s i)
def Sd7_7_BM : Nat → Nat
  | 3 => 2
  | 4 => 7
  | 5 => 5
  | 6 => 2
  | _ => 1
def Sd7_7_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd7_7_btT_L4 : Nat → List Nat
  | 0 => [0, 1, 3, 3, 3, 3, 3]
  | _ => []
def Sd7_7_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 0, 2, 3]
  | _ => []
def Sd7_7_btT_L6 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_7_btT : Nat → Nat → List Nat
  | 3 => Sd7_7_btT_L3
  | 4 => Sd7_7_btT_L4
  | 5 => Sd7_7_btT_L5
  | 6 => Sd7_7_btT_L6
  | _ => fun _ => []
def Sd7_7_btAt (s b : Nat) : Nat := (Sd7_7_btT s (b / 64)).getD (b % 64) 0
def Sd7_7_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd7_7_htAt s) (Sd7_7_NN s) h1 4 (Sd7_7_btAt s (h1 % Sd7_7_BM s))
def Sd7_7_idx (s : Nat) (zs : List Nat) : Nat := Sd7_7_idxH s (hk 0 zs)
def Sd7_7_hdT : Nat → List (Nat × Nat)
  | 0 => [(1, 0), (0, 0)]
  | _ => []
def Sd7_7_CM : Nat → Nat
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 2
  | _ => 1
def Sd7_7_cpT_L2 : Nat → List Nat
  | 0 => [209730254340096]
  | _ => []
def Sd7_7_cpT_L3 : Nat → List Nat
  | 0 => [56761873006593, 61974041067520, 17469464379393, 81906500435969]
  | _ => []
def Sd7_7_cpT_L4 : Nat → List Nat
  | 0 => [3491795042305, 47434836672512, 23799943921664, 48257175715841, 10481678614529, 8555511873537, 35164683304960, 39926309519360]
  | _ => []
def Sd7_7_cpT_L5 : Nat → List Nat
  | 0 => [8729487605761, 87911708360704]
  | _ => []
def Sd7_7_cpT : Nat → Nat → List Nat
  | 2 => Sd7_7_cpT_L2
  | 3 => Sd7_7_cpT_L3
  | 4 => Sd7_7_cpT_L4
  | 5 => Sd7_7_cpT_L5
  | _ => fun _ => []
def Sd7_7_cbT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd7_7_cbT_L3 : Nat → List Nat
  | 0 => [0, 1, 2, 4]
  | _ => []
def Sd7_7_cbT_L4 : Nat → List Nat
  | 0 => [0, 1, 2, 4, 5, 8]
  | _ => []
def Sd7_7_cbT_L5 : Nat → List Nat
  | 0 => [0, 1, 2]
  | _ => []
def Sd7_7_cbT : Nat → Nat → List Nat
  | 2 => Sd7_7_cbT_L2
  | 3 => Sd7_7_cbT_L3
  | 4 => Sd7_7_cbT_L4
  | 5 => Sd7_7_cbT_L5
  | _ => fun _ => []
def Sd7_7_cbAt (s b : Nat) : Nat := (Sd7_7_cbT s (b / 64)).getD (b % 64) 0
def Sd7_7_cpAt (s i : Nat) : Nat := (Sd7_7_cpT s (i / 64)).getD (i % 64) 0
def Sd7_7_cvAt (k : Nat) : Nat :=
  let e := (Sd7_7_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd7_7_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d15_15 roots_d15_15 4 s ws hint
  | 1 => checkCutEntry dom_d39_39 roots_d39_39 4 s ws hint
  | _ => false
def Sd7_7_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd7_7_cpAt s) (fun k => Sd7_7_checkCutByIdx s ws (Sd7_7_cvAt k)) (h1 / Sd7_7_CM s) 12
    (Sd7_7_cbAt s (h1 % Sd7_7_CM s)) (Sd7_7_cbAt s (h1 % Sd7_7_CM s + 1))
def Sd7_7_cutHit (s : Nat) (ws : List Nat) : Bool := Sd7_7_cutHitH s (hk 0 ws) ws
theorem Sd7_7_cutHitH_sound {u ys} (h : Sd7_7_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d7_7 Sd7_7_goalM u ys := by
  unfold Sd7_7_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd7_7_checkCutByIdx u ys (Sd7_7_cvAt k) = true := hk1
  unfold Sd7_7_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d15_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d39_39 _ hc
  · contradiction
theorem Sd7_7_cutHit_sound {u ys} (h : Sd7_7_cutHit u ys = true) : ¬ RunD dom_d7_7 Sd7_7_goalM u ys := Sd7_7_cutHitH_sound h
def Sd7_7_symsG : List (List (Nat × Nat)) := []
theorem Sd7_7_symsG_ok : Sd7_7_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d7_7 == dom_d7_7) && (applyMoves ms Sd7_7_goalM == Sd7_7_goalM)) = true := by decide +kernel
def Sd7_7_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (2, 3, 18446744069414584320, 32), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8), (1, 2, (4294901760 * 18446744073709551616 + 4294901760), 16), (0, 1, (280375465148160 * 18446744073709551616 + 280375465148160), 8)]
set_option maxRecDepth 100000 in
def Sd7_7_xsG : List Nat := [(9223512776490647552 * 18446744073709551616 + 9223512776490647552), (9259400836029612032 * 18446744073709551616 + 9259400836029612032), (9259542121117908992 * 18446744073709551616 + 9259542121117908992), (9259542123273814144 * 18446744073709551616 + 0)]
def Sd7_7_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd7_7_symsG cz (hk 0 cz)
def Sd7_7_oriC (zs : List Nat) : List Nat := capply dom_d7_7 Sd7_7_goalM (csel (ckeys Sd7_7_xsG Sd7_7_goalM zs) Sd7_7_netG) zs
def Sd7_7_ori (zs : List Nat) : List Nat := Sd7_7_oriP (Sd7_7_oriC zs)
theorem Sd7_7_ori_ok {u ys} (h : RunD dom_d7_7 Sd7_7_goalM u ys) : RunD dom_d7_7 Sd7_7_goalM u (Sd7_7_ori ys) :=
  pickMin_runD 0 (Sd7_7_oriC ys) (capply_runD (csel (ckeys Sd7_7_xsG Sd7_7_goalM ys) Sd7_7_netG) ys h) Sd7_7_symsG (Sd7_7_oriC ys) (hk 0 (Sd7_7_oriC ys)) Sd7_7_symsG_ok (capply_runD (csel (ckeys Sd7_7_xsG Sd7_7_goalM ys) Sd7_7_netG) ys h)
def Sd7_7_Z (s : Nat) := bar dom_d7_7 Sd7_7_goalM Sd7_7_pairsG Sd7_7_r1sG Sd7_7_r2sG Sd7_7_mpG Sd7_7_SD Sd7_7_SS Sd7_7_NN Sd7_7_htAt Sd7_7_idxH Sd7_7_ori 0 Sd7_7_pool6G Sd7_7_cutHitH s
theorem Sd7_7_z0 : ∀ i, 0 ≤ i → i < 0 → Sd7_7_Z 0 i = true := by omega
theorem Sd7_7_z1 : ∀ i, 0 ≤ i → i < 0 → Sd7_7_Z 1 i = true := by omega
theorem Sd7_7_z2 : ∀ i, 0 ≤ i → i < 0 → Sd7_7_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_z3 : ∀ i, 0 ≤ i → i < 1 → Sd7_7_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd7_7_Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_z4 : ∀ i, 0 ≤ i → i < 4 → Sd7_7_Z 4 i = true :=
  span_ok (by decide +kernel : span (Sd7_7_Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_z5 : ∀ i, 0 ≤ i → i < 3 → Sd7_7_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd7_7_Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_z6 : ∀ i, 0 ≤ i → i < 1 → Sd7_7_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd7_7_Z 6) 1 0 = true)
theorem Sd7_7_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd7_7_NN s, Sd7_7_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd7_7_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd7_7_z6 i (Nat.zero_le i) hi
def Sd7_7_RootG (s : Nat) : Bool :=
  scr dom_d7_7 Sd7_7_goalM s Sd7_7_pool6G Sd7_7_xsM || Sd7_7_cutHit s (Sd7_7_ori Sd7_7_xsM) || found Sd7_7_SS Sd7_7_NN Sd7_7_idx s (Sd7_7_ori Sd7_7_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd7_7_rootChecked : span Sd7_7_RootG 4 3 = true := by decide +kernel
theorem Sd7_7_proper_failG : ∀ zs ∈ Sd7_7_xsM.sublists, zs ≠ Sd7_7_xsM → unorientedCov Sd7_7_pairsG zs = false := by decide +kernel
theorem Sd7_7_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d7_7 Sd7_7_goalM s Sd7_7_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd7_7_rootChecked s hmin (by omega)
  unfold Sd7_7_RootG at hr
  rw [scr_no Sd7_7_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd7_7_cutHit_sound hcut (Sd7_7_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd7_7_SD_eq (by decide +kernel) Sd7_7_ori_ok Sd7_7_cutHitH_sound Sd7_7_checked s hs _ hf.1 (Run.perm hf.2 (Sd7_7_ori_ok h))
theorem Sd7_7_noCircuit : Lower dom_d7_7 roots_d7_7 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd7_7_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd7_7_proper_failG Sd7_7_noRunFull
theorem low_d7_7 : Lower dom_d7_7 roots_d7_7 goalT 7 := Sd7_7_noCircuit

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 59, 63)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d5_5 : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
set_option maxRecDepth 100000 in
def roots_d5_5 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_5 : Lower dom_d5_5 roots_d5_5 goalT 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 9259542123273814144), 61, 63)] (by decide +kernel) (by decide +kernel) low_d7_7

def dom_d23_23 : Nat := (9259400836029612032 * 18446744073709551616 + 9259400836029612032)
set_option maxRecDepth 100000 in
def roots_d23_23 : List Nat := [xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d23_23 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8)]
theorem lowT_d23_23 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d23_23 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d23_23 : Lower dom_d23_23 roots_d23_23 goalT 4 :=
  lower_iso isoMv_d23_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d23_23

def dom_d19_19 : Nat := (9838113388281462784 * 18446744073709551616 + 9838113388281462784)
set_option maxRecDepth 100000 in
def roots_d19_19 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d19_19 : Lower dom_d19_19 roots_d19_19 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 59, 63)] (by decide +kernel) (by decide +kernel) low_d23_23

def dom_d27_27 : Nat := (9799832791439900672 * 18446744073709551616 + 9799832791439900672)
set_option maxRecDepth 100000 in
def roots_d27_27 : List Nat := [xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d27_27 : List (Nat × Nat) := [((264913582878960 * 18446744073709551616 + 264913582878960), 12), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)]
theorem lowT_d27_27 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d27_27 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d27_27 : Lower dom_d27_27 roots_d27_27 goalT 4 :=
  lower_iso isoMv_d27_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d27_27

def dom_d25_25 : Nat := (12249790989299875840 * 18446744073709551616 + 12249790989299875840)
set_option maxRecDepth 100000 in
def roots_d25_25 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d25_25 : Lower dom_d25_25 roots_d25_25 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799832791439900672 * 18446744073709551616 + 9799832791439900672), 61, 63)] (by decide +kernel) (by decide +kernel) low_d27_27

def dom_d21_21 : Nat := (11574251045037015040 * 18446744073709551616 + 11574251045037015040)
set_option maxRecDepth 100000 in
def roots_d21_21 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_21 : Lower dom_d21_21 roots_d21_21 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259400836029612032 * 18446744073709551616 + 9259400836029612032), 61, 63)] (by decide +kernel) (by decide +kernel) low_d23_23

def dom_d57_57 : Nat := (12249790986447749120 * 18446744073709551616 + 12249790986447749120)
set_option maxRecDepth 100000 in
def roots_d57_57 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d57_57 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)]
theorem lowT_d57_57 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d57_57 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d57_57 : Lower dom_d57_57 roots_d57_57 goalT 4 :=
  lower_iso isoMv_d57_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d57_57

def dom_d49_49 : Nat := (12297641732488560640 * 18446744073709551616 + 12297641732488560640)
set_option maxRecDepth 100000 in
def roots_d49_49 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_49 : Lower dom_d49_49 roots_d49_49 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((12249790986447749120 * 18446744073709551616 + 12249790986447749120), 55, 63)] (by decide +kernel) (by decide +kernel) low_d57_57

def dom_d81_81 : Nat := (12297641735351828480 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d81_81 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def Sd81_81_pairsG : List (Nat × Nat) := [(83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (89, 93), (91, 95), (91, 123), (113, 115), (113, 117), (121, 123), (121, 125)]
set_option maxRecDepth 100000 in
def Sd81_81_r1sG : List Nat := [83, 85, 85, 87, 87, 89, 91, 91, 113, 113, 121, 121]
set_option maxRecDepth 100000 in
def Sd81_81_r2sG : List Nat := [115, 93, 117, 95, 119, 93, 95, 123, 115, 117, 123, 125]
def Sd81_81_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd81_81_pool6G : List Nat := []
def Sd81_81_xsM : List Nat := roots_d81_81.map (· &&& dom_d81_81)
def Sd81_81_goalM : Nat := goalT &&& dom_d81_81
def Sd81_81_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd81_81_dictT : Nat → List Nat
  | 0 => [(9838113388281462784 * 18446744073709551616 + 0), (11574251045037015040 * 18446744073709551616 + 0), (12249790989299875840 * 18446744073709551616 + 0), (12297641732488560640 * 18446744073709551616 + 0)]
  | _ => []
def Sd81_81_wireAt (i : Nat) : Nat := (Sd81_81_dictT (i / 64)).getD (i % 64) 0
def Sd81_81_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd81_81_stT : Nat → Nat → List (List Nat)
  | 3 => Sd81_81_stT_L3
  | _ => fun _ => []
def Sd81_81_SS (s j : Nat) : List Nat := ((Sd81_81_stT s (j / 64)).getD (j % 64) []).map Sd81_81_wireAt
def Sd81_81_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd81_81_SS s j).map (fun w => (w, projBit Sd81_81_r1sG w, projBit Sd81_81_r2sG w))
theorem Sd81_81_SD_eq (s j : Nat) :
    Sd81_81_SD s j = (Sd81_81_SS s j).map (fun w => (w, projBit Sd81_81_r1sG w, projBit Sd81_81_r2sG w)) := rfl
def Sd81_81_htAt (s i : Nat) : Nat := hk 0 (Sd81_81_SS s i)
def Sd81_81_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd81_81_btT_L3 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd81_81_btT : Nat → Nat → List Nat
  | 3 => Sd81_81_btT_L3
  | _ => fun _ => []
def Sd81_81_btAt (s b : Nat) : Nat := (Sd81_81_btT s (b / 64)).getD (b % 64) 0
def Sd81_81_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd81_81_htAt s) (Sd81_81_NN s) h1 4 (Sd81_81_btAt s (h1 % Sd81_81_BM s))
def Sd81_81_idx (s : Nat) (zs : List Nat) : Nat := Sd81_81_idxH s (hk 0 zs)
def Sd81_81_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd81_81_CM : Nat → Nat
  | _ => 1
def Sd81_81_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd81_81_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd81_81_cbAt (s b : Nat) : Nat := (Sd81_81_cbT s (b / 64)).getD (b % 64) 0
def Sd81_81_cpAt (s i : Nat) : Nat := (Sd81_81_cpT s (i / 64)).getD (i % 64) 0
def Sd81_81_cvAt (k : Nat) : Nat :=
  let e := (Sd81_81_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd81_81_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd81_81_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd81_81_cpAt s) (fun k => Sd81_81_checkCutByIdx s ws (Sd81_81_cvAt k)) (h1 / Sd81_81_CM s) 12
    (Sd81_81_cbAt s (h1 % Sd81_81_CM s)) (Sd81_81_cbAt s (h1 % Sd81_81_CM s + 1))
def Sd81_81_cutHit (s : Nat) (ws : List Nat) : Bool := Sd81_81_cutHitH s (hk 0 ws) ws
theorem Sd81_81_cutHitH_sound {u ys} (h : Sd81_81_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d81_81 Sd81_81_goalM u ys := by
  unfold Sd81_81_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd81_81_checkCutByIdx u ys (Sd81_81_cvAt k) = true := hk1
  unfold Sd81_81_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd81_81_cutHit_sound {u ys} (h : Sd81_81_cutHit u ys = true) : ¬ RunD dom_d81_81 Sd81_81_goalM u ys := Sd81_81_cutHitH_sound h
def Sd81_81_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]]
theorem Sd81_81_symsG_ok : Sd81_81_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d81_81 == dom_d81_81) && (applyMoves ms Sd81_81_goalM == Sd81_81_goalM)) = true := by decide +kernel
def Sd81_81_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd81_81_xsG : List Nat := []
def Sd81_81_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd81_81_symsG cz (hk 0 cz)
def Sd81_81_oriC (zs : List Nat) : List Nat := capply dom_d81_81 Sd81_81_goalM (csel (ckeys Sd81_81_xsG Sd81_81_goalM zs) Sd81_81_netG) zs
def Sd81_81_ori (zs : List Nat) : List Nat := Sd81_81_oriP (Sd81_81_oriC zs)
theorem Sd81_81_ori_ok {u ys} (h : RunD dom_d81_81 Sd81_81_goalM u ys) : RunD dom_d81_81 Sd81_81_goalM u (Sd81_81_ori ys) :=
  pickMin_runD 0 (Sd81_81_oriC ys) (capply_runD (csel (ckeys Sd81_81_xsG Sd81_81_goalM ys) Sd81_81_netG) ys h) Sd81_81_symsG (Sd81_81_oriC ys) (hk 0 (Sd81_81_oriC ys)) Sd81_81_symsG_ok (capply_runD (csel (ckeys Sd81_81_xsG Sd81_81_goalM ys) Sd81_81_netG) ys h)
def Sd81_81_Z (s : Nat) := bar dom_d81_81 Sd81_81_goalM Sd81_81_pairsG Sd81_81_r1sG Sd81_81_r2sG Sd81_81_mpG Sd81_81_SD Sd81_81_SS Sd81_81_NN Sd81_81_htAt Sd81_81_idxH Sd81_81_ori 0 Sd81_81_pool6G Sd81_81_cutHitH s
theorem Sd81_81_z0 : ∀ i, 0 ≤ i → i < 0 → Sd81_81_Z 0 i = true := by omega
theorem Sd81_81_z1 : ∀ i, 0 ≤ i → i < 0 → Sd81_81_Z 1 i = true := by omega
theorem Sd81_81_z2 : ∀ i, 0 ≤ i → i < 0 → Sd81_81_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd81_81_z3 : ∀ i, 0 ≤ i → i < 1 → Sd81_81_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd81_81_Z 3) 1 0 = true)
theorem Sd81_81_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd81_81_NN s, Sd81_81_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd81_81_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_81_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_81_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd81_81_z3 i (Nat.zero_le i) hi
def Sd81_81_RootG (s : Nat) : Bool :=
  scr dom_d81_81 Sd81_81_goalM s Sd81_81_pool6G Sd81_81_xsM || Sd81_81_cutHit s (Sd81_81_ori Sd81_81_xsM) || found Sd81_81_SS Sd81_81_NN Sd81_81_idx s (Sd81_81_ori Sd81_81_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd81_81_rootChecked : span Sd81_81_RootG 1 3 = true := by decide +kernel
theorem Sd81_81_proper_failG : ∀ zs ∈ Sd81_81_xsM.sublists, zs ≠ Sd81_81_xsM → unorientedCov Sd81_81_pairsG zs = false := by decide +kernel
theorem Sd81_81_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d81_81 Sd81_81_goalM s Sd81_81_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd81_81_rootChecked s hmin (by omega)
  unfold Sd81_81_RootG at hr
  rw [scr_no Sd81_81_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd81_81_cutHit_sound hcut (Sd81_81_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd81_81_SD_eq (by decide +kernel) Sd81_81_ori_ok Sd81_81_cutHitH_sound Sd81_81_checked s hs _ hf.1 (Run.perm hf.2 (Sd81_81_ori_ok h))
theorem Sd81_81_noCircuit : Lower dom_d81_81 roots_d81_81 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd81_81_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd81_81_proper_failG Sd81_81_noRunFull
theorem low_d81_81 : Lower dom_d81_81 roots_d81_81 goalT 4 := Sd81_81_noCircuit

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd17_17_pairsG : List (Nat × Nat) := [(29, 93), (31, 63), (31, 95), (51, 115), (53, 117), (55, 63), (55, 119), (59, 63), (59, 123), (61, 63), (61, 125), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (89, 93), (91, 95), (91, 123), (113, 115), (113, 117), (121, 123), (121, 125)]
set_option maxRecDepth 100000 in
def Sd17_17_r1sG : List Nat := [29, 31, 31, 51, 53, 55, 55, 59, 59, 61, 61, 83, 85, 85, 87, 87, 89, 91, 91, 113, 113, 121, 121]
set_option maxRecDepth 100000 in
def Sd17_17_r2sG : List Nat := [93, 63, 95, 115, 117, 63, 119, 63, 123, 63, 125, 115, 93, 117, 95, 119, 93, 95, 123, 115, 117, 123, 125]
def Sd17_17_mpG : Nat := 2 ^ 23 - 1
set_option maxRecDepth 100000 in
def Sd17_17_pool6G : List Nat := []
def Sd17_17_xsM : List Nat := roots_d17_17.map (· &&& dom_d17_17)
def Sd17_17_goalM : Nat := goalT &&& dom_d17_17
def Sd17_17_NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def Sd17_17_dictT : Nat → List Nat
  | 0 => [12297641735351828480, (9838113388281462784 * 18446744073709551616 + 9838113388281462784), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), (12297641735351828480 * 18446744073709551616 + 0)]
  | _ => []
def Sd17_17_wireAt (i : Nat) : Nat := (Sd17_17_dictT (i / 64)).getD (i % 64) 0
def Sd17_17_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4]]
  | _ => []
def Sd17_17_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 2, 3, 4, 5]]
  | _ => []
def Sd17_17_stT : Nat → Nat → List (List Nat)
  | 5 => Sd17_17_stT_L5
  | 6 => Sd17_17_stT_L6
  | _ => fun _ => []
def Sd17_17_SS (s j : Nat) : List Nat := ((Sd17_17_stT s (j / 64)).getD (j % 64) []).map Sd17_17_wireAt
def Sd17_17_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd17_17_SS s j).map (fun w => (w, projBit Sd17_17_r1sG w, projBit Sd17_17_r2sG w))
theorem Sd17_17_SD_eq (s j : Nat) :
    Sd17_17_SD s j = (Sd17_17_SS s j).map (fun w => (w, projBit Sd17_17_r1sG w, projBit Sd17_17_r2sG w)) := rfl
def Sd17_17_htAt (s i : Nat) : Nat := hk 0 (Sd17_17_SS s i)
def Sd17_17_BM : Nat → Nat
  | 5 => 2
  | 6 => 2
  | _ => 1
def Sd17_17_btT_L5 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_17_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd17_17_btT : Nat → Nat → List Nat
  | 5 => Sd17_17_btT_L5
  | 6 => Sd17_17_btT_L6
  | _ => fun _ => []
def Sd17_17_btAt (s b : Nat) : Nat := (Sd17_17_btT s (b / 64)).getD (b % 64) 0
def Sd17_17_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd17_17_htAt s) (Sd17_17_NN s) h1 4 (Sd17_17_btAt s (h1 % Sd17_17_BM s))
def Sd17_17_idx (s : Nat) (zs : List Nat) : Nat := Sd17_17_idxH s (hk 0 zs)
def Sd17_17_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (3, 0), (1, 0), (4, 0)]
  | _ => []
def Sd17_17_CM : Nat → Nat
  | 4 => 1
  | 5 => 10
  | _ => 1
def Sd17_17_cpT_L4 : Nat → List Nat
  | 0 => [26285088374784]
  | _ => []
def Sd17_17_cpT_L5 : Nat → List Nat
  | 0 => [3369286303744, 19692891340802, 5302655647744, 6417406099459, 1848607571969, 6014087856128, 15483927920643, 3400982790145, 6086680051713, 11280599154689, 22698042654720, 18550018080771, 4138588110848, 3778296217602, 2647143743489, 236373082112, 2628508778496, 12597747974148, 21280996130816]
  | _ => []
def Sd17_17_cpT : Nat → Nat → List Nat
  | 4 => Sd17_17_cpT_L4
  | 5 => Sd17_17_cpT_L5
  | _ => fun _ => []
def Sd17_17_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd17_17_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 4, 7, 10, 11, 12, 13, 14, 15, 19]
  | _ => []
def Sd17_17_cbT : Nat → Nat → List Nat
  | 4 => Sd17_17_cbT_L4
  | 5 => Sd17_17_cbT_L5
  | _ => fun _ => []
def Sd17_17_cbAt (s b : Nat) : Nat := (Sd17_17_cbT s (b / 64)).getD (b % 64) 0
def Sd17_17_cpAt (s i : Nat) : Nat := (Sd17_17_cpT s (i / 64)).getD (i % 64) 0
def Sd17_17_cvAt (k : Nat) : Nat :=
  let e := (Sd17_17_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd17_17_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 1 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
  | 2 => checkCutEntry dom_d21_21 roots_d21_21 5 s ws hint
  | 3 => checkCutEntry dom_d49_49 roots_d49_49 5 s ws hint
  | 4 => checkCutEntry dom_d81_81 roots_d81_81 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_81 _ hc
  · contradiction
theorem Sd17_17_cutHit_sound {u ys} (h : Sd17_17_cutHit u ys = true) : ¬ RunD dom_d17_17 Sd17_17_goalM u ys := Sd17_17_cutHitH_sound h
def Sd17_17_symsG : List (List (Nat × Nat)) := [[((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]]
theorem Sd17_17_symsG_ok : Sd17_17_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d17_17 == dom_d17_17) && (applyMoves ms Sd17_17_goalM == Sd17_17_goalM)) = true := by decide +kernel
def Sd17_17_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd17_17_xsG : List Nat := []
def Sd17_17_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd17_17_symsG cz (hk 0 cz)
def Sd17_17_oriC (zs : List Nat) : List Nat := capply dom_d17_17 Sd17_17_goalM (csel (ckeys Sd17_17_xsG Sd17_17_goalM zs) Sd17_17_netG) zs
def Sd17_17_ori (zs : List Nat) : List Nat := Sd17_17_oriP (Sd17_17_oriC zs)
theorem Sd17_17_ori_ok {u ys} (h : RunD dom_d17_17 Sd17_17_goalM u ys) : RunD dom_d17_17 Sd17_17_goalM u (Sd17_17_ori ys) :=
  pickMin_runD 0 (Sd17_17_oriC ys) (capply_runD (csel (ckeys Sd17_17_xsG Sd17_17_goalM ys) Sd17_17_netG) ys h) Sd17_17_symsG (Sd17_17_oriC ys) (hk 0 (Sd17_17_oriC ys)) Sd17_17_symsG_ok (capply_runD (csel (ckeys Sd17_17_xsG Sd17_17_goalM ys) Sd17_17_netG) ys h)
def Sd17_17_Z (s : Nat) := bar dom_d17_17 Sd17_17_goalM Sd17_17_pairsG Sd17_17_r1sG Sd17_17_r2sG Sd17_17_mpG Sd17_17_SD Sd17_17_SS Sd17_17_NN Sd17_17_htAt Sd17_17_idxH Sd17_17_ori 0 Sd17_17_pool6G Sd17_17_cutHitH s
theorem Sd17_17_z0 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 0 i = true := by omega
theorem Sd17_17_z1 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 1 i = true := by omega
theorem Sd17_17_z2 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 2 i = true := by omega
theorem Sd17_17_z3 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 3 i = true := by omega
theorem Sd17_17_z4 : ∀ i, 0 ≤ i → i < 0 → Sd17_17_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z5 : ∀ i, 0 ≤ i → i < 1 → Sd17_17_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_z6 : ∀ i, 0 ≤ i → i < 1 → Sd17_17_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd17_17_Z 6) 1 0 = true)
theorem Sd17_17_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd17_17_NN s, Sd17_17_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd17_17_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd17_17_z6 i (Nat.zero_le i) hi
def Sd17_17_RootG (s : Nat) : Bool :=
  scr dom_d17_17 Sd17_17_goalM s Sd17_17_pool6G Sd17_17_xsM || Sd17_17_cutHit s (Sd17_17_ori Sd17_17_xsM) || found Sd17_17_SS Sd17_17_NN Sd17_17_idx s (Sd17_17_ori Sd17_17_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd17_17_rootChecked : span Sd17_17_RootG 3 4 = true := by decide +kernel
theorem Sd17_17_proper_failG : ∀ zs ∈ Sd17_17_xsM.sublists, zs ≠ Sd17_17_xsM → unorientedCov Sd17_17_pairsG zs = false := by decide +kernel
theorem Sd17_17_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d17_17 Sd17_17_goalM s Sd17_17_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd17_17_rootChecked s hmin (by omega)
  unfold Sd17_17_RootG at hr
  rw [scr_no Sd17_17_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd17_17_cutHit_sound hcut (Sd17_17_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd17_17_SD_eq (by decide +kernel) Sd17_17_ori_ok Sd17_17_cutHitH_sound Sd17_17_checked s hs _ hf.1 (Run.perm hf.2 (Sd17_17_ori_ok h))
theorem Sd17_17_noCircuit : Lower dom_d17_17 roots_d17_17 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd17_17_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd17_17_proper_failG Sd17_17_noRunFull
theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 7 := Sd17_17_noCircuit

def dom_d33_33 : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
set_option maxRecDepth 100000 in
def roots_d33_33 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d33_33 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d33_33 : Lower dom_d17_17 roots_d17_17 (applyMoves isoMv_d33_33 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d17_17
theorem low_d33_33 : Lower dom_d33_33 roots_d33_33 goalT 7 :=
  lower_iso isoMv_d33_33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d33_33

def dom_d35_35 : Nat := (9838263503687778304 * 18446744073709551616 + 9838263503687778304)
set_option maxRecDepth 100000 in
def roots_d35_35 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_35 : Lower dom_d35_35 roots_d35_35 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542121117908992 * 18446744073709551616 + 9259542121117908992), 59, 63)] (by decide +kernel) (by decide +kernel) low_d39_39

def dom_d71_71 : Nat := (9259542123273814144 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d71_71 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def isoMv_d71_71 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), ((4278255360 * 18446744073709551616 + 4278255360), 24), (18374966859414961920, 56)]
theorem lowT_d71_71 : Lower dom_d15_15 roots_d15_15 (applyMoves isoMv_d71_71 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d15_15
theorem low_d71_71 : Lower dom_d71_71 roots_d71_71 goalT 4 :=
  lower_iso isoMv_d71_71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d71_71

def dom_d67_67 : Nat := (9838263505978427528 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d67_67 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_67 : Lower dom_d67_67 roots_d67_67 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 0), 91, 95)] (by decide +kernel) (by decide +kernel) low_d71_71

def dom_d65_65 : Nat := (12297829382473034410 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d65_65 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d65_65 : Lower dom_d65_65 roots_d65_65 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9838263505978427528 * 18446744073709551616 + 0), 105, 107)] (by decide +kernel) (by decide +kernel) low_d67_67

def dom_d97_97 : Nat := (12297829379609722880 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d97_97 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d97_97 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d97_97 : Lower dom_d81_81 roots_d81_81 (applyMoves isoMv_d97_97 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d81_81
theorem low_d97_97 : Lower dom_d97_97 roots_d97_97 goalT 4 :=
  lower_iso isoMv_d97_97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d97_97

def dom_d13_13 : Nat := (11529390970613309440 * 18446744073709551616 + 11529390970613309440)
set_option maxRecDepth 100000 in
def roots_d13_13 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_13 : Lower dom_d13_13 roots_d13_13 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9223512776490647552 * 18446744073709551616 + 9223512776490647552), 61, 63)] (by decide +kernel) (by decide +kernel) low_d15_15

def dom_d69_69 : Nat := (11574427654092267680 * 18446744073709551616 + 0)
set_option maxRecDepth 100000 in
def roots_d69_69 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d69_69 : Lower dom_d69_69 roots_d69_69 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9259542123273814144 * 18446744073709551616 + 0), 109, 111)] (by decide +kernel) (by decide +kernel) low_d71_71

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(29, 93), (31, 63), (31, 95), (43, 107), (47, 63), (47, 111), (51, 115), (53, 117), (55, 63), (55, 119), (59, 63), (59, 123), (61, 63), (61, 125), (75, 107), (77, 93), (79, 95), (79, 111), (83, 115), (85, 93), (85, 117), (87, 95), (87, 119), (89, 93), (91, 95), (91, 123), (99, 107), (99, 115), (101, 117), (103, 111), (103, 119), (105, 107), (109, 111), (109, 125), (113, 115), (113, 117), (121, 123), (121, 125)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [29, 31, 31, 43, 47, 47, 51, 53, 55, 55, 59, 59, 61, 61, 75, 77, 79, 79, 83, 85, 85, 87, 87, 89, 91, 91, 99, 99, 101, 103, 103, 105, 109, 109, 113, 113, 121, 121]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [93, 63, 95, 107, 63, 111, 115, 117, 63, 119, 63, 123, 63, 125, 107, 93, 95, 111, 115, 93, 117, 95, 119, 93, 95, 123, 107, 115, 117, 111, 119, 107, 111, 125, 115, 117, 123, 125]
def Sd1_1_mpG : Nat := 2 ^ 38 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 5 => 23
  | 6 => 59
  | 7 => 51
  | 8 => 11
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9838263503687778304 * 18446744073709551616 + 9838263503687778304), (11574251045037015040 * 18446744073709551616 + 0), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12297829379609722880 * 18446744073709551616 + 0), (9838113385990848512 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 0), (9838113385990848512 * 18446744073709551616 + 9838113385990848512), (9838263503687778304 * 18446744073709551616 + 0), (723578337436019370 * 18446744073709551616 + 723578337436019370), (12297641732488560640 * 18446744073709551616 + 12297641732488560640), 12297829382473034410, (12297641735351828480 * 18446744073709551616 + 0), (578862669948815496 * 18446744073709551616 + 9838263505978427528), (47851476196393130 * 18446744073709551616 + 12297829382473034410), (9838263505978427528 * 18446744073709551616 + 9838263505978427528), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12249977906276641280 * 18446744073709551616 + 0), (12297829379609722880 * 18446744073709551616 + 12249977903424471040), (11574251042342174720 * 18446744073709551616 + 11574251042342174720), (12297641732488560640 * 18446744073709551616 + 0), (47851476185251840 * 18446744073709551616 + 12297829379609722880), (9799982322739576832 * 18446744073709551616 + 9799982322739576832), (186919828892160 * 18446744073709551616 + 12249977906276641280), (47851476196393130 * 18446744073709551616 + 12249977906276641280), (47851476196393130 * 18446744073709551616 + 47851476196393130), (2459565878785256106 * 18446744073709551616 + 12297829382473034410), (187649984473770 * 18446744073709551616 + 12297829382473034410), (2497847059733457578 * 18446744073709551616 + 2497847059733457578), (2863311530 * 18446744073709551616 + 2863311530), (187647121205930 * 18446744073709551616 + 187647121205930), (12249790989299875840 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12249977906276641280), (11529215048752824320 * 18446744073709551616 + 11529215048752824320), (9259400833873739776 * 18446744073709551616 + 9259400833873739776), (2459565878785256106 * 18446744073709551616 + 2459565878785256106), (723578340130859690 * 18446744073709551616 + 723578340130859690), (11574251042342174720 * 18446744073709551616 + 0), (47851479048563370 * 18446744073709551616 + 12297829382473034410), (47850746051952640 * 18446744073709551616 + 12297641735351828480), (12249977903424471040 * 18446744073709551616 + 12249977903424471040), (9223372039002259456 * 18446744073709551616 + 9223372039002259456), (11529215048752824320 * 18446744073709551616 + 0), (187647121205930 * 18446744073709551616 + 12297829382473034410), (12297641735351828480 * 18446744073709551616 + 12249790989299875840), (12297829382473034410 * 18446744073709551616 + 47851476196393130), (12249977906276641280 * 18446744073709551616 + 12297829382473034410), (12249790989299875840 * 18446744073709551616 + 12249790989299875840), (12249977903424471040 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 11529390970613309440)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4, 5], [6, 0, 2, 3, 7, 8], [9, 10, 2, 3, 7, 8], [11, 0, 3, 12, 8], [13, 0, 2, 3, 12, 8], [13, 0, 2, 3, 12], [0, 2, 3, 14, 5, 8], [15, 2, 3, 4, 7, 8], [16, 17, 18, 19, 4, 20], [0, 21, 2, 3, 14, 8], [0, 2, 3, 22, 8], [16, 17, 18, 4, 20], [23, 0, 18, 3, 4, 8], [24, 0, 18, 19, 4, 5], [25, 17, 18, 4, 7, 8], [0, 2, 3, 22, 5, 8], [17, 1, 2, 3, 12, 5], [0, 2, 3, 14, 5], [26, 17, 18, 19, 4, 7], [17, 21, 2, 3, 14, 5], [26, 17, 18, 4, 7], [10, 0, 2, 3, 12, 8], [17, 21, 1, 3, 4, 5]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[17, 18, 3, 12, 14, 5, 8], [13, 0, 2, 3, 4, 7], [0, 2, 3, 14, 7, 8], [16, 17, 18, 3, 4, 7, 8], [13, 27, 17, 2, 4, 7], [27, 17, 2, 14, 7, 8], [24, 0, 18, 19, 4, 7, 8], [28, 0, 18, 3, 4, 7, 8], [9, 0, 18, 3, 4, 5, 8], [29, 17, 18, 3, 4, 7, 8], [13, 0, 18, 3, 4, 5], [30, 0, 18, 3, 4, 7, 8], [13, 31, 32, 17, 18, 3], [17, 2, 33, 3, 14, 7, 8], [0, 18, 3, 22, 14, 4, 8], [13, 11, 17, 3, 4, 7], [16, 17, 18, 4, 7, 34], [17, 18, 3, 12, 14, 5], [17, 35, 1, 3, 4, 7, 8], [31, 11, 17, 3, 4, 8], [11, 17, 3, 12, 7, 8], [36, 0, 2, 3, 4, 7, 8], [0, 18, 3, 22, 4, 5, 8], [37, 18, 3, 4, 5, 8], [13, 0, 2, 3, 4, 7, 8], [31, 17, 2, 3, 14, 8], [13, 0, 18, 3, 12, 4, 8], [13, 17, 2, 3, 12, 7], [10, 0, 2, 3, 4, 7, 8], [38, 17, 2, 3, 4, 7, 8], [17, 39, 2, 3, 4, 7, 8], [10, 0, 18, 3, 14, 4, 7], [40, 17, 18, 3, 4, 7, 8], [41, 17, 18, 3, 4, 7, 8], [0, 18, 19, 3, 4, 5, 8], [17, 2, 3, 14, 5, 7, 8], [16, 17, 2, 3, 4, 7, 8], [17, 2, 3, 22, 7, 8], [17, 18, 42, 19, 4, 5, 8], [43, 17, 2, 3, 4, 7, 8], [17, 2, 3, 12, 5, 8], [0, 18, 19, 3, 4, 5], [17, 2, 3, 14, 5, 7], [9, 10, 18, 3, 4, 7, 8], [0, 2, 3, 12, 8], [13, 32, 0, 18, 3, 7], [17, 44, 2, 3, 4, 7, 8], [13, 32, 27, 17, 18, 7], [17, 18, 42, 19, 4, 5], [9, 0, 18, 3, 14, 7, 8], [24, 0, 18, 3, 4, 5, 8], [11, 0, 3, 4, 7, 8], [16, 17, 18, 19, 4, 7, 34], [45, 17, 2, 3, 7, 8], [27, 11, 17, 4, 7, 8], [10, 0, 18, 3, 12, 4, 8], [17, 18, 19, 46, 7], [45, 0, 18, 3, 4, 7, 8], [9, 0, 2, 3, 7, 8]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[13, 32, 17, 18, 3, 7, 8], [31, 32, 17, 18, 3, 8], [13, 17, 2, 3, 4, 7], [17, 2, 3, 4, 5, 7, 8], [17, 2, 19, 3, 4, 7, 8], [13, 17, 18, 3, 12, 4, 7, 8], [17, 18, 3, 22, 4, 7, 8], [13, 17, 18, 3, 4, 5, 7], [13, 17, 18, 19, 3, 4, 7], [27, 17, 18, 4, 7, 8, 47], [17, 18, 19, 3, 4, 5, 7, 8], [13, 17, 18, 3, 48, 4, 7], [0, 18, 3, 4, 5, 8], [17, 18, 49, 19, 4, 7, 8], [17, 18, 3, 14, 4, 5, 7], [17, 18, 19, 3, 14, 4, 7], [0, 2, 3, 4, 7, 8], [17, 18, 50, 19, 3, 4, 7, 8], [17, 18, 50, 3, 4, 7, 8], [17, 18, 42, 3, 4, 5, 8], [17, 51, 3, 4, 7, 8], [13, 17, 2, 3, 4, 7, 8], [17, 2, 3, 12, 7, 8], [13, 17, 18, 42, 3, 4, 7], [13, 27, 17, 18, 4, 7], [17, 18, 33, 3, 14, 4, 7, 8], [27, 17, 18, 4, 5, 7, 8], [27, 17, 18, 19, 4, 7, 8], [17, 18, 3, 22, 14, 4, 7, 8], [17, 21, 2, 3, 4, 7, 8], [13, 27, 17, 18, 3, 4, 7], [17, 18, 3, 12, 4, 5, 8], [13, 32, 17, 18, 3, 7], [32, 17, 18, 19, 3, 7, 8], [13, 17, 18, 49, 3, 4, 7, 8], [17, 18, 3, 14, 4, 5, 7, 8], [27, 0, 18, 4, 7, 8], [16, 17, 18, 19, 3, 4, 7, 8], [45, 17, 18, 3, 4, 7, 8], [17, 18, 3, 46, 7, 8], [13, 17, 18, 3, 12, 4, 7], [16, 17, 18, 3, 4, 7, 8], [31, 27, 17, 18, 4, 8], [11, 17, 3, 4, 7, 8], [17, 18, 19, 4, 7, 34], [13, 27, 17, 18, 4, 7, 8], [24, 0, 18, 3, 4, 7, 8], [32, 0, 18, 3, 7, 8], [13, 27, 17, 18, 3, 4, 7, 8], [31, 17, 18, 3, 14, 4, 8], [10, 0, 18, 3, 4, 7, 8]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[17, 2, 3, 4, 7, 8], [27, 17, 18, 4, 7, 8], [27, 17, 18, 3, 4, 7, 8], [17, 18, 19, 3, 4, 7, 8], [13, 17, 18, 3, 4, 7], [17, 18, 3, 4, 5, 7, 8], [17, 18, 49, 3, 4, 7, 8], [13, 17, 18, 3, 4, 7, 8], [17, 18, 3, 12, 4, 7, 8], [17, 18, 3, 4, 7, 8, 34], [31, 17, 18, 3, 4, 8]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[17, 18, 3, 4, 7, 8]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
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
  | 5 => 35
  | 6 => 89
  | 7 => 77
  | 8 => 17
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 1, 1, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6, 7, 8, 9, 13, 13, 13, 13, 14, 15, 16, 16, 17, 18, 18, 18, 20, 21, 22]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 0, 1, 3, 3, 4, 6, 7, 8, 8, 10, 10, 12, 13, 14, 16, 16, 16, 16, 18, 18, 21, 21, 21, 21, 22, 23, 24, 24, 24, 24, 25, 25, 25, 25, 28, 29, 29, 30, 31, 33, 34, 36, 36, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 38, 39, 39, 40, 43, 43, 43, 43]
  | 1 => [44, 44, 45, 45, 45, 45, 45, 46, 46, 47, 49, 49, 50, 50, 51, 52, 53, 53, 55, 55, 55, 55, 56, 56, 58]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 2, 2, 2, 3, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 10, 12, 14, 14, 14, 14, 17, 18, 19, 20, 21, 21, 21, 21, 22, 23, 23, 24, 24, 24, 25, 29, 29, 29, 29, 29, 30, 30, 31, 31, 32, 33, 35, 36, 36, 37, 37, 39, 39, 39, 40, 40, 42, 43]
  | 1 => [43, 44, 44, 46, 46, 46, 48, 49, 49, 49, 49, 50, 50]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 3, 3, 4, 4, 5, 5, 6, 7, 9, 9, 9, 9, 11]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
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
  | 0 => [(524549, 0), (524550, 0), (524544, 0), (1124860418, 0), (5, 0), (786690, 0), (7, 0), (1684722959104, 0), (803075, 0), (4, 0), (540930, 0), (803080, 0), (524548, 0), (1048840, 0), (1158431235, 0), (839385600, 0), (1203178832641, 0), (1701902828289, 0), (13, 0), (1684722959105, 0), (1118085075713, 0), (1097984, 0), (2, 0), (14, 0), (3, 0), (1134426080000, 0), (0, 0), (1701919621890, 0), (1701902828288, 0), (6, 0), (1134409302784, 0), (1081602, 0), (1158414850, 0), (1134459667200, 0), (587727360, 0), (1118068298497, 0), (1097987, 0), (1134962426624, 0), (1124876803, 0), (859531428608, 0), (1152142557952, 0), (1074266627, 0), (1701919621891, 0), (822870531, 0), (1152159318785, 0), (1134459355905, 0), (353108481, 0), (1152142541569, 0), (10, 0), (1097986, 0), (1081603, 0), (352846336, 0), (295180, 0), (1152159351553, 0), (1095778816, 0), (587989505, 0), (1107821056, 0), (8, 0), (786689, 0), (536928768, 0), (1124860417, 0), (1393578496, 0), (1091060225, 0), (819457, 0)]
  | 1 => [(73987, 0), (1360040451, 0), (1343246848, 0), (73984, 0), (1360040450, 0), (1095778817, 0), (1158431232, 0), (1393594883, 0), (1158431233, 0), (1091305985, 0), (1376801280, 0), (1158414849, 0), (57600, 0), (1, 0), (1343246849, 0), (1125155328, 0), (1343263235, 0), (1069313, 0), (24832, 0), (1376801281, 0), (621543937, 0), (1081601, 0), (1124598272, 0), (1108394496, 0), (1125138945, 0), (839942657, 0), (537952768, 0), (1124647425, 0), (889717248, 0), (9, 0), (92799488, 0), (537690624, 0), (24834, 0), (524547, 0), (537969152, 0), (1091588609, 0), (1158201857, 0), (805380609, 0), (1393578497, 0), (93372928, 0), (1124647424, 0), (58794496, 0), (93372929, 0), (1158169088, 0), (1091322369, 0), (1065216, 0), (356590080, 0), (1112572418, 0), (11, 0), (57603, 0), (73986, 0), (1125138944, 0), (93340160, 0), (42000897, 0), (805347841, 0), (41217, 0), (25207297, 0), (42000896, 0), (1393594882, 0), (25207296, 0), (1107837440, 0), (1124876800, 0), (41219, 0), (819456, 0)]
  | 2 => [(1065218, 0), (536896000, 0), (1108083201, 0), (554713600, 0), (536945152, 0), (537936384, 0), (1343263234, 0), (1161847296, 0), (803074, 0), (57602, 0), (540928, 0), (42017280, 0), (41218, 0), (1112572419, 0), (42017281, 0), (25240064, 0), (1097985, 0), (73985, 0), (1085699, 0), (540929, 0), (819458, 0), (1065217, 0), (803072, 0), (1069312, 0), (1081600, 0), (41216, 0), (57601, 0), (573697, 0), (24833, 0), (819459, 0), (803073, 0), (1085698, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 4 => 15
  | 5 => 93
  | 6 => 243
  | 7 => 190
  | 8 => 9
  | _ => 1
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [5206209789956, 10689963556870, 7156603879433, 11448874762241, 1930230104066, 3647133908997, 5051355430920, 3555993583620, 5887659933696, 16464435085316, 88511152128, 4060131295238, 4666154156041, 16381084499983, 4066224832519, 510554537984, 8828481896461, 5728184631297, 1327998369793, 6545254580235, 7659077763084, 9960058978318, 206829322241, 6159439364106, 8119362781188, 3502455783427, 4629311979528, 17606606585862]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [660926169089, 1554487115800, 2356924121116, 646259605510, 1659410579506, 2643115245569, 16923361286, 89222938647, 1550455537670, 2503209648132, 426897113126, 311199137822, 437904211974, 325766479905, 1548642353181, 1686963224581, 348602499106, 1254855344178, 1372928540678, 101206982657, 298858577948, 1471775703041, 1960818704435, 1712560734246, 636000927770, 686791917611, 410567114781, 1111807033360, 1741883899910, 1822337007616, 1900495896588, 2191665201206, 7800422415, 741031084077, 873428549636, 2956638289932, 121331580953, 957017620488, 997800869894, 962959900681, 1233458298889, 2090764861493, 2115807281153, 916979728, 166440402966, 168625111040, 309885534237, 473655869479, 1220064313363, 2180345823254, 518865289222, 1624507940893, 114719064068, 161486733318, 811623514114, 787137888263, 1838365605894, 2587969126406, 82646073366, 742778208261, 417719189541, 1246182244359, 1279601475590, 1676377653292]
  | 1 => [104519434262, 429450723329, 748987219979, 1092180246557, 517195104265, 2348929253382, 824799658013, 1117226663958, 530639355945, 1039762522114, 1314586492929, 2127249408052, 2760793980945, 278856073243, 736646660125, 2440764456965, 63798575123, 598239281164, 2645441380360, 1505372340248, 2042966507549, 48857415683, 65710260245, 1346720694275, 383357157382, 992504905734, 301069434886, 311346135046, 1621374533638, 2048621084684, 969238511627, 1104743170075, 1262295842819, 64385646612, 2029611646981, 977401217071, 2002692014102, 496323395624, 313008586783, 1608555429890, 581314478122, 340528529436, 501267300374, 612788469766, 2224106962950, 265758179330, 386356084772, 881342152715, 1120274546717, 2160244162561, 1178107379725, 2725172084791, 243774390279, 548493983761, 1077109325834, 1173720662022, 2850599534598, 1027447848973, 1484848824342, 500135100440, 1382216433676, 1705658941443, 46775468038, 686267039763]
  | 2 => [2559377417, 83784499204, 845157236774, 82959663110, 240239312911, 847864659974, 655842672669, 929759363078, 1095817166854, 1295041167363, 1377617969164, 95579865112, 1182880432150, 425090154504, 816341319709, 1450377543686, 155657895942, 209569841158, 715977130028, 1450921361432, 1121594441733, 1227969462278, 691261931526, 363393581062, 2577703239686, 132571987994, 797625745427, 1409727856678, 104331608071, 330694000651, 2815199346699, 41411739666, 224630341632, 1046366126104, 2133666693142, 1203958317062, 2802073403393, 315633106976, 543372345368, 1211896692743, 1495420174337, 1781445689348, 988932341808, 515025600529, 874660888605, 2784393232386, 355323281443, 501394374662, 4843044865, 17188782097, 1676854427657, 966322290734, 1189653774385, 1562796032006, 2394467598342, 2047195676724]
  | _ => []
def Sd1_1_cpT_L6 : Nat → List Nat
  | 0 => [480688078854, 592159572098, 749570490497, 503655694342, 109114753101, 647476740125, 441643630618, 754751701005, 783507849355, 248414076934, 627358367821, 18399756324, 291609903153, 438880567304, 59139948594, 336333963375, 468253606010, 229122506758, 235729649762, 30189158460, 871042449430, 420106928248, 141285720070, 419553738830, 770413559877, 780917735430, 789819031607, 267039932520, 411107786826, 120094392323, 164626563101, 263658864743, 335658352669, 802803548241, 1061940297757, 99070246918, 3639607353, 1063553728534, 379106361461, 458889166854, 556375801932, 235827494941, 953835126866, 85224783901, 664605032548, 1783169080, 10619977787, 122060865615, 962801041417, 686022328326, 233971777565, 267040129102, 304550183013, 507161280534, 215828660228, 585383673862, 554881646596, 627713310774, 921520570381, 89391890434, 401460297802, 88282038340, 133156306949, 281926500409]
  | 1 => [26370572292, 68657545221, 270522449926, 571447574648, 138363928649, 389308874818, 142827651101, 356579803144, 79141994497, 103783596107, 178660507734, 407005167699, 654928707672, 802370813981, 551481835645, 753983422519, 228864491571, 120138694680, 583450361868, 759312613447, 521976086550, 27673624588, 214039986205, 634520797213, 735575736326, 70614712384, 368600612979, 497518837843, 7226261509, 64920616989, 433429610534, 593381294211, 659080871945, 825570033778, 171635834965, 449830715460, 840020328512, 339684360289, 587217567873, 386172321894, 374504292376, 1066906812424, 142025228345, 620984532998, 385206255697, 29505224710, 270639628317, 679247347718, 863099551886, 49576869917, 52892270621, 63420301320, 283409711116, 402328649734, 517755568157, 665376915485, 295199703049, 777472245782, 11603476483, 435572965381, 461688864882, 46714454076, 364431278136, 475719925789]
  | 2 => [977954340924, 476139159616, 557827948559, 612532420637, 54078930952, 123732492351, 407918149640, 537082986525, 219674509336, 476755001350, 615780712559, 570643709960, 41123774473, 194772009054, 395536433210, 323303505974, 17345937413, 97050493002, 524417564678, 390167265286, 190984290354, 277610037249, 385601765451, 1040982343686, 63895306246, 791469293625, 878869545092, 237378273309, 351043452934, 507184414777, 68180443167, 27777957917, 96600981577, 105056567302, 155074887702, 579037036605, 631790501910, 677194956829, 1037108838408, 72068104202, 495956656157, 164648845395, 613165760600, 878880096337, 323199893613, 925485498406, 1030470303876, 246180544517, 969792946268, 115135938566, 454956089350, 679868563580, 838464831562, 211558793252, 240952147997, 586346659968, 761913933853, 75251580994, 826073022488, 298671407110, 437656223780, 988357329039, 734794743823, 267909333014]
  | 3 => [301787840518, 492045664285, 1051596226614, 47036760126, 62150213687, 610466201714, 990457298950, 47985852445, 45880442937, 153163857949, 392397979654, 270848622598, 445526376505, 142849933393, 154283474955, 171735580678, 141239713852, 546134818824, 717612580893, 537293684765, 736352206927, 787608633401, 119643373579, 364756992055, 715294703710, 118989455360, 155732148302, 259797811302, 463331917846, 843826200645, 735598018620, 168618950740, 245575450630, 412958916616, 816665919554, 170984210436, 61816111165, 92259680326, 84849459265, 394252779529, 274027249770, 214833823835, 347940126800, 921984761861, 36098146359, 124417802269, 304739057713, 423727464505, 743375503462, 766005608453, 1145424117766, 364604031090, 358548111417, 521398714492, 615230603314, 618266951709, 569981272086, 35584868358, 488687599709, 176642195539, 214137831520, 59848720447, 264246984725, 552149647366]
  | 4 => [980070105094, 701911990320, 535725211669, 4697751610, 56183029796, 113888919581, 666046627973, 93306355741, 119896539214, 213267841030, 368027697265, 747446206514, 1037838975005, 172661080128, 96229720136, 188781756507, 505765560434, 116606107703, 142820442163, 875493392390, 349467836438, 831205146653, 277832138781, 585860055062, 699503149110, 405637103624, 695128752130, 653726449700, 741381046321, 125557604381, 237083361379, 639559729176, 603474231374, 112782671880, 307355713590, 427374215228, 1098672570374, 255446876261, 673957806109, 43564531717, 771681943690, 481758543896, 751161770013, 183214276614, 747591368764, 410575765562, 466503794763, 39143079938, 188207595610, 736241778692, 1028177788934, 145280794672, 183502241852, 320516915308, 399293546505, 901702221828, 563180470277, 79227846711, 275678560280, 708252336134, 993735606396, 995365552177, 451451224130, 454827245642]
  | 5 => [810262265997, 326928760856, 584009252935, 351677841430, 657939038214, 864207306753, 230985760774, 617726083073, 677335728257, 945645682737, 329822240878, 468054376457, 843493539864, 19333971997, 128944242744, 194217312349, 343518806129, 722937315378, 283899789334, 636964175929, 889034178614, 214340927538, 582289522815, 636335161403, 148630863954, 239449538660, 553422553094, 184230871114, 282388791325, 537821052932, 730905706546, 223198576714, 176413868109, 179429048408, 201990602847, 243407716378, 301471498269, 397856866379, 438618095693, 36696424451, 113975951389, 666795049043, 154449608730, 107630297164, 390930169865, 30472208413, 577188593732, 888276516870, 382593073181, 383039373430, 433028333634, 826598424691, 105230303293, 562210340929, 794181369862, 803073097868, 284890169438, 521820110861, 147175702559, 620972998662, 93035233351, 162285420566, 32070500413, 232430043233]
  | 6 => [576075923506, 189610262620, 522205069327, 77489438742, 1032629780509, 474524024834, 762072531081, 612200611909, 268063342658, 385947598931, 141766230017, 440886493189, 726534455430, 773798690882, 434207850552, 181194457177, 454296404018, 201399664706, 957451272241, 440282841155, 83069763613, 91244658757, 85320990726, 410627539063, 447055921176, 292678598685, 400366174234, 471776428092, 495143944216, 539159035933, 134089080854, 136636727376, 269293715561, 534380019830, 692324532253, 7769227290, 42908581924, 463389392904, 605106536580, 71236321345, 422611779590, 183307993094, 202288070661, 242691801117, 299466620978, 844544475165, 871560314886, 254508466184, 731840708743, 254810980358, 93476945931, 970855088134, 288213368861, 491855806587, 1041710645362, 7721385999, 76401672259, 119555489856, 137663610935, 255158255691, 348569337939, 407779934237, 733149266056, 75687002141]
  | 7 => [871465091077, 141920632838, 368109289574, 51043303448, 236839043076, 450855239801, 654228389979, 71318962182, 317875814415, 586946969622, 711582613535, 1083036336157, 99508224008, 354738962437, 369845076084, 559454945382, 99981197318, 138926227461, 294479003755, 246296936470, 339607945328, 572877176958, 681029664879, 291107110941, 670525620253, 549521915933, 677829476466, 831218843653, 47025225734, 80615374850, 179129942103, 396211388462, 850429280325, 449399816306, 77675495474, 178537955354, 281391726621]
  | _ => []
def Sd1_1_cpT_L7 : Nat → List Nat
  | 0 => [420888379421, 865726038045, 384963969091, 693555560515, 1009197449325, 17214603410, 351305793542, 433665343494, 973528039430, 1207850041497, 199763755065, 369887608899, 685529497709, 30875386003, 117999140888, 150497132693, 407013031965, 301610958877, 911609168025, 785932877906, 1219904929874, 152905252921, 157453123589, 930800336989, 1089085505680, 499313213559, 599408771154, 33512161309, 462264926290, 1174664773789, 351127404566, 140025724950, 187924086806, 708238114840, 344404918416, 352849952912, 969617440790, 223861669965, 322481422360, 182094397469, 1265191288983, 526619050048, 623095775377, 108130926744, 128144375839, 285437919296, 413425008644, 497905565725, 552968585354, 867834527896, 958661197853, 144732454943, 407122870427, 185403834520, 43999428637, 474767556735, 1056339722387, 962293399581, 170265608250, 5618008209, 124366094393, 715473092764, 1080500224022, 610131836949]
  | 1 => [622044643410, 75099472016, 77788938390, 116356546711, 225503805585, 616355528730, 69799968916, 730877853781, 97713782851, 293148491843, 171869667357, 1221071405194, 989213360157, 888900222998, 167112867985, 420916887637, 725696905238, 60141076561, 68586111057, 209209786397, 217882886173, 959721439256, 892532424863, 729329106973, 853894430744, 852065976439, 37671141461, 144100425882, 645903745026, 935985807417, 1139596460185, 102108692502, 404698169401, 813288456198, 292169580693, 1051042185298, 69334794289, 525682147352, 649535946903, 725113176086, 706107146264, 751164588187, 759609622683, 26094403606, 391818641522, 155744141341, 320634814513, 325867995287, 560630661202, 743259242578, 914824298505, 836698570781, 713897541690, 733495296076, 569545523345, 577990557841, 1321549496377, 915451871390, 930114896028, 1401936871538, 1039697641612, 311305699354, 407357096080, 244972257337]
  | 2 => [352434257942, 846767652870, 1016891506815, 1413926813725, 987906703366, 237786103816, 327666368650, 555495391358, 603734278166, 682732027926, 207509454988, 1158940393539, 32738770966, 171898175643, 572088778773, 579076161617, 1172256784410, 241418305682, 623503081478, 835272441923, 697150603411, 350293983370, 324652499091, 439165517962, 654543093827, 97078083651, 589381828629, 523941118105, 663035510938, 815836496022, 660843200541, 669516300317, 80346480646, 92619604044, 286433280067, 200273166489, 85537063063, 161395834886, 120330322057, 721967448146, 74910203962, 322531098781, 919886757955, 123565637781, 164305829912, 309671493788, 1235528646765, 123093254225, 233148383263, 378810597458, 477621190765, 561685397581, 49026695277, 1041770217554, 1149279862813, 182109077651, 1157740560408, 1289370992785, 294475399282, 607377555513, 771369992216, 785244029066, 1012264075346, 260181852245]
  | 3 => [9883811980, 458564173881, 944789389465, 164209360981, 489003155594, 205437272088, 1381748310172, 1421318684678, 76707201171, 115823476849, 489741090837, 914751488064, 302754824311, 371784286284, 540484305040, 178025070742, 782057799709, 790730899485, 1059198402637, 1032921809054, 550197264460, 804067672086, 808805925002, 1273897680925, 385281425563, 334462124184, 526677508117, 868135010330, 1217672773654, 344533696657, 1007128805502, 63744638998, 659142869132, 891668332573, 87164387350, 291158425658, 3517317142, 483473948694, 1183425298558, 48167977104, 149130575930, 157575610426, 157750722609, 1081223544899, 445961273496, 235220959341, 348871000131, 487106150429, 818318606342, 629407416472, 668927590545, 984569479317, 375571218458, 27413315666, 991066980376, 882310054044, 995097378971, 531088080905, 1173600862290, 11956387922, 305487085625, 459388944433, 949954740306, 185308807174]
  | 4 => [621128974365, 814620475416, 1130464804941, 761304907932, 238781464578, 950461005981, 351962202267, 432736632854, 823015374877, 564704313373, 136261402645, 242413666455, 872234942466, 1148302852118, 109544407062, 780357468182, 429459964051, 596740800518, 1215132270701, 710357090361, 875867144343, 61234151488, 273604018330, 326373015628, 1151935053853, 376876040242, 716990447754, 83502956629, 161243201686, 323075702930, 1275896266890, 1245351379025, 85443412095, 159823298581, 361511321622, 153611468926, 577295876236, 414092558365, 668065660986, 867099672584, 1119927926851, 75760795797, 330407804952, 822548824088, 454927646875, 765596139601, 1234796806300, 143405482093, 196942561407, 564510392342, 870731874450, 208233365561, 380388704383, 169335980056, 334299398226, 1309210837059, 273308582033, 540115992582, 1329812602882, 10631446610, 15323496515, 382891327602, 388509532184, 80308142104]
  | 5 => [116818837657, 414451368094, 76793511960, 198769639491, 344331583510, 785374183579, 1256427356189, 345886687390, 1033571729410, 1399340990470, 212082753594, 1401588154450, 525785169949, 750272315545, 1321954836509, 301478379544, 1113082298477, 1037203931287, 571500068870, 1016337727494, 274826068044, 624907976785, 101335105674, 363137728541, 1119756550263, 545409007645, 1121163280460, 246780199039, 270184480912, 183400988701, 436255719509, 363135120, 104160624785, 112605659281, 708867326106, 1407880986738, 419802513557, 428247548053, 68007821333, 263839613084, 410784563226, 936551972978, 170411163730, 1252193861663, 1088990543901, 1440966049868, 65161134147, 566582968447, 626913640469, 724082032787, 745137045617, 622410530873, 123200143510, 196537942172, 204982976668, 13582336008, 414121066643, 421825282077, 1028929290380]
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [901075042326, 10556088320026, 17663407226957, 5801884909592, 18630968475725, 454220447821, 1022773624909, 12317901324314, 873062072346, 2767633973270, 19150891384858, 2811388559386, 6572009652250, 6886394757197, 6708110688333, 24280816943126, 23928995053594]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 4, 7, 8, 10, 10, 12, 14, 15, 17, 17, 18, 22, 25, 28]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 0, 3, 3, 6, 10, 11, 12, 12, 13, 16, 19, 19, 20, 23, 24, 26, 30, 32, 36, 38, 39, 43, 50, 50, 52, 55, 58, 60, 64, 65, 68, 70, 70, 72, 75, 76, 77, 79, 80, 83, 83, 85, 88, 90, 93, 94, 97, 99, 100, 101, 102, 102, 104, 104, 105, 109, 112, 114, 116, 120, 121, 123, 124]
  | 1 => [125, 126, 128, 131, 134, 139, 141, 141, 141, 144, 148, 150, 151, 152, 153, 156, 159, 163, 163, 165, 167, 170, 170, 171, 174, 176, 179, 183, 184, 184]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 3, 4, 4, 4, 6, 9, 9, 9, 11, 14, 15, 17, 19, 21, 22, 26, 27, 29, 35, 36, 38, 41, 43, 45, 49, 49, 50, 51, 51, 54, 56, 59, 61, 63, 64, 66, 66, 68, 70, 72, 76, 78, 80, 81, 84, 85, 89, 92, 92, 93, 97, 98, 98, 101, 103, 103, 103, 104, 104, 106, 108, 109, 111]
  | 1 => [113, 115, 120, 122, 125, 129, 132, 136, 136, 139, 140, 143, 144, 147, 147, 148, 152, 155, 155, 158, 159, 159, 167, 169, 170, 172, 175, 177, 177, 178, 180, 180, 181, 185, 187, 190, 191, 191, 194, 195, 195, 199, 200, 203, 205, 208, 210, 211, 212, 214, 217, 222, 223, 227, 228, 230, 231, 231, 232, 233, 234, 236, 238, 238]
  | 2 => [238, 243, 244, 245, 248, 249, 251, 253, 253, 257, 258, 259, 263, 265, 269, 270, 270, 273, 274, 276, 278, 280, 281, 281, 283, 285, 288, 289, 290, 293, 295, 297, 299, 299, 299, 301, 303, 307, 309, 309, 312, 313, 317, 318, 321, 323, 326, 330, 333, 334, 338, 340, 341, 341, 344, 347, 350, 351, 352, 359, 362, 363, 365, 368]
  | 3 => [368, 372, 376, 378, 380, 382, 385, 387, 389, 391, 392, 394, 398, 399, 401, 403, 403, 404, 404, 404, 406, 407, 409, 414, 419, 423, 425, 431, 433, 434, 436, 439, 439, 442, 442, 447, 449, 451, 455, 456, 460, 464, 467, 471, 471, 473, 473, 476, 481, 481, 482, 485]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 2, 4, 5, 10, 12, 13, 16, 17, 19, 21, 25, 27, 29, 30, 31, 33, 34, 37, 39, 39, 39, 41, 41, 43, 51, 52, 53, 54, 57, 58, 59, 63, 65, 70, 72, 74, 76, 77, 78, 81, 81, 83, 86, 87, 89, 90, 91, 92, 94, 95, 98, 100, 102, 104, 107, 109, 115, 116, 116, 118, 118, 121, 123]
  | 1 => [124, 125, 125, 125, 127, 129, 132, 133, 135, 138, 140, 140, 145, 148, 149, 150, 153, 155, 158, 160, 163, 164, 166, 168, 170, 171, 175, 175, 178, 180, 183, 186, 186, 191, 192, 193, 193, 195, 197, 199, 200, 204, 207, 211, 212, 216, 217, 217, 221, 223, 226, 228, 231, 232, 234, 236, 237, 241, 243, 244, 245, 247, 249, 251]
  | 2 => [255, 259, 260, 262, 265, 266, 266, 266, 269, 270, 272, 275, 275, 277, 281, 283, 283, 286, 287, 288, 290, 291, 293, 294, 297, 300, 303, 304, 306, 307, 309, 309, 312, 315, 315, 319, 322, 327, 329, 330, 332, 335, 337, 338, 338, 340, 342, 345, 346, 347, 349, 351, 356, 358, 362, 364, 366, 371, 372, 372, 375, 376, 379]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 3, 5, 5, 5, 8, 11, 14, 16, 17]
  | _ => []
def Sd1_1_cbT : Nat → Nat → List Nat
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
  | 0 => checkCutEntry dom_d3_3 roots_d3_3 8 s ws hint
  | 1 => checkCutEntry dom_d5_5 roots_d5_5 8 s ws hint
  | 2 => checkCutEntry dom_d17_17 roots_d17_17 7 s ws hint
  | 3 => checkCutEntry dom_d33_33 roots_d33_33 7 s ws hint
  | 4 => checkCutEntry dom_d21_21 roots_d21_21 5 s ws hint
  | 5 => checkCutEntry dom_d35_35 roots_d35_35 5 s ws hint
  | 6 => checkCutEntry dom_d25_25 roots_d25_25 5 s ws hint
  | 7 => checkCutEntry dom_d57_57 roots_d57_57 4 s ws hint
  | 8 => checkCutEntry dom_d65_65 roots_d65_65 6 s ws hint
  | 9 => checkCutEntry dom_d97_97 roots_d97_97 4 s ws hint
  | 10 => checkCutEntry dom_d13_13 roots_d13_13 5 s ws hint
  | 11 => checkCutEntry dom_d81_81 roots_d81_81 4 s ws hint
  | 12 => checkCutEntry dom_d7_7 roots_d7_7 7 s ws hint
  | 13 => checkCutEntry dom_d19_19 roots_d19_19 5 s ws hint
  | 14 => checkCutEntry dom_d69_69 roots_d69_69 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_5 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_33 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d57_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d65_65 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_97 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d13_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d81_81 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d7_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d69_69 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := [[((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((4294901760 * 18446744073709551616 + 4294901760), 16)]]
theorem Sd1_1_symsG_ok : Sd1_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d1_1 == dom_d1_1) && (applyMoves ms Sd1_1_goalM == Sd1_1_goalM)) = true := by decide +kernel
def Sd1_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd1_1_xsG : List Nat := []
def Sd1_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd1_1_symsG cz (hk 0 cz)
def Sd1_1_oriC (zs : List Nat) : List Nat := capply dom_d1_1 Sd1_1_goalM (csel (ckeys Sd1_1_xsG Sd1_1_goalM zs) Sd1_1_netG) zs
def Sd1_1_ori (zs : List Nat) : List Nat := Sd1_1_oriP (Sd1_1_oriC zs)
theorem Sd1_1_ori_ok {u ys} (h : RunD dom_d1_1 Sd1_1_goalM u ys) : RunD dom_d1_1 Sd1_1_goalM u (Sd1_1_ori ys) :=
  pickMin_runD 0 (Sd1_1_oriC ys) (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h) Sd1_1_symsG (Sd1_1_oriC ys) (hk 0 (Sd1_1_oriC ys)) Sd1_1_symsG_ok (capply_runD (csel (ckeys Sd1_1_xsG Sd1_1_goalM ys) Sd1_1_netG) ys h)
def Sd1_1_Z (s : Nat) := bar dom_d1_1 Sd1_1_goalM Sd1_1_pairsG Sd1_1_r1sG Sd1_1_r2sG Sd1_1_mpG Sd1_1_SD Sd1_1_SS Sd1_1_NN Sd1_1_htAt Sd1_1_idxH Sd1_1_ori 0 Sd1_1_pool6G Sd1_1_cutHitH s
theorem Sd1_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 0 i = true := by omega
theorem Sd1_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 1 i = true := by omega
theorem Sd1_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 2 i = true := by omega
theorem Sd1_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 3 i = true := by omega
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd1_1_Z 4 i = true := by omega
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 4 16 = true := by decide +kernel
theorem Sd1_1_z5_5 : span (Sd1_1_Z 5) 3 20 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 23 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 12 then (if h1 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else (if h2 : i < 8 then span_ok Sd1_1_z5_1 i (by omega) (by omega) else span_ok Sd1_1_z5_2 i (by omega) (by omega))) else (if h1 : i < 16 then span_ok Sd1_1_z5_3 i (by omega) (by omega) else (if h2 : i < 20 then span_ok Sd1_1_z5_4 i (by omega) (by omega) else span_ok Sd1_1_z5_5 i (by omega) (by omega))))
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
theorem Sd1_1_z6_14 : span (Sd1_1_Z 6) 3 56 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 59 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 28 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_1_z6_1 i (by omega) (by omega) else span_ok Sd1_1_z6_2 i (by omega) (by omega))) else (if h2 : i < 20 then (if h3 : i < 16 then span_ok Sd1_1_z6_3 i (by omega) (by omega) else span_ok Sd1_1_z6_4 i (by omega) (by omega)) else (if h3 : i < 24 then span_ok Sd1_1_z6_5 i (by omega) (by omega) else span_ok Sd1_1_z6_6 i (by omega) (by omega)))) else (if h1 : i < 44 then (if h2 : i < 36 then (if h3 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else span_ok Sd1_1_z6_8 i (by omega) (by omega)) else (if h3 : i < 40 then span_ok Sd1_1_z6_9 i (by omega) (by omega) else span_ok Sd1_1_z6_10 i (by omega) (by omega))) else (if h2 : i < 52 then (if h3 : i < 48 then span_ok Sd1_1_z6_11 i (by omega) (by omega) else span_ok Sd1_1_z6_12 i (by omega) (by omega)) else (if h3 : i < 56 then span_ok Sd1_1_z6_13 i (by omega) (by omega) else span_ok Sd1_1_z6_14 i (by omega) (by omega)))))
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
theorem Sd1_1_z7_12 : span (Sd1_1_Z 7) 3 48 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 51 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 24 then (if h1 : i < 12 then (if h2 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else (if h3 : i < 8 then span_ok Sd1_1_z7_1 i (by omega) (by omega) else span_ok Sd1_1_z7_2 i (by omega) (by omega))) else (if h2 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else (if h3 : i < 20 then span_ok Sd1_1_z7_4 i (by omega) (by omega) else span_ok Sd1_1_z7_5 i (by omega) (by omega)))) else (if h1 : i < 36 then (if h2 : i < 28 then span_ok Sd1_1_z7_6 i (by omega) (by omega) else (if h3 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else span_ok Sd1_1_z7_8 i (by omega) (by omega))) else (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_1_z7_9 i (by omega) (by omega) else span_ok Sd1_1_z7_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_1_z7_11 i (by omega) (by omega) else span_ok Sd1_1_z7_12 i (by omega) (by omega)))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 3 8 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 11 → Sd1_1_Z 8 i = true := fun i _ hi =>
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 114, 115)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_112372__k11_aux

theorem PEqualNP.Outside.V_meta_112372__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336257282244550984535359302068785381376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336257282244550984535359302068785381376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112372__k11_aux.upper, PEqualNP.Outside.V_meta_112372__k11_aux.lower⟩
