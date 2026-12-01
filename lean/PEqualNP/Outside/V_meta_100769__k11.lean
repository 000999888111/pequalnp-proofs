import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100769__k11_aux

def tabT : ℕ := 0xfffffffffffcf0f0 * 2 ^ 64 + 0xffccecccffc0a000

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

def dom_d43_3 : Nat := (8913032 * 18446744073709551616 + 8913032)
set_option maxRecDepth 100000 in
def roots_d43_3 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd43_3_pairsG : List (Nat × Nat) := [(7, 23), (7, 71), (19, 23), (19, 83), (67, 71), (67, 83)]
set_option maxRecDepth 100000 in
def Sd43_3_r1sG : List Nat := [7, 7, 19, 19, 67, 67]
set_option maxRecDepth 100000 in
def Sd43_3_r2sG : List Nat := [23, 71, 23, 83, 71, 83]
def Sd43_3_mpG : Nat := 2 ^ 6 - 1
set_option maxRecDepth 100000 in
def Sd43_3_pool6G : List Nat := []
def Sd43_3_xsM : List Nat := roots_d43_3.map (· &&& dom_d43_3)
def Sd43_3_goalM : Nat := goalT &&& dom_d43_3
def Sd43_3_NN : Nat → Nat
  | 2 => 1
  | 3 => 1
  | _ => 0
def Sd43_3_dictT : Nat → List Nat
  | 0 => [(8388736 * 18446744073709551616 + 8388736), (8912896 * 18446744073709551616 + 8912896), (8913032 * 18446744073709551616 + 0)]
  | _ => []
def Sd43_3_wireAt (i : Nat) : Nat := (Sd43_3_dictT (i / 64)).getD (i % 64) 0
def Sd43_3_stT_L2 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_3_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2]]
  | _ => []
def Sd43_3_stT : Nat → Nat → List (List Nat)
  | 2 => Sd43_3_stT_L2
  | 3 => Sd43_3_stT_L3
  | _ => fun _ => []
def Sd43_3_SS (s j : Nat) : List Nat := ((Sd43_3_stT s (j / 64)).getD (j % 64) []).map Sd43_3_wireAt
def Sd43_3_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd43_3_SS s j).map (fun w => (w, projBit Sd43_3_r1sG w, projBit Sd43_3_r2sG w))
theorem Sd43_3_SD_eq (s j : Nat) :
    Sd43_3_SD s j = (Sd43_3_SS s j).map (fun w => (w, projBit Sd43_3_r1sG w, projBit Sd43_3_r2sG w)) := rfl
def Sd43_3_htAt (s i : Nat) : Nat := hk 0 (Sd43_3_SS s i)
def Sd43_3_BM : Nat → Nat
  | 2 => 2
  | 3 => 2
  | _ => 1
def Sd43_3_btT_L2 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd43_3_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd43_3_btT : Nat → Nat → List Nat
  | 2 => Sd43_3_btT_L2
  | 3 => Sd43_3_btT_L3
  | _ => fun _ => []
def Sd43_3_btAt (s b : Nat) : Nat := (Sd43_3_btT s (b / 64)).getD (b % 64) 0
def Sd43_3_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd43_3_htAt s) (Sd43_3_NN s) h1 4 (Sd43_3_btAt s (h1 % Sd43_3_BM s))
def Sd43_3_idx (s : Nat) (zs : List Nat) : Nat := Sd43_3_idxH s (hk 0 zs)
def Sd43_3_hdT : Nat → List (Nat × Nat)
  | _ => []
def Sd43_3_CM : Nat → Nat
  | _ => 1
def Sd43_3_cpT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_3_cbT : Nat → Nat → List Nat
  | _ => fun _ => []
def Sd43_3_cbAt (s b : Nat) : Nat := (Sd43_3_cbT s (b / 64)).getD (b % 64) 0
def Sd43_3_cpAt (s i : Nat) : Nat := (Sd43_3_cpT s (i / 64)).getD (i % 64) 0
def Sd43_3_cvAt (k : Nat) : Nat :=
  let e := (Sd43_3_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd43_3_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def Sd43_3_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd43_3_cpAt s) (fun k => Sd43_3_checkCutByIdx s ws (Sd43_3_cvAt k)) (h1 / Sd43_3_CM s) 12
    (Sd43_3_cbAt s (h1 % Sd43_3_CM s)) (Sd43_3_cbAt s (h1 % Sd43_3_CM s + 1))
def Sd43_3_cutHit (s : Nat) (ws : List Nat) : Bool := Sd43_3_cutHitH s (hk 0 ws) ws
theorem Sd43_3_cutHitH_sound {u ys} (h : Sd43_3_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d43_3 Sd43_3_goalM u ys := by
  unfold Sd43_3_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd43_3_checkCutByIdx u ys (Sd43_3_cvAt k) = true := hk1
  unfold Sd43_3_checkCutByIdx at hc
  split at hc
  · contradiction
theorem Sd43_3_cutHit_sound {u ys} (h : Sd43_3_cutHit u ys = true) : ¬ RunD dom_d43_3 Sd43_3_goalM u ys := Sd43_3_cutHitH_sound h
def Sd43_3_symsG : List (List (Nat × Nat)) := []
theorem Sd43_3_symsG_ok : Sd43_3_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d43_3 == dom_d43_3) && (applyMoves ms Sd43_3_goalM == Sd43_3_goalM)) = true := by decide +kernel
def Sd43_3_netG : List (Nat × Nat × Nat × Nat) := [(0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12), (1, 2, 18446462603027742720, 48), (0, 1, (264913582878960 * 18446744073709551616 + 264913582878960), 12)]
set_option maxRecDepth 100000 in
def Sd43_3_xsG : List Nat := [(8388736 * 18446744073709551616 + 8388736), (8912896 * 18446744073709551616 + 8912896), (8913032 * 18446744073709551616 + 0)]
def Sd43_3_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd43_3_symsG cz (hk 0 cz)
def Sd43_3_oriC (zs : List Nat) : List Nat := capply dom_d43_3 Sd43_3_goalM (csel (ckeys Sd43_3_xsG Sd43_3_goalM zs) Sd43_3_netG) zs
def Sd43_3_ori (zs : List Nat) : List Nat := Sd43_3_oriP (Sd43_3_oriC zs)
theorem Sd43_3_ori_ok {u ys} (h : RunD dom_d43_3 Sd43_3_goalM u ys) : RunD dom_d43_3 Sd43_3_goalM u (Sd43_3_ori ys) :=
  pickMin_runD 0 (Sd43_3_oriC ys) (capply_runD (csel (ckeys Sd43_3_xsG Sd43_3_goalM ys) Sd43_3_netG) ys h) Sd43_3_symsG (Sd43_3_oriC ys) (hk 0 (Sd43_3_oriC ys)) Sd43_3_symsG_ok (capply_runD (csel (ckeys Sd43_3_xsG Sd43_3_goalM ys) Sd43_3_netG) ys h)
def Sd43_3_Z (s : Nat) := bar dom_d43_3 Sd43_3_goalM Sd43_3_pairsG Sd43_3_r1sG Sd43_3_r2sG Sd43_3_mpG Sd43_3_SD Sd43_3_SS Sd43_3_NN Sd43_3_htAt Sd43_3_idxH Sd43_3_ori 0 Sd43_3_pool6G Sd43_3_cutHitH s
theorem Sd43_3_z0 : ∀ i, 0 ≤ i → i < 0 → Sd43_3_Z 0 i = true := by omega
theorem Sd43_3_z1 : ∀ i, 0 ≤ i → i < 0 → Sd43_3_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_3_z2 : ∀ i, 0 ≤ i → i < 1 → Sd43_3_Z 2 i = true :=
  span_ok (by decide +kernel : span (Sd43_3_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_3_z3 : ∀ i, 0 ≤ i → i < 1 → Sd43_3_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd43_3_Z 3) 1 0 = true)
theorem Sd43_3_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd43_3_NN s, Sd43_3_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd43_3_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_3_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_3_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd43_3_z3 i (Nat.zero_le i) hi
def Sd43_3_RootG (s : Nat) : Bool :=
  scr dom_d43_3 Sd43_3_goalM s Sd43_3_pool6G Sd43_3_xsM || Sd43_3_cutHit s (Sd43_3_ori Sd43_3_xsM) || found Sd43_3_SS Sd43_3_NN Sd43_3_idx s (Sd43_3_ori Sd43_3_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd43_3_rootChecked : span Sd43_3_RootG 2 2 = true := by decide +kernel
theorem Sd43_3_proper_failG : ∀ zs ∈ Sd43_3_xsM.sublists, zs ≠ Sd43_3_xsM → unorientedCov Sd43_3_pairsG zs = false := by decide +kernel
theorem Sd43_3_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d43_3 Sd43_3_goalM s Sd43_3_xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok Sd43_3_rootChecked s hmin (by omega)
  unfold Sd43_3_RootG at hr
  rw [scr_no Sd43_3_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd43_3_cutHit_sound hcut (Sd43_3_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd43_3_SD_eq (by decide +kernel) Sd43_3_ori_ok Sd43_3_cutHitH_sound Sd43_3_checked s hs _ hf.1 (Run.perm hf.2 (Sd43_3_ori_ok h))
theorem Sd43_3_noCircuit : Lower dom_d43_3 roots_d43_3 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd43_3_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd43_3_proper_failG Sd43_3_noRunFull
theorem low_d43_3 : Lower dom_d43_3 roots_d43_3 goalT 4 := Sd43_3_noCircuit

def dom_d35_3 : Nat := (2290649224 * 18446744073709551616 + 2290649224)
set_option maxRecDepth 100000 in
def roots_d35_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d35_3 : Lower dom_d35_3 roots_d35_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2281736192 * 18446744073709551616 + 2281736192), 7, 15)] (by decide +kernel) (by decide +kernel) low_d43_3

def dom_d57_17 : Nat := (11141120 * 18446744073709551616 + 11141120)
set_option maxRecDepth 100000 in
def roots_d57_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 6 0]

def isoMv_d57_17 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d57_17 : Lower dom_d43_3 roots_d43_3 (applyMoves isoMv_d57_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d43_3
theorem low_d57_17 : Lower dom_d57_17 roots_d57_17 goalT 4 :=
  lower_iso isoMv_d57_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d57_17

def dom_d49_17 : Nat := (2863267840 * 18446744073709551616 + 2863267840)
set_option maxRecDepth 100000 in
def roots_d49_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

theorem low_d49_17 : Lower dom_d49_17 roots_d49_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2852126720 * 18446744073709551616 + 2852126720), 17, 25)] (by decide +kernel) (by decide +kernel) low_d57_17

def dom_d41_1 : Nat := (11141290 * 18446744073709551616 + 11141290)
set_option maxRecDepth 100000 in
def roots_d41_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

theorem low_d41_1 : Lower dom_d41_1 roots_d41_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((8913032 * 18446744073709551616 + 8913032), 21, 23)] (by decide +kernel) (by decide +kernel) low_d43_3

def dom_d99_3 : Nat := 2290649224
set_option maxRecDepth 100000 in
def roots_d99_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def isoMv_d99_3 : List (Nat × Nat) := [((280375465148160 * 18446744073709551616 + 280375465148160), 8), (18374966859414961920, 56), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d99_3 : Lower dom_d43_3 roots_d43_3 (applyMoves isoMv_d99_3 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d43_3
theorem low_d99_3 : Lower dom_d99_3 roots_d99_3 goalT 4 :=
  lower_iso isoMv_d99_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d99_3

def dom_d97_1 : Nat := 2863311530
set_option maxRecDepth 100000 in
def roots_d97_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

theorem low_d97_1 : Lower dom_d97_1 roots_d97_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(2290649224, 21, 23)] (by decide +kernel) (by decide +kernel) low_d99_3

def dom_d33_1 : Nat := (2863311530 * 18446744073709551616 + 2863311530)
set_option maxRecDepth 100000 in
def roots_d33_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def Sd33_1_pairsG : List (Nat × Nat) := [(5, 13), (5, 69), (7, 15), (7, 23), (7, 71), (9, 13), (9, 25), (11, 15), (11, 27), (17, 25), (19, 23), (19, 27), (19, 83), (21, 23), (21, 29), (21, 85), (65, 69), (67, 71), (67, 83), (73, 77), (73, 89), (75, 79), (75, 91), (81, 83), (81, 85), (81, 89)]
set_option maxRecDepth 100000 in
def Sd33_1_r1sG : List Nat := [5, 5, 7, 7, 7, 9, 9, 11, 11, 17, 19, 19, 19, 21, 21, 21, 65, 67, 67, 73, 73, 75, 75, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd33_1_r2sG : List Nat := [13, 69, 15, 23, 71, 13, 25, 15, 27, 25, 23, 27, 83, 23, 29, 85, 69, 71, 83, 77, 89, 79, 91, 83, 85, 89]
def Sd33_1_mpG : Nat := 2 ^ 26 - 1
set_option maxRecDepth 100000 in
def Sd33_1_pool6G : List Nat := []
def Sd33_1_xsM : List Nat := roots_d33_1.map (· &&& dom_d33_1)
def Sd33_1_goalM : Nat := goalT &&& dom_d33_1
def Sd33_1_NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def Sd33_1_dictT : Nat → List Nat
  | 0 => [(168430090 * 18446744073709551616 + 168430090), (2290649224 * 18446744073709551616 + 2290649224), (2852170240 * 18446744073709551616 + 2852170240), (2863267840 * 18446744073709551616 + 2863267840), (2863311530 * 18446744073709551616 + 0), (2694881440 * 18446744073709551616 + 2694881440)]
  | _ => []
def Sd33_1_wireAt (i : Nat) : Nat := (Sd33_1_dictT (i / 64)).getD (i % 64) 0
def Sd33_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [0, 1, 5, 2, 3, 4]]
  | _ => []
def Sd33_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[1, 5, 2, 3, 4]]
  | _ => []
def Sd33_1_stT : Nat → Nat → List (List Nat)
  | 5 => Sd33_1_stT_L5
  | 6 => Sd33_1_stT_L6
  | _ => fun _ => []
def Sd33_1_SS (s j : Nat) : List Nat := ((Sd33_1_stT s (j / 64)).getD (j % 64) []).map Sd33_1_wireAt
def Sd33_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd33_1_SS s j).map (fun w => (w, projBit Sd33_1_r1sG w, projBit Sd33_1_r2sG w))
theorem Sd33_1_SD_eq (s j : Nat) :
    Sd33_1_SD s j = (Sd33_1_SS s j).map (fun w => (w, projBit Sd33_1_r1sG w, projBit Sd33_1_r2sG w)) := rfl
def Sd33_1_htAt (s i : Nat) : Nat := hk 0 (Sd33_1_SS s i)
def Sd33_1_BM : Nat → Nat
  | 5 => 4
  | 6 => 2
  | _ => 1
def Sd33_1_btT_L5 : Nat → List Nat
  | 0 => [0, 0, 2, 2]
  | _ => []
def Sd33_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd33_1_btT : Nat → Nat → List Nat
  | 5 => Sd33_1_btT_L5
  | 6 => Sd33_1_btT_L6
  | _ => fun _ => []
def Sd33_1_btAt (s b : Nat) : Nat := (Sd33_1_btT s (b / 64)).getD (b % 64) 0
def Sd33_1_idxH (s h : Nat) : Nat := nlet h fun h1 => iprobe (Sd33_1_htAt s) (Sd33_1_NN s) h1 4 (Sd33_1_btAt s (h1 % Sd33_1_BM s))
def Sd33_1_idx (s : Nat) (zs : List Nat) : Nat := Sd33_1_idxH s (hk 0 zs)
def Sd33_1_hdT : Nat → List (Nat × Nat)
  | 0 => [(0, 0), (2, 0), (1, 0), (3, 0)]
  | _ => []
def Sd33_1_CM : Nat → Nat
  | 4 => 1
  | 5 => 17
  | _ => 1
def Sd33_1_cpT_L4 : Nat → List Nat
  | 0 => [30764983189504]
  | _ => []
def Sd33_1_cpT_L5 : Nat → List Nat
  | 0 => [10122869932034, 12320106938371, 6732231868416, 8368639836162, 14183469285376, 3823098593280, 6687381323776, 11634144706560, 11223048978434, 15173906726915, 1809704878080, 9584625254402, 12884362199040, 13889001750530, 4675064037377, 5602076524546, 8398682259458, 9834456023043, 16130567241729, 2138677313536, 9057746419715, 14536611201024, 16208662560769, 4341602189313, 4881862885376, 8061444947969, 8281111855105, 8975079243778, 1478991282176, 13958331629568, 2058866524161, 13983075663874]
  | _ => []
def Sd33_1_cpT : Nat → Nat → List Nat
  | 4 => Sd33_1_cpT_L4
  | 5 => Sd33_1_cpT_L5
  | _ => fun _ => []
def Sd33_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd33_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 8, 10, 13, 13, 14, 14, 15, 16, 19, 19, 23, 28, 29, 30, 32]
  | _ => []
def Sd33_1_cbT : Nat → Nat → List Nat
  | 4 => Sd33_1_cbT_L4
  | 5 => Sd33_1_cbT_L5
  | _ => fun _ => []
def Sd33_1_cbAt (s b : Nat) : Nat := (Sd33_1_cbT s (b / 64)).getD (b % 64) 0
def Sd33_1_cpAt (s i : Nat) : Nat := (Sd33_1_cpT s (i / 64)).getD (i % 64) 0
def Sd33_1_cvAt (k : Nat) : Nat :=
  let e := (Sd33_1_hdT (k / 64)).getD (k % 64) (0, 0)
  e.1 ||| (e.2 <<< 60)
def Sd33_1_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_d35_3 roots_d35_3 5 s ws hint
  | 1 => checkCutEntry dom_d49_17 roots_d49_17 5 s ws hint
  | 2 => checkCutEntry dom_d41_1 roots_d41_1 5 s ws hint
  | 3 => checkCutEntry dom_d97_1 roots_d97_1 5 s ws hint
  | _ => false
def Sd33_1_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  nletB h fun h1 => crange (Sd33_1_cpAt s) (fun k => Sd33_1_checkCutByIdx s ws (Sd33_1_cvAt k)) (h1 / Sd33_1_CM s) 12
    (Sd33_1_cbAt s (h1 % Sd33_1_CM s)) (Sd33_1_cbAt s (h1 % Sd33_1_CM s + 1))
def Sd33_1_cutHit (s : Nat) (ws : List Nat) : Bool := Sd33_1_cutHitH s (hk 0 ws) ws
theorem Sd33_1_cutHitH_sound {u ys} (h : Sd33_1_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_d33_1 Sd33_1_goalM u ys := by
  unfold Sd33_1_cutHitH at h
  rw [nletB_eq] at h
  obtain ⟨k, hk1⟩ := crange_sound _ _ _ h
  have hc : Sd33_1_checkCutByIdx u ys (Sd33_1_cvAt k) = true := hk1
  unfold Sd33_1_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d41_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_1 _ hc
  · contradiction
theorem Sd33_1_cutHit_sound {u ys} (h : Sd33_1_cutHit u ys = true) : ¬ RunD dom_d33_1 Sd33_1_goalM u ys := Sd33_1_cutHitH_sound h
def Sd33_1_symsG : List (List (Nat × Nat)) := []
theorem Sd33_1_symsG_ok : Sd33_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d33_1 == dom_d33_1) && (applyMoves ms Sd33_1_goalM == Sd33_1_goalM)) = true := by decide +kernel
def Sd33_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd33_1_xsG : List Nat := []
def Sd33_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd33_1_symsG cz (hk 0 cz)
def Sd33_1_oriC (zs : List Nat) : List Nat := capply dom_d33_1 Sd33_1_goalM (csel (ckeys Sd33_1_xsG Sd33_1_goalM zs) Sd33_1_netG) zs
def Sd33_1_ori (zs : List Nat) : List Nat := Sd33_1_oriP (Sd33_1_oriC zs)
theorem Sd33_1_ori_ok {u ys} (h : RunD dom_d33_1 Sd33_1_goalM u ys) : RunD dom_d33_1 Sd33_1_goalM u (Sd33_1_ori ys) :=
  pickMin_runD 0 (Sd33_1_oriC ys) (capply_runD (csel (ckeys Sd33_1_xsG Sd33_1_goalM ys) Sd33_1_netG) ys h) Sd33_1_symsG (Sd33_1_oriC ys) (hk 0 (Sd33_1_oriC ys)) Sd33_1_symsG_ok (capply_runD (csel (ckeys Sd33_1_xsG Sd33_1_goalM ys) Sd33_1_netG) ys h)
def Sd33_1_Z (s : Nat) := bar dom_d33_1 Sd33_1_goalM Sd33_1_pairsG Sd33_1_r1sG Sd33_1_r2sG Sd33_1_mpG Sd33_1_SD Sd33_1_SS Sd33_1_NN Sd33_1_htAt Sd33_1_idxH Sd33_1_ori 0 Sd33_1_pool6G Sd33_1_cutHitH s
theorem Sd33_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 0 i = true := by omega
theorem Sd33_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 1 i = true := by omega
theorem Sd33_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 2 i = true := by omega
theorem Sd33_1_z3 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 3 i = true := by omega
theorem Sd33_1_z4 : ∀ i, 0 ≤ i → i < 0 → Sd33_1_Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_1_z5 : ∀ i, 0 ≤ i → i < 2 → Sd33_1_Z 5 i = true :=
  span_ok (by decide +kernel : span (Sd33_1_Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_1_z6 : ∀ i, 0 ≤ i → i < 1 → Sd33_1_Z 6 i = true :=
  span_ok (by decide +kernel : span (Sd33_1_Z 6) 1 0 = true)
theorem Sd33_1_checked (s : Nat) (hs : s ≤ 6) : ∀ i < Sd33_1_NN s, Sd33_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd33_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z3 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z4 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z5 i (Nat.zero_le i) hi
  · exact fun i hi => Sd33_1_z6 i (Nat.zero_le i) hi
def Sd33_1_RootG (s : Nat) : Bool :=
  scr dom_d33_1 Sd33_1_goalM s Sd33_1_pool6G Sd33_1_xsM || Sd33_1_cutHit s (Sd33_1_ori Sd33_1_xsM) || found Sd33_1_SS Sd33_1_NN Sd33_1_idx s (Sd33_1_ori Sd33_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd33_1_rootChecked : span Sd33_1_RootG 3 4 = true := by decide +kernel
theorem Sd33_1_proper_failG : ∀ zs ∈ Sd33_1_xsM.sublists, zs ≠ Sd33_1_xsM → unorientedCov Sd33_1_pairsG zs = false := by decide +kernel
theorem Sd33_1_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_d33_1 Sd33_1_goalM s Sd33_1_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok Sd33_1_rootChecked s hmin (by omega)
  unfold Sd33_1_RootG at hr
  rw [scr_no Sd33_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd33_1_cutHit_sound hcut (Sd33_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd33_1_SD_eq (by decide +kernel) Sd33_1_ori_ok Sd33_1_cutHitH_sound Sd33_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd33_1_ori_ok h))
theorem Sd33_1_noCircuit : Lower dom_d33_1 roots_d33_1 goalT 7 :=
  noCircuit_gen (cap := 6) (pairs := Sd33_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd33_1_proper_failG Sd33_1_noRunFull
theorem low_d33_1 : Lower dom_d33_1 roots_d33_1 goalT 7 := Sd33_1_noCircuit

def dom_d11_3 : Nat := (38281180957114504 * 18446744073709551616 + 38281180957114504)
set_option maxRecDepth 100000 in
def roots_d11_3 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d11_3 : Lower dom_d11_3 roots_d11_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((38281180948201472 * 18446744073709551616 + 38281180948201472), 3, 35)] (by decide +kernel) (by decide +kernel) low_d43_3

def dom_d3_3 : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
set_option maxRecDepth 100000 in
def roots_d3_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d3_3 : Lower dom_d3_3 roots_d3_3 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((9799982325021313024 * 18446744073709551616 + 9799982325021313024), 7, 15)] (by decide +kernel) (by decide +kernel) low_d11_3

def dom_d29_17 : Nat := (2814749767761920 * 18446744073709551616 + 2814749767761920)
set_option maxRecDepth 100000 in
def roots_d29_17 : List Nat := [xs256.getD 1 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d29_17 : List (Nat × Nat) := [((868082074056920076 * 18446744073709551616 + 868082074056920076), 2), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((3435973836 * 18446744073709551616 + 3435973836), 30), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)]
theorem lowT_d29_17 : Lower dom_d43_3 roots_d43_3 (applyMoves isoMv_d29_17 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d43_3
theorem low_d29_17 : Lower dom_d29_17 roots_d29_17 goalT 4 :=
  lower_iso isoMv_d29_17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d29_17

def dom_d13_1 : Nat := (2814792717434890 * 18446744073709551616 + 2814792717434890)
set_option maxRecDepth 100000 in
def roots_d13_1 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d13_1 : Lower dom_d13_1 roots_d13_1 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((2814749767761920 * 18446744073709551616 + 2814749767761920), 67, 83)] (by decide +kernel) (by decide +kernel) low_d29_17

def dom_d5_1 : Nat := (723401728380766730 * 18446744073709551616 + 723401728380766730)
set_option maxRecDepth 100000 in
def roots_d5_1 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d5_1 : Lower dom_d5_1 roots_d5_1 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((720586935663331840 * 18446744073709551616 + 720586935663331840), 17, 25)] (by decide +kernel) (by decide +kernel) low_d13_1

def dom_d9_1 : Nat := (47851476196393130 * 18446744073709551616 + 47851476196393130)
set_option maxRecDepth 100000 in
def roots_d9_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d9_1 : List (Nat × Nat) := [((225176545447116 * 18446744073709551616 + 225176545447116), 14), (17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]
theorem lowT_d9_1 : Lower dom_d33_1 roots_d33_1 (applyMoves isoMv_d9_1 goalT) 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d33_1
theorem low_d9_1 : Lower dom_d9_1 roots_d9_1 goalT 7 :=
  lower_iso isoMv_d9_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d9_1

def dom_d21_17 : Nat := (723390690314813440 * 18446744073709551616 + 723390690314813440)
set_option maxRecDepth 100000 in
def roots_d21_17 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d21_17 : Lower dom_d21_17 roots_d21_17 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((720575940547051520 * 18446744073709551616 + 720575940547051520), 17, 25)] (by decide +kernel) (by decide +kernel) low_d29_17

def dom_d17_17 : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
set_option maxRecDepth 100000 in
def roots_d17_17 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

theorem low_d17_17 : Lower dom_d17_17 roots_d17_17 goalT 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [((11574251045037015040 * 18446744073709551616 + 11574251045037015040), 19, 23)] (by decide +kernel) (by decide +kernel) low_d21_17

def dom_d67_3 : Nat := 9838263505978427528
set_option maxRecDepth 100000 in
def roots_d67_3 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

theorem low_d67_3 : Lower dom_d67_3 roots_d67_3 goalT 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(9838263503687778304, 3, 35)] (by decide +kernel) (by decide +kernel) low_d99_3

def dom_d19_1 : Nat := (37529424241186 * 18446744073709551616 + 37529424241186)
set_option maxRecDepth 100000 in
def roots_d19_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd19_1_pairsG : List (Nat × Nat) := [(5, 13), (5, 69), (9, 13), (33, 97), (37, 45), (37, 101), (41, 45), (41, 105), (65, 69), (65, 97), (73, 77), (73, 105)]
set_option maxRecDepth 100000 in
def Sd19_1_r1sG : List Nat := [5, 5, 9, 33, 37, 37, 41, 41, 65, 65, 73, 73]
set_option maxRecDepth 100000 in
def Sd19_1_r2sG : List Nat := [13, 69, 13, 97, 45, 101, 45, 105, 69, 97, 77, 105]
def Sd19_1_mpG : Nat := 2 ^ 12 - 1
set_option maxRecDepth 100000 in
def Sd19_1_pool6G : List Nat := []
def Sd19_1_xsM : List Nat := roots_d19_1.map (· &&& dom_d19_1)
def Sd19_1_goalM : Nat := goalT &&& dom_d19_1
def Sd19_1_NN : Nat → Nat
  | 3 => 1
  | _ => 0
def Sd19_1_dictT : Nat → List Nat
  | 0 => [(35321811050528 * 18446744073709551616 + 35321811050528), (37383395353088 * 18446744073709551616 + 37383395353088), (37529424232448 * 18446744073709551616 + 37529424232448), (37529424241186 * 18446744073709551616 + 0)]
  | _ => []
def Sd19_1_wireAt (i : Nat) : Nat := (Sd19_1_dictT (i / 64)).getD (i % 64) 0
def Sd19_1_stT_L3 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3]]
  | _ => []
def Sd19_1_stT : Nat → Nat → List (List Nat)
  | 3 => Sd19_1_stT_L3
  | _ => fun _ => []
def Sd19_1_SS (s j : Nat) : List Nat := ((Sd19_1_stT s (j / 64)).getD (j % 64) []).map Sd19_1_wireAt
def Sd19_1_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  (Sd19_1_SS s j).map (fun w => (w, projBit Sd19_1_r1sG w, projBit Sd19_1_r2sG w))
theorem Sd19_1_SD_eq (s j : Nat) :
    Sd19_1_SD s j = (Sd19_1_SS s j).map (fun w => (w, projBit Sd19_1_r1sG w, projBit Sd19_1_r2sG w)) := rfl
def Sd19_1_htAt (s i : Nat) : Nat := hk 0 (Sd19_1_SS s i)
def Sd19_1_BM : Nat → Nat
  | 3 => 2
  | _ => 1
def Sd19_1_btT_L3 : Nat → List Nat
  | 0 => [0, 1]
  | _ => []
def Sd19_1_btT : Nat → Nat → List Nat
  | 3 => Sd19_1_btT_L3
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
def Sd19_1_symsG : List (List (Nat × Nat)) := [[(17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
theorem Sd19_1_symsG_ok : Sd19_1_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_d19_1 == dom_d19_1) && (applyMoves ms Sd19_1_goalM == Sd19_1_goalM)) = true := by decide +kernel
def Sd19_1_netG : List (Nat × Nat × Nat × Nat) := []
set_option maxRecDepth 100000 in
def Sd19_1_xsG : List Nat := []
def Sd19_1_oriP (cz : List Nat) : List Nat := pickMin 0 cz Sd19_1_symsG cz (hk 0 cz)
def Sd19_1_oriC (zs : List Nat) : List Nat := capply dom_d19_1 Sd19_1_goalM (csel (ckeys Sd19_1_xsG Sd19_1_goalM zs) Sd19_1_netG) zs
def Sd19_1_ori (zs : List Nat) : List Nat := Sd19_1_oriP (Sd19_1_oriC zs)
theorem Sd19_1_ori_ok {u ys} (h : RunD dom_d19_1 Sd19_1_goalM u ys) : RunD dom_d19_1 Sd19_1_goalM u (Sd19_1_ori ys) :=
  pickMin_runD 0 (Sd19_1_oriC ys) (capply_runD (csel (ckeys Sd19_1_xsG Sd19_1_goalM ys) Sd19_1_netG) ys h) Sd19_1_symsG (Sd19_1_oriC ys) (hk 0 (Sd19_1_oriC ys)) Sd19_1_symsG_ok (capply_runD (csel (ckeys Sd19_1_xsG Sd19_1_goalM ys) Sd19_1_netG) ys h)
def Sd19_1_Z (s : Nat) := bar dom_d19_1 Sd19_1_goalM Sd19_1_pairsG Sd19_1_r1sG Sd19_1_r2sG Sd19_1_mpG Sd19_1_SD Sd19_1_SS Sd19_1_NN Sd19_1_htAt Sd19_1_idxH Sd19_1_ori 0 Sd19_1_pool6G Sd19_1_cutHitH s
theorem Sd19_1_z0 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 0 i = true := by omega
theorem Sd19_1_z1 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 1 i = true := by omega
theorem Sd19_1_z2 : ∀ i, 0 ≤ i → i < 0 → Sd19_1_Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_1_z3 : ∀ i, 0 ≤ i → i < 1 → Sd19_1_Z 3 i = true :=
  span_ok (by decide +kernel : span (Sd19_1_Z 3) 1 0 = true)
theorem Sd19_1_checked (s : Nat) (hs : s ≤ 3) : ∀ i < Sd19_1_NN s, Sd19_1_Z s i = true := by
  interval_cases s
  · exact fun i hi => Sd19_1_z0 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z1 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z2 i (Nat.zero_le i) hi
  · exact fun i hi => Sd19_1_z3 i (Nat.zero_le i) hi
def Sd19_1_RootG (s : Nat) : Bool :=
  scr dom_d19_1 Sd19_1_goalM s Sd19_1_pool6G Sd19_1_xsM || Sd19_1_cutHit s (Sd19_1_ori Sd19_1_xsM) || found Sd19_1_SS Sd19_1_NN Sd19_1_idx s (Sd19_1_ori Sd19_1_xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem Sd19_1_rootChecked : span Sd19_1_RootG 1 3 = true := by decide +kernel
theorem Sd19_1_proper_failG : ∀ zs ∈ Sd19_1_xsM.sublists, zs ≠ Sd19_1_xsM → unorientedCov Sd19_1_pairsG zs = false := by decide +kernel
theorem Sd19_1_noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_d19_1 Sd19_1_goalM s Sd19_1_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok Sd19_1_rootChecked s hmin (by omega)
  unfold Sd19_1_RootG at hr
  rw [scr_no Sd19_1_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact Sd19_1_cutHit_sound hcut (Sd19_1_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) Sd19_1_SD_eq (by decide +kernel) Sd19_1_ori_ok Sd19_1_cutHitH_sound Sd19_1_checked s hs _ hf.1 (Run.perm hf.2 (Sd19_1_ori_ok h))
theorem Sd19_1_noCircuit : Lower dom_d19_1 roots_d19_1 goalT 4 :=
  noCircuit_gen (cap := 3) (pairs := Sd19_1_pairsG) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) Sd19_1_proper_failG Sd19_1_noRunFull
theorem low_d19_1 : Lower dom_d19_1 roots_d19_1 goalT 4 := Sd19_1_noCircuit

def dom_d35_1 : Nat := (572662306 * 18446744073709551616 + 572662306)
set_option maxRecDepth 100000 in
def roots_d35_1 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def isoMv_d35_1 : List (Nat × Nat) := [(18374966859414961920, 56), ((4294901760 * 18446744073709551616 + 4294901760), 16)]
theorem lowT_d35_1 : Lower dom_d19_1 roots_d19_1 (applyMoves isoMv_d35_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_1
theorem low_d35_1 : Lower dom_d35_1 roots_d35_1 goalT 4 :=
  lower_iso isoMv_d35_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d35_1

def dom_d25_1 : Nat := (730144440490 * 18446744073709551616 + 730144440490)
set_option maxRecDepth 100000 in
def roots_d25_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def isoMv_d25_1 : List (Nat × Nat) := [((57421771435671756 * 18446744073709551616 + 57421771435671756), 6), ((4042322160 * 18446744073709551616 + 4042322160), 28)]
theorem lowT_d25_1 : Lower dom_d19_1 roots_d19_1 (applyMoves isoMv_d25_1 goalT) 4 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [] (by decide +kernel) (by decide +kernel) low_d19_1
theorem low_d25_1 : Lower dom_d25_1 roots_d25_1 goalT 4 :=
  lower_iso isoMv_d25_1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowT_d25_1

def dom_d1_1 : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
set_option maxRecDepth 100000 in
def roots_d1_1 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def Sd1_1_pairsG : List (Nat × Nat) := [(3, 35), (5, 13), (5, 69), (7, 15), (7, 23), (7, 39), (7, 71), (9, 13), (9, 25), (11, 15), (11, 27), (11, 43), (17, 25), (19, 23), (19, 27), (19, 51), (19, 83), (21, 23), (21, 29), (21, 85), (33, 35), (33, 97), (37, 39), (37, 45), (37, 101), (41, 43), (41, 45), (41, 57), (41, 105), (49, 51), (49, 57), (49, 113), (53, 55), (53, 61), (53, 117), (65, 69), (65, 97), (67, 71), (67, 83), (67, 99), (73, 77), (73, 89), (73, 105), (75, 79), (75, 91), (75, 107), (81, 83), (81, 85), (81, 89), (81, 113)]
set_option maxRecDepth 100000 in
def Sd1_1_r1sG : List Nat := [3, 5, 5, 7, 7, 7, 7, 9, 9, 11, 11, 11, 17, 19, 19, 19, 19, 21, 21, 21, 33, 33, 37, 37, 37, 41, 41, 41, 41, 49, 49, 49, 53, 53, 53, 65, 65, 67, 67, 67, 73, 73, 73, 75, 75, 75, 81, 81, 81, 81]
set_option maxRecDepth 100000 in
def Sd1_1_r2sG : List Nat := [35, 13, 69, 15, 23, 39, 71, 13, 25, 15, 27, 43, 25, 23, 27, 51, 83, 23, 29, 85, 35, 97, 39, 45, 101, 43, 45, 57, 105, 51, 57, 113, 55, 61, 117, 69, 97, 71, 83, 99, 77, 89, 105, 79, 91, 107, 83, 85, 89, 113]
def Sd1_1_mpG : Nat := 2 ^ 50 - 1
set_option maxRecDepth 100000 in
def Sd1_1_pool6G : List Nat := []
def Sd1_1_xsM : List Nat := roots_d1_1.map (· &&& dom_d1_1)
def Sd1_1_goalM : Nat := goalT &&& dom_d1_1
def Sd1_1_NN : Nat → Nat
  | 4 => 5
  | 5 => 19
  | 6 => 71
  | 7 => 109
  | 8 => 19
  | 9 => 1
  | _ => 0
def Sd1_1_dictT : Nat → List Nat
  | 0 => [(9838263505978427528 * 18446744073709551616 + 9838263505978427528), (12297818344407081120 * 18446744073709551616 + 12297818344407081120), (12297829382304563200 * 18446744073709551616 + 12297829382304563200), (12297829382472378880 * 18446744073709551616 + 12249977906276641280), (12297829382473034410 * 18446744073709551616 + 0), (11574427654092267680 * 18446744073709551616 + 11574427654092267680), (12288259087233755784 * 18446744073709551616 + 12249977906276641280), (12297818206968127616 * 18446744073709551616 + 12297817657212313600), (12297829379609722880 * 18446744073709551616 + 12297829379609722880), (12297829382473034410 * 18446744073709551616 + 9838263505978427528), (11565420317396476032 * 18446744073709551616 + 11529390970613309440), (12297266423929547432 * 18446744073709551616 + 12295014589755599520), (12297641735351828480 * 18446744073709551616 + 12297641735351828480), (12249977906276641280 * 18446744073709551616 + 12249977906276641280), (12297829382304563200 * 18446744073709551616 + 9838263505843650560), (12297829382304604320 * 18446744073709551616 + 12249977906108866560), (12297829382461893120 * 18446744073709551616 + 12297829382461893120), (12297829382473034410 * 18446744073709551616 + 11574427654092267680), 12297829382473034410, (187647121205930 * 18446744073709551616 + 187647121205930), (12297829382304563200 * 18446744073709551616 + 0), (12297829382304604320 * 18446744073709551616 + 12297829382304604320), (12297829382473034410 * 18446744073709551616 + 12249977906276641280), (2459678464767330440 * 18446744073709551616 + 2459678464767330440), (168471210 * 18446744073709551616 + 168471210), (9570295239278626 * 18446744073709551616 + 47851476196393130), (12297829236444146312 * 18446744073709551616 + 12297828652328593920), (11574427654092267680 * 18446744073709551616 + 723401728380766730), (12297829382439340168 * 18446744073709551616 + 9838263505978427528), (723401728380766730 * 18446744073709551616 + 723401728380766730), (9838263505978427528 * 18446744073709551616 + 0), (2459565876494641834 * 18446744073709551616 + 2459565876494641834), (2863311530 * 18446744073709551616 + 2863311530), (2459565876494606882 * 18446744073709551616 + 2459565876494606882), 2459715994191571626, (12297829382439340168 * 18446744073709551616 + 12297829382439340168), (144680345676153346 * 18446744073709551616 + 723401728380766730), (12297829382473034410 * 18446744073709551616 + 12297641735183400960), (12297829382473034410 * 18446744073709551616 + 578721382704613384), (12295014589755599520 * 18446744073709551616 + 12295014589755599520), (47851476196393130 * 18446744073709551616 + 47851476196393130), 168430090, (9838263505978392576 * 18446744073709551616 + 9838263505978392576), (12297829382473034410 * 18446744073709551616 + 9838263505978392576), (12297818344373395616 * 18446744073709551616 + 12297818344373395616), (11574251045037015040 * 18446744073709551616 + 11574251045037015040), (12297829382473034410 * 18446744073709551616 + 12297829382472379040), (12297829382472379040 * 18446744073709551616 + 12297829382472379040), (12297829381900337152 * 18446744073709551616 + 12297829381900337152), (12297829381900372104 * 18446744073709551616 + 12297829381900372104), (655370 * 18446744073709551616 + 655370), 723401728380766730, (11574427654092267680 * 18446744073709551616 + 0), (2459715994191571626 * 18446744073709551616 + 2459715994191571626), (12297791853048793224 * 18446744073709551616 + 12297791853048793224), (9838263505978427528 * 18446744073709551616 + 9838263505843683456), (12297829382473034410 * 18446744073709551616 + 12297829382304604320), (12153140206344118432 * 18446744073709551616 + 12153140206344118432), (12297641735351828480 * 18446744073709551616 + 9838113388281462784), (12288071586141437952 * 18446744073709551616 + 12288071586141437952), (12297829382473034410 * 18446744073709551616 + 9838254675525664896), (12249977906276641280 * 18446744073709551616 + 12252792698994076170), (12297829382472990720 * 18446744073709551616 + 12297829382304563200), (12297829382473034410 * 18446744073709551616 + 12153140206344118432)]
  | 1 => [(9838113388281462784 * 18446744073709551616 + 9838113388281462784), (12297641735351828480 * 18446744073709551616 + 12294826985584066560), (12297829382439346336 * 18446744073709551616 + 12297829382439346336), (12297829382473034410 * 18446744073709551616 + 11574251045037015040), 3038287259199220266, (12297829382473034410 * 18446744073709551616 + 9838113388281462784), 12297818344407081120, (12297818344407081120 * 18446744073709551616 + 9838254675525664896), (12297829382473034410 * 18446744073709551616 + 168430090), (12297829379609722880 * 18446744073709551616 + 12297829379620864170), 12297641735351828480, (9259542123273814144 * 18446744073709551616 + 9259542123273814144), (12297828652328593920 * 18446744073709551616 + 12297828652328593920), (9838262921862875136 * 18446744073709551616 + 9838262921862875136), (12297829382473034410 * 18446744073709551616 + 12297829379609722880), (12297641735183400960 * 18446744073709551616 + 12297641735183400960), (9838263505843683456 * 18446744073709551616 + 9838263505843683456), 47851476196393130, (12297679264776069666 * 18446744073709551616 + 12297679264776069666), (578721382704613384 * 18446744073709551616 + 578721382704613384), (12297829382473034410 * 18446744073709551616 + 187647121205930), (9838263505978427528 * 18446744073709551616 + 9799982325021313024), (12297829382473034410 * 18446744073709551616 + 12297641735351828480), (11719107999768421026 * 18446744073709551616 + 11719107999768421026), (9838263505978427528 * 18446744073709551616 + 9259542123273814144), (9838254675525664896 * 18446744073709551616 + 9838254675525664896), (12153149036796881064 * 18446744073709551616 + 9838263505978427528), (12297641735351828480 * 18446744073709551616 + 0), (12297829382473034410 * 18446744073709551616 + 12295014589755599520), (12297829382473034410 * 18446744073709551616 + 9259542123273814144), (723401728380766730 * 18446744073709551616 + 0), (12297829382472990720 * 18446744073709551616 + 12297829382472990720), (12288259087233755784 * 18446744073709551616 + 12288259087233755784), (9838263505978427528 * 18446744073709551616 + 9838113388281462784), (12297828652328593920 * 18446744073709551616 + 12249977906276641280), (12295014589755599520 * 18446744073709551616 + 12249977906276641280), (12153149036796881064 * 18446744073709551616 + 12153149036796881064)]
  | _ => []
def Sd1_1_wireAt (i : Nat) : Nat := (Sd1_1_dictT (i / 64)).getD (i % 64) 0
def Sd1_1_stT_L4 : Nat → List (List Nat)
  | 0 => [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9], [10, 11, 12, 8, 9], [0, 13, 1, 14, 4], [0, 12, 15, 16, 17]]
  | _ => []
def Sd1_1_stT_L5 : Nat → List (List Nat)
  | 0 => [[0, 5, 12, 2, 3, 4], [18, 0, 13, 1, 2], [18, 0, 13, 1, 2, 4], [19, 5, 6, 8, 9], [0, 13, 1, 20, 2, 4], [0, 13, 1, 2, 4, 9], [0, 5, 13, 12, 14, 4], [5, 6, 11, 12, 8, 9], [0, 12, 21, 16, 17, 22], [23, 5, 13, 8, 4], [0, 5, 12, 15, 16, 4], [24, 0, 13, 1, 4], [25, 5, 6, 12, 8, 9], [0, 10, 11, 12, 8, 4], [5, 6, 12, 26, 8, 9], [0, 27, 13, 12, 8], [0, 13, 12, 8, 15, 17], [5, 13, 12, 2, 28, 4], [0, 27, 13, 12, 8, 17]]
  | _ => []
def Sd1_1_stT_L6 : Nat → List (List Nat)
  | 0 => [[29, 30, 5, 13, 12, 8, 9], [18, 19, 0, 5, 13, 8], [31, 5, 13, 12, 8, 4], [32, 19, 33, 5, 13, 4], [34, 0, 5, 13, 12, 8, 4], [0, 5, 13, 12, 2, 35, 4], [36, 0, 5, 13, 12, 8, 4], [24, 0, 5, 13, 12, 4], [18, 29, 33, 13, 12, 8], [24, 0, 5, 13, 12, 2, 4], [0, 5, 13, 12, 8, 4, 37], [24, 0, 5, 13, 12, 8, 4], [29, 0, 6, 12, 8, 4], [0, 5, 13, 12, 8, 4, 38], [0, 5, 6, 39, 12, 8, 4], [19, 33, 5, 13, 8, 4], [18, 19, 40, 0, 5, 8], [18, 32, 29, 0, 13, 12], [0, 5, 13, 12, 8, 15, 4], [41, 0, 5, 13, 12, 8, 4], [42, 5, 13, 12, 8, 4, 43], [0, 5, 12, 21, 16, 4, 22], [18, 32, 40, 0, 5, 12], [0, 5, 13, 12, 20, 2, 4], [0, 5, 13, 12, 44, 8, 4], [0, 45, 13, 1, 8, 4, 9], [0, 5, 13, 12, 8, 4, 46], [0, 5, 12, 8, 47, 4, 22], [0, 5, 12, 8, 16, 17, 22], [0, 5, 13, 12, 48, 21, 4], [0, 5, 13, 12, 49, 2, 4], [50, 0, 5, 13, 12, 8, 4], [51, 0, 52, 13, 12, 8], [19, 29, 33, 13, 8, 4], [53, 5, 13, 54, 8, 4], [55, 5, 13, 12, 8, 4, 56], [0, 57, 13, 12, 8, 21, 4], [0, 5, 13, 58, 1, 8, 4], [29, 30, 13, 12, 8, 9], [29, 0, 13, 59, 8, 4], [51, 0, 52, 13, 12, 8, 17], [51, 0, 5, 13, 12, 8, 4], [29, 0, 5, 6, 12, 8, 4], [18, 29, 0, 13, 12, 8], [0, 5, 13, 12, 8, 4, 60], [0, 5, 13, 61, 12, 8, 4], [0, 5, 13, 12, 8, 62, 4], [5, 57, 13, 12, 8, 4, 9], [32, 19, 29, 0, 13, 4], [0, 5, 13, 12, 8, 4, 63], [33, 5, 13, 12, 2, 4], [0, 5, 6, 11, 12, 8, 4], [5, 6, 12, 8, 9], [64, 5, 13, 1, 8, 4, 9], [0, 5, 13, 65, 8, 4], [0, 5, 13, 12, 2, 4, 9], [0, 5, 13, 12, 8, 66, 4], [0, 5, 13, 12, 8, 9, 67], [68, 0, 5, 13, 12, 8, 4], [0, 5, 13, 11, 12, 8, 4], [0, 5, 13, 65, 8, 4, 17], [0, 5, 13, 12, 8, 69, 17], [70, 0, 5, 13, 12, 8, 4], [0, 5, 13, 12, 71, 8, 4]]
  | 1 => [[55, 5, 13, 12, 8, 21, 4], [0, 5, 13, 12, 8, 4, 72], [18, 32, 19, 0, 5, 13], [0, 5, 13, 12, 8, 73, 4], [0, 13, 12, 8, 21, 17, 22], [74, 0, 5, 13, 1, 8, 4], [19, 30, 5, 13, 8, 9]]
  | _ => []
def Sd1_1_stT_L7 : Nat → List (List Nat)
  | 0 => [[32, 75, 0, 5, 13, 12, 4], [18, 19, 0, 5, 13, 12, 8], [19, 33, 5, 13, 8, 4], [64, 0, 5, 13, 12, 8, 4, 17], [33, 5, 13, 12, 76, 8, 4], [32, 29, 0, 5, 13, 12, 4], [0, 5, 13, 12, 8, 48, 4], [29, 0, 13, 12, 8, 16, 4], [18, 19, 0, 5, 13, 8], [18, 0, 5, 13, 12, 76, 8], [77, 0, 5, 13, 12, 8, 4], [0, 52, 13, 12, 8, 17], [40, 0, 5, 12, 8, 4, 78], [0, 5, 13, 79, 12, 8, 21, 4], [80, 0, 5, 13, 12, 8, 4], [18, 0, 5, 13, 39, 12, 8], [18, 19, 0, 5, 13, 12, 8, 4], [0, 5, 13, 12, 8, 4, 17, 22], [81, 0, 5, 13, 12, 8, 4, 22], [0, 5, 13, 12, 8, 4, 69], [33, 5, 13, 12, 8, 4], [33, 5, 13, 12, 82, 8, 4], [64, 0, 5, 13, 12, 8, 21, 4], [0, 5, 13, 12, 8, 21, 47, 4], [83, 0, 5, 13, 12, 8, 4], [18, 0, 5, 13, 12, 8], [40, 64, 0, 5, 12, 8, 4], [0, 5, 13, 12, 8, 4, 84], [64, 0, 5, 13, 12, 8, 4, 69], [19, 30, 0, 5, 13, 8, 4], [33, 64, 5, 13, 12, 8, 4], [85, 0, 5, 13, 12, 8, 4], [30, 0, 5, 13, 12, 76, 8, 4], [32, 0, 45, 5, 13, 12, 4], [51, 0, 5, 13, 12, 8, 4], [18, 64, 0, 5, 13, 12, 8], [33, 5, 13, 12, 1, 8, 4], [0, 5, 13, 12, 1, 8, 4, 9], [0, 5, 13, 12, 2, 4], [32, 0, 5, 13, 12, 4, 17], [29, 33, 5, 13, 12, 8, 4], [0, 5, 13, 12, 8, 21, 4, 22], [18, 29, 0, 5, 13, 12, 8], [33, 5, 13, 12, 8, 4, 86], [33, 5, 87, 13, 12, 8, 4], [88, 0, 5, 13, 12, 8, 4], [33, 5, 13, 12, 8, 4, 22], [0, 45, 13, 1, 8, 4], [18, 0, 5, 13, 12, 8, 86], [18, 0, 5, 13, 12, 8, 22], [29, 0, 13, 12, 8, 4, 17], [18, 0, 5, 13, 12, 1, 8, 4], [89, 0, 5, 13, 12, 8, 4], [5, 90, 13, 12, 8, 4], [18, 29, 0, 5, 13, 12, 8, 4], [0, 5, 13, 59, 12, 8, 4], [30, 0, 5, 13, 12, 1, 8, 4], [32, 40, 0, 5, 12, 4], [19, 0, 5, 13, 91, 8, 4], [32, 33, 5, 13, 12, 4], [0, 5, 13, 6, 12, 8, 4], [0, 5, 13, 59, 8, 4], [18, 32, 0, 5, 13, 12], [18, 0, 45, 5, 13, 12, 8]]
  | 1 => [[19, 0, 5, 13, 8, 4, 78], [53, 0, 5, 13, 12, 8, 4], [33, 5, 13, 12, 8, 4, 17], [29, 0, 5, 13, 12, 8, 49, 4], [51, 0, 5, 13, 12, 8, 4, 17], [0, 5, 13, 39, 12, 8, 4, 78], [29, 0, 13, 12, 8, 4, 9], [64, 5, 13, 54, 8, 4], [83, 29, 0, 13, 12, 8, 4], [0, 5, 13, 12, 8, 4, 92], [80, 0, 5, 13, 12, 8, 21, 4], [0, 5, 13, 12, 8, 4, 93], [18, 29, 0, 13, 12, 8], [18, 0, 45, 5, 13, 12, 8, 4], [94, 29, 0, 13, 12, 8, 4], [40, 0, 5, 12, 8, 21, 4], [33, 5, 13, 12, 8, 21, 4], [0, 5, 13, 12, 8, 21, 4, 56], [0, 5, 13, 91, 8, 86], [40, 33, 5, 12, 8, 4], [88, 0, 5, 13, 12, 8, 4, 17], [18, 0, 5, 13, 12, 8, 21], [18, 40, 0, 5, 12, 8], [33, 0, 5, 13, 12, 1, 8, 4], [18, 0, 5, 13, 12, 8, 95], [19, 0, 5, 13, 96, 8, 4], [64, 0, 5, 13, 12, 8, 4], [0, 5, 39, 12, 8, 4, 22], [0, 5, 13, 12, 8, 47, 4], [29, 0, 5, 13, 12, 8, 4, 78], [0, 13, 12, 8, 21, 4, 17], [0, 5, 13, 12, 21, 16, 4], [0, 5, 13, 12, 8, 4, 67], [64, 0, 5, 13, 1, 8, 4], [97, 0, 5, 13, 12, 8, 4], [0, 45, 5, 13, 12, 8, 4, 78], [0, 5, 13, 12, 98, 8, 4], [0, 5, 13, 12, 8, 4, 17, 92], [19, 29, 0, 13, 8, 4], [0, 5, 99, 12, 8, 4], [29, 0, 13, 91, 12, 8, 4], [0, 5, 13, 12, 8, 4, 17], [19, 33, 5, 13, 12, 8, 4], [0, 5, 13, 12, 8, 16, 4, 17], [81, 0, 5, 13, 12, 8, 4]]
  | _ => []
def Sd1_1_stT_L8 : Nat → List (List Nat)
  | 0 => [[0, 5, 13, 12, 8, 4, 22], [64, 0, 5, 13, 12, 8, 4], [0, 5, 13, 12, 8, 16, 4], [0, 5, 13, 96, 12, 8, 4], [0, 5, 13, 12, 54, 8, 4], [0, 45, 5, 13, 12, 8, 4], [0, 5, 13, 12, 1, 8, 4], [0, 5, 13, 12, 8, 4, 17], [0, 5, 13, 12, 76, 8, 4], [18, 0, 5, 13, 12, 8], [33, 0, 5, 13, 12, 8, 4], [0, 52, 5, 13, 12, 8, 4], [0, 5, 13, 12, 8, 4, 78], [33, 5, 13, 12, 8, 4], [0, 5, 100, 13, 12, 8, 4], [0, 5, 13, 12, 8, 4], [75, 0, 5, 13, 12, 8, 4], [29, 0, 5, 13, 12, 8, 4], [32, 0, 5, 13, 12, 4]]
  | _ => []
def Sd1_1_stT_L9 : Nat → List (List Nat)
  | 0 => [[0, 5, 13, 12, 8, 4]]
  | _ => []
def Sd1_1_stT : Nat → Nat → List (List Nat)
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
  | 4 => 8
  | 5 => 29
  | 6 => 114
  | 7 => 164
  | 8 => 29
  | 9 => 2
  | _ => 1
def Sd1_1_btT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 3, 3, 3, 4]
  | _ => []
def Sd1_1_btT_L5 : Nat → List Nat
  | 0 => [0, 2, 2, 2, 4, 5, 5, 5, 5, 7, 7, 8, 9, 9, 9, 9, 11, 11, 12, 12, 14, 14, 15, 16, 17, 18, 19, 19, 19]
  | _ => []
def Sd1_1_btT_L6 : Nat → List Nat
  | 0 => [0, 0, 1, 1, 2, 4, 5, 6, 7, 9, 10, 11, 11, 12, 12, 13, 14, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 19, 19, 19, 19, 20, 22, 24, 26, 26, 27, 27, 27, 27, 28, 28, 28, 28, 29, 32, 32, 32, 32, 32, 32, 32, 33, 33, 36, 36, 37, 37, 37, 38, 38, 38, 41]
  | 1 => [42, 42, 42, 42, 43, 43, 44, 46, 49, 50, 52, 52, 52, 52, 52, 54, 55, 55, 57, 57, 57, 57, 57, 59, 59, 60, 61, 62, 62, 62, 62, 63, 63, 63, 64, 64, 64, 64, 64, 65, 66, 66, 67, 68, 68, 70, 70, 71, 71, 71]
  | _ => []
def Sd1_1_btT_L7 : Nat → List Nat
  | 0 => [0, 2, 2, 3, 5, 6, 7, 8, 9, 10, 10, 10, 10, 12, 12, 13, 13, 14, 14, 15, 16, 16, 16, 17, 18, 21, 22, 22, 23, 25, 26, 26, 28, 31, 33, 33, 35, 35, 36, 38, 38, 39, 40, 40, 41, 41, 41, 41, 42, 43, 44, 45, 45, 47, 48, 49, 49, 49, 50, 50, 50, 50, 52, 52]
  | 1 => [53, 54, 54, 55, 56, 57, 58, 60, 60, 61, 61, 62, 64, 65, 65, 66, 66, 67, 68, 68, 68, 68, 68, 68, 69, 70, 70, 71, 72, 72, 72, 76, 77, 77, 78, 78, 80, 81, 82, 83, 83, 85, 86, 86, 86, 86, 89, 89, 90, 90, 90, 90, 92, 93, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96]
  | 2 => [96, 96, 96, 96, 97, 98, 98, 98, 98, 98, 98, 99, 99, 99, 99, 99, 99, 100, 101, 102, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 104, 105, 107, 109, 109, 109]
  | _ => []
def Sd1_1_btT_L8 : Nat → List Nat
  | 0 => [0, 1, 1, 1, 2, 3, 3, 5, 7, 8, 8, 8, 8, 8, 8, 10, 11, 11, 14, 17, 17, 17, 17, 17, 17, 18, 18, 18, 19]
  | _ => []
def Sd1_1_btT_L9 : Nat → List Nat
  | 0 => [0, 0]
  | _ => []
def Sd1_1_btT : Nat → Nat → List Nat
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
  | 0 => [(807172, 0), (11, 0), (73639461632, 0), (9, 0), (49408, 0), (1376784899, 0), (1048835, 0), (2, 0), (332033, 0), (932310438659, 0), (315654, 0), (807171, 0), (5, 0), (4, 0), (323764736, 0), (8, 0), (0, 0), (73640444672, 0), (323748352, 0), (10, 0), (311552, 0), (1342509568, 0), (1, 0), (323273216, 0), (3, 0), (803072, 0), (1095778816, 0), (1393037824, 0), (810287616, 0), (12, 0), (340066819, 0), (24832, 0), (272892416, 0), (262400, 0), (14, 0), (266496, 0), (823552, 0), (1069315, 0), (7, 0), (594176, 0), (72352259, 0), (6, 0), (84709891, 0), (626016768, 0), (594180, 0), (332032, 0), (524547, 0), (8451, 0), (8448, 0), (1069312, 0), (323011072, 0), (577797, 0), (786688, 0), (15, 0), (807169, 0), (1380254211, 0), (826589696, 0), (893682179, 0), (1095778819, 0), (621023747, 0), (823553, 0), (558137859, 0), (1052931, 0), (893714947, 0)]
  | 1 => [(73984, 0), (1081603, 0), (272892419, 0), (1347437056, 0), (1129366016, 0), (72352256, 0), (1112572419, 0), (1347437059, 0), (73987, 0), (33027, 0), (1343246848, 0), (541590019, 0), (315655, 0), (545029, 0), (528640, 0), (889721344, 0), (545024, 0), (24835, 0), (13, 0), (625738240, 0), (1397031424, 0), (608719360, 0), (41219, 0), (790785, 0), (41216, 0), (1376522755, 0), (807168, 0), (315651, 0), (57603, 0), (299271, 0), (16, 0), (626000384, 0), (54575616, 0), (340066816, 0), (1102083, 0), (577792, 0), (262403, 0), (327936, 0), (299267, 0), (790787, 0), (1048832, 0), (332035, 0), (57600, 0), (1102080, 0), (1065216, 0), (1085699, 0), (790784, 0), (266499, 0), (1052928, 0), (823555, 0), (1097984, 0), (315648, 0), (295171, 0), (53504, 0), (856323, 0)]
  | _ => []
def Sd1_1_CM : Nat → Nat
  | 4 => 4
  | 5 => 37
  | 6 => 350
  | 7 => 309
  | 8 => 4
  | _ => 1
def Sd1_1_cpT_L4 : Nat → List Nat
  | 0 => [5094112034816, 6708828241921, 11541710110722, 17484120457219, 7843094331393, 54437067685889]
  | _ => []
def Sd1_1_cpT_L5 : Nat → List Nat
  | 0 => [158335500293, 3353770721281, 1802024583186, 2637513228307, 4339663306756, 4197229658138, 1322856939535, 5264993681436, 2260222607375, 1184388874241, 3473381589009, 2669802094592, 859948318720, 2578358861831, 6764629327873, 320731021319, 1212474916865, 1092509761537, 1324224479242, 1604126113809, 347649409033, 4760950341659, 704714178567, 3844880859161, 3892730331139, 6312555446280, 1076123205646, 2801851695123, 3786307534872, 4253290266636, 195727130630, 1224160247809, 2589585834004, 3292316499975, 4083039797255, 4258401681427, 2478677098511, 3498086891521, 3197310861312, 356025040906, 606578999309, 732325347329, 1418423042060, 3176109965334, 3896600756232, 2484304412691, 3724971540503, 345959366664, 3310546518025, 1569532084232, 3146702979089, 438026633227, 1598596907024, 5285718065159, 160211271681, 557124681740, 1403481423873, 2936112611349, 6496627130376, 1616529063937, 1158795427841, 5179201355783, 9007464452, 1098564567040]
  | 1 => [2967572840455, 3045859655701, 354614378506, 4824757239815, 748443992065, 4845116981272, 499403325440, 1801805299713]
  | _ => []
def Sd1_1_cpT_L6_g0 : Nat → List Nat
  | 0 => [7841644556, 404275331088, 454104252429, 488987295814, 620897828888, 119748034598, 227781705769, 481067270151, 613427380243, 741322588198, 345315606612, 401377001484, 455246479363, 245928558607, 422045614080, 651896815659, 266114695245, 5037293583, 94862245926, 168648638471, 416444448783, 6266159134, 24222236673, 98815246376, 467678658567, 374372368408, 265378136102, 309757149222, 359869055029, 442460930089, 22543204374, 23278387237, 132732485690, 178152472600, 291701063711, 582940033028, 595671842848, 46109491219, 169160147005, 442235158544, 46434418694, 116007501885, 343914119183, 406598778902, 427298586639, 286981029926, 503576723478, 13383696391, 217420595212, 533558394880, 59502100528, 131845455888, 444132622356, 588997984340, 74577084419, 85815394319, 259914465287, 630400024598, 57613942784, 256331284495, 270623244344, 303860875279, 540974252111, 305682120768]
  | 1 => [310265118727, 683866456086, 305521885206, 474376765455, 81036574736, 187354120259, 356756094998, 84721401863, 95484182585, 154455572521, 179233030182, 328570830849, 730003669026, 65859485742, 136149925889, 576404717569, 129120993343, 278381723667, 302982496263, 431431680016, 29493231638, 64497451021, 701922738198, 192325812270, 249595101200, 232991555606, 70431145997, 335458729999, 18006867972, 47959375891, 316231712775, 403458686996, 543348097062, 48271654925, 313302450195, 208722133014, 313966395399, 373319270438, 432081076231, 266612572179, 413274144769, 521048686640, 159794855977, 380304556040, 228665524272, 53553528835, 101015945238, 145408720918, 194077589519, 353709260816, 395224940551, 67340271666, 112029925414, 397740474456, 184686149702, 263950368771, 474354745351, 195905585164, 341879554086, 349438803997, 363454201902, 408619319297, 74742497287, 327445708819]
  | 2 => [537053954142, 676436967436, 26167738384, 196710432781, 351145820175, 406296264717, 519954694173, 76080087053, 110778843158, 421607309334, 121071403032, 205474562061, 213850128396, 227252109320, 658190958647, 24535433231, 160910344223, 278486319112, 201509765127, 471528374279, 76185796637, 105442902032, 306795053087, 415793020966, 577750106187, 58169950254, 326742114326, 274793103401, 114056036358, 231853916201, 273501388868, 310841507864, 63626018829, 143257829442, 154721779727, 73454977077, 332198248467, 350034722838, 430122991623, 269724155970, 507129299037, 93772316727, 211451904034, 44388057130, 263764180999, 313167052831, 320543981640, 11346903043, 67138945039, 409032130601, 493043908615, 100288167994, 285184425999, 22551986177, 137133490189, 143473770511, 360605810703, 594258821148, 312463589379, 390030032930, 540160425988, 417858584617, 440852545551, 13215858721]
  | 3 => [24909578262, 194202632214, 634508607507, 145655267343, 178379751476, 41289187369, 93958373432, 259475243024, 414864572431, 327366737924, 429500465165, 511076139015, 324618944527, 378600947753, 133231017991, 225014251535, 245610381387, 176300425220, 220179529791, 270901903376, 87704338474, 306228101151, 401093099539, 210559500355, 278936223751, 42116775952, 170267705347, 306920423471, 192385777710, 346645856319, 26341343254, 126872649752, 214170665002, 305082859551, 387311599631, 485655052361, 254836408321, 212114931750, 219869020175, 330762354717, 470489104385, 565263532054, 596377534546, 135279214607, 770113558, 190159585304, 451193536553, 75058905126, 416738770959, 179858243590, 363854823431, 458764386342, 216637833231, 112486907964, 148204617736, 299728764943, 394843848728, 429843087379, 119596646424, 547245326337, 559970975760, 118371385351, 517774245903, 20376780807]
  | 4 => [243921059914, 385299054611, 4269146113, 45027950599, 285074587663, 106346512443, 389971181637, 508742139926, 193012957222, 220105408531, 595091652621, 72292827188, 75052023821, 95499649031, 235702059054, 119049224254, 246830923791, 33039450127, 59895906353, 191069618183, 184009621508, 271442247758, 321447723046, 372246642689, 92039741473, 192341278766, 226846572559, 332770836496, 179425378349, 273049452568, 391983857683, 172933185549, 345769967689, 9264496653, 22450143267, 224464994351, 311451385878, 462316699660, 692010418195, 50193563692, 188683911171, 96063127564, 110520369174, 214570172445, 16519594018, 120096292871, 237210763279, 250771734535, 413890379814, 299957354511, 239269969935, 522472390660, 430876983300, 433876303961, 705632272391, 171035197455, 204480249872, 397477281805, 4508942358, 199154466829, 315946237974, 332267520016, 194146730008, 483211608106]
  | 5 => [612529274896, 334540701700, 335575646246, 611730391053, 3300196365, 78617378857, 546349514793, 628255031337, 119655301142, 396747866131, 539658944583, 1708261384, 206412709895, 209617289223, 41402236967, 335992127510, 30191058951, 239508979727, 114071502854, 461857357881, 549514772527, 29148250151, 137481355306, 251390263327, 338330714150, 382000693270, 742581010456, 558698987566, 9173729295, 191277236237, 586095394831, 122331070471, 177006444560, 240443785289, 87978934284, 427777785869, 488088404060, 89871417355, 361179906061, 374330425430, 399604711461, 550800195597, 713590374401, 137804578854, 498273091599, 563320455188, 187240742945, 42206822415, 180560396357, 81424154625, 95216140295, 175149023254, 335411019795, 311590649863, 19771293711, 39787429907, 67233710093, 28802351123, 45289570347, 87504191542, 137808642113, 174187675652, 439175675905, 467719028752]
  | 6 => [660825440352, 299022352399, 86193668118, 108740476947, 397577748487, 42303094808, 122523549729, 415062753364, 662387163158, 428772229139, 74726178832, 40596078605, 245625847883, 650946871308, 283020296230, 18176016399, 127060803608, 161625210899, 279448453185, 386152857615, 103826456583, 346661322759, 429484998675, 214186131498, 716391383053, 14655619088, 215668949004, 249008619558, 276328087559, 27522891783, 462550073382, 369290706973, 334824538136, 555545001991, 100050665488, 46328774659, 280276893776, 289039974481, 422191235084, 615316979760, 92471951364, 581892309087, 89554288681, 716546310151, 116210466817, 161387053078, 233296691212, 311156342797, 502782165030, 248136138790, 278544318502, 443707097095, 194615181334, 396237471763, 196469850119, 345415352349, 614222987271, 110889205761, 456908406791, 781830127623, 37239980033, 188129280016, 266431299652, 419376791590]
  | 7 => [521153150983, 555001315343, 119645863943, 554210295815, 728592416866, 62458298406, 181281685511, 678987890785, 268243894279, 214808592396, 358160793685, 489848242191, 211413762112, 504145313814, 515208839190, 80402841607, 194460319747, 47750316054, 49094918185, 146103926790, 330077175873, 380129247243, 406458793991, 459697750054, 56829476909, 606567792641, 249144213511, 112210608141, 594401624105, 503300423702, 11765350432, 228284235847, 448517505039, 96222052368, 58521092143, 345985843219, 420638097423, 55287414791, 164354392065, 167681327120, 1157758983, 176385425415, 334214660111, 405887647745, 641739587604, 89142198279, 178984845380, 504730550287, 27061649446, 339672170511, 244940079133, 498676203521, 135132086280, 336432922707, 88230002725, 341848424497, 381469458451, 572782149647, 49565204495, 472044470279, 372045053976, 625776853087, 17299865607, 253952655398]
  | _ => []
def Sd1_1_cpT_L6_g1 : Nat → List Nat
  | 0 => [673129299978, 560247668777, 55522689031, 386117730317, 132181721095, 138613620743, 5808979983, 6138429453, 169145663503, 271897198599, 296966356993, 21644312588, 354988130311, 610171289615, 107083464707, 222512939046, 437218508861, 31786270727, 56935776271, 60929474601, 312379506726, 159597133840, 183539204120, 214493102106, 393807986710, 450736160797, 144754999309, 159339184141, 523067195395, 224393035800, 226528722959, 98990882831, 120525225999, 40810315816, 595339902977, 104036827149, 134965821452, 250416988161, 172494225433, 243650199559, 69548572687, 77553270806, 246409854995, 660311441503, 46084390925, 166184943622, 23170449444, 92638478343, 137314238484, 225758871590, 180969865223, 202583965703, 325856133136, 103914602548, 334317027343, 153762791465, 621920649235, 19493224460, 193827766311, 177244798996, 78602108975, 86125051923, 332029362258, 302470529039]
  | 1 => [316693741575, 379536605191, 474162331739, 29097328662, 73236742157, 556584992790, 274086428751, 162617622535, 315538210824, 399270412326, 590440890379, 429022904344, 12513312769, 131657171008, 280429199382, 3067478045, 316621193219, 367830695974, 583203946503, 245865578572, 533319057476, 554726326356, 40131166211, 164313497619, 304914890768, 308529528838, 59160854550, 297866690572, 394054533128, 533162950660, 218436665357, 349100900390, 630648143937, 440236900371, 20597964801, 15571091463, 68451893299, 146946916390, 163481649190, 583364902919, 411762753615, 513336803343, 534398500872, 228990845000, 153082462275, 3034644495, 136093171717, 184670617670, 196646797334, 220946694191, 265165275158, 195064496169, 479081988145, 145484087308, 580622942230, 674467545095, 127667011592, 283131248655, 430957199367, 120310530055, 492319604739, 55915446285, 83027623955, 329950953485]
  | 2 => [720225304583, 341427617807, 394957357071, 112361472016, 137753526287, 699592802391, 146383241247, 158877876237, 351225839623, 379583987799, 316745973782, 381642539030, 293980667928, 306582454291, 548128030735, 270594670604, 415652839465, 97429946406, 369740677136, 649469427728, 21333737496, 223193006087, 239879848008, 65507557383, 103014268943, 17334796310, 93418225686, 223868616742, 91393425421, 168994471952, 341044625409, 388526833677, 121524846629, 320034635822, 33909243911, 45779320851, 11679891487, 55470260227, 347005386790, 156554231821, 235723948051, 277294481423, 88837062663, 440260231190, 160441171990, 517521276966, 177012146192, 466188894223, 507117502471, 142620950574, 177711611928, 362668163091, 454201835610, 438309486607, 459796578310, 327370997788, 570806632486, 104277278736, 277165899791]
  | _ => []
def Sd1_1_cpT_L6 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L6_g0 (c % 8)
  | 1 => Sd1_1_cpT_L6_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L7_g0 : Nat → List Nat
  | 0 => [14777188390, 41817145379, 291928277027, 210865684502, 311559979030, 402469879823, 69958893581, 96998850667, 347109982315, 237757923392, 259560112180, 356066263059, 719371042823, 855974543373, 145218600975, 190904729631, 284416016400, 358440960106, 99146334241, 158102192141, 392475639832, 85849210918, 513076690957, 17193828359, 184730058765, 211770015764, 177986797583, 317638311951, 413283713086, 47166259305, 47219343376, 52538048560, 130146369583, 232925626392, 723596410896, 190430445575, 234090332176, 359025606668, 774723010567, 34585837609, 214516170767, 335381659670, 39839793256, 170064347158, 309489434640, 29789519879, 115552026689, 168986935312, 553233940493, 89767542796, 216416911376, 258816213057, 18984861798, 378249609232, 162249048071, 676723752995, 459345231894, 56745394177, 83785351216, 204538707975, 333896482864, 91789000720, 239934308367, 535332782095]
  | 1 => [350131454030, 771542548496, 451422781462, 486220824600, 9422241807, 145830641679, 261202116630, 285028057166, 439934910483, 518680870925, 203103993891, 193961656344, 437333524528, 394503389197, 719181447171, 258285699179, 358773817351, 353832861709, 29393092615, 47831384142, 126828019715, 176625680425, 585322135601, 84574797837, 350210359320, 686613463078, 122220838927, 447362760719, 306846826512, 341566750744, 381021323271, 548699963399, 3738107917, 133464260714, 584930492440, 85188476950, 168235499536, 248843534400, 60726116368, 557140738163, 718691958832, 26507739216, 220973301782, 469782364176, 587026989072, 635502723094, 658432065549, 40066744335, 40615215126, 73069232237, 127799066662, 264069251153, 281965035544, 283022065713, 332687933462, 352839925767, 713146105868, 86099951629, 362491215973, 796340322326, 471579754509, 125184901142, 203359977479, 34197012487]
  | 2 => [173244940295, 191417745424, 229947998230, 349830316048, 387628269571, 534093627399, 422887948329, 227139452941, 254840668275, 468536393743, 95765004312, 152272175133, 645745934347, 245072199728, 411136622605, 71361298433, 115129581599, 10069278736, 251617804294, 315555446791, 778391388198, 111360606230, 228605231116, 307458867222, 404961493008, 618768498760, 147517800486, 151286710279, 525048348688, 36843094023, 117238202390, 151191224327, 343184048135, 22364028947, 24784797761, 36003905543, 49403985959, 93761175571, 299515117607, 171774115862, 199693041677, 7743471638, 215903567885, 746984112143, 29206511638, 498021957680, 640266141709, 768786300950, 238003814416, 414198923279, 659627376664, 96407060493, 119336402957, 408991039560, 21954166806, 59692023823, 238586626079, 737121730591, 274824232973, 6537150564, 371424493581, 208377479184, 105858465838, 837019369496]
  | 3 => [491538808854, 514468151309, 779380391984, 134752763926, 480271007751, 524119441424, 144697327628, 362630021184, 752747151379, 3814064227, 684310593575, 137617473543, 216795774991, 221392338960, 72556085264, 82825773072, 200070397968, 584270741507, 627106119687, 52598669327, 515615358995, 2162753548, 659128909843, 329589325846, 106232676371, 133272633432, 383383765080, 727076438031, 26305298463, 186159923213, 210835144726, 671678479, 99876274200, 4469686287, 124347678761, 477183672342, 712330182678, 210690834471, 793501302806, 84641316880, 364420792358, 767511887884, 48567812118, 376914640925, 754067439732, 36979933203, 514474836054, 193600946214, 293903990800, 94019387408, 344724340783, 16971530247, 124557656116, 55902273567, 225848983574, 335066955795, 500991983640, 37652070464, 157193601062, 351769788533, 601880920181, 59454259204, 19137691686, 46177648741]
  | 4 => [141673955340, 158335107178, 162361245711, 175251193871, 296288780389, 405706113046, 472939954198, 42456317974, 180253097999, 403452723219, 750349123591, 83437813782, 200682438697, 774212747364, 164608933910, 205829898255, 306885558310, 688628826127, 745830875158, 800128958465, 30443175958, 95981862925, 628642283535, 814619295782, 421522964580, 390785859599, 483741270019, 527814623273, 129459748977, 450458877965, 274215665679, 190412881957, 1283719190, 211724927089, 26244874264, 6077415443, 334886207503, 258798649409, 38946340871, 178143756304, 294559481944, 318628495375, 558511685648, 162231484518, 227438952463, 281190662166, 249241141286, 180585758727, 348121989158, 496158572560, 120848580627, 216421892111, 288424394755, 681084256364, 236474400783, 267517755414, 290447097868, 407691722764, 459768856598, 175511961615, 259374776335, 197314150434, 249091129373, 500899315728]
  | 5 => [664385224720, 68101537827, 142285996056, 296194998284, 323234955280, 62785257488, 169392865302, 222221303823, 304860168207, 2998140963, 137065332743, 382486970392, 58179846251, 150630170696, 152413929519, 73055338511, 513056637038, 17614897159, 72830943331, 159982354447, 494410530840, 569782829097, 805016371215, 207464497260, 826818560022, 367930638343, 758163177479, 759710154799, 813146570755, 238054408212, 722897797144, 872284182, 92641165328, 13229686791, 99753132045, 207805874192, 457917005840, 33753595911, 172951011348, 370208014360, 477548707862, 517113249799, 202498703389, 220380987412, 256390201351, 316003647504, 684777406480, 105931538444, 433772363798, 349295280141, 565626142735, 444013019177, 192785022998, 426760339471, 6739787791, 176124002319, 197926191126, 247966728230, 66488238145, 110069743664, 129270808595, 211849183247, 296807038995, 323846996046]
  | 6 => [185515245580, 211361071126, 44966346800, 140858032169, 399274082328, 137226747926, 196039737356, 553957654544, 577217298534, 46584299544, 123145289766, 268867403798, 842712481808, 270037024830, 364461490183, 809148809261, 24430575657, 264172404749, 396105744397, 413301211198, 25428951062, 825544146982, 61416472589, 316615688233, 100970135559, 252358426738, 404935475213, 336280092679, 503816323085, 223281232, 250334412880, 369092722704, 203775410254, 360302116880, 234753228822, 129148977159, 335562932263, 235747803158, 195381821447, 381489315862, 530972213270, 30145839207, 147390464092, 19872284685, 121097355376, 418018426899, 535401463832, 141470072854, 182826237993, 53576794119, 140729057302, 778765205528, 194092335133, 300681527302, 196651778063, 569507971110, 124318580749, 215005462609, 381074800647, 9180938247, 387915513857, 583157415952, 523624972300, 552965963805]
  | 7 => [803785670659, 278572892266, 498676662287, 73989488652, 190436540423, 233895952400, 311422943251, 399390998552, 346375061584, 67397156886, 104252112903, 376660754447, 176947222, 39967981575, 76962332694, 823249338409, 78663254045, 198320062488, 280328273958, 341584248856, 729790808093, 75688378407, 151741857896, 176979705871, 471665016856, 584947990552, 142286127123, 348479356966, 10584981543, 180402651149, 412776726535, 775940669471, 403661062157, 158901534736, 497307418639, 39195705357, 716690685967, 833935310877, 93798137872, 161510129744, 183438278678, 208367714323, 78647722000, 23080468493, 636589047832, 49380392976, 278839623693, 125144596487, 15593046029, 42633003107, 168490762262, 292744134755, 516245553174, 618691428368, 359810007055, 15986327559, 351940378637, 238889336848, 388914413632, 490205741071, 418628960271, 184613601295, 323811016768, 200371863571]
  | _ => []
def Sd1_1_cpT_L7_g1 : Nat → List Nat
  | 0 => [536537333864, 627533676560, 67357376525, 370388566057, 128039911439, 243560939535, 736475938832, 738054438925, 346014875664, 837767266316, 145071669264, 237791215628, 51344834575, 75978834001, 532175126547, 683853676557, 865532379254, 86614343744, 148444872733, 35401695244, 53596192874, 94453629016, 421788385287, 529726636073, 62917574760, 434175868944, 535364567043, 600203001878, 645359009795, 503453057037, 849618665491, 3703767053, 76471009344, 216707104792, 326582140992, 472485920797, 6554648583, 71233241101, 98273198084, 348384329732, 2577858598, 29617815583, 33015791640, 197154046058, 279728947231, 574404952071, 71546044431, 275251527695, 377981042695, 797100802067, 178684362765, 378054180974, 28185591830, 40027881491, 72462041196, 453453283445, 173753368614, 312950784117, 461670907933, 7358644325, 203919851619, 246790815759, 284240510995, 597381480463]
  | 1 => [232738127885, 116267024406, 256119668848, 30208950285, 69239701533, 75754111086, 149056913432, 298671603728, 831179063334, 223574687757, 240924033039, 377938837528, 762523680775, 22386507783, 88178098287, 189922738188, 215391076376, 216962695184, 725148958820, 98892447826, 153663635493, 208445046808, 120644763651, 733179805748, 664524423199, 272347299913, 338308956176, 371228147798, 162661138545, 277992767501, 401446338593, 693803352080, 754084937735, 861817929731, 258130968692, 502737666070, 514492334166, 18538365014, 197145526279, 344741838895, 557937721347]
  | _ => []
def Sd1_1_cpT_L7 (c : Nat) : List Nat :=
  match c / 8 with
  | 0 => Sd1_1_cpT_L7_g0 (c % 8)
  | 1 => Sd1_1_cpT_L7_g1 (c % 8)
  | _ => []
def Sd1_1_cpT_L8 : Nat → List Nat
  | 0 => [35374091468816, 65099542364176, 28512416170000, 13054241013776, 16053006499856, 18083478372368]
  | _ => []
def Sd1_1_cpT : Nat → Nat → List Nat
  | 4 => Sd1_1_cpT_L4
  | 5 => Sd1_1_cpT_L5
  | 6 => Sd1_1_cpT_L6
  | 7 => Sd1_1_cpT_L7
  | 8 => Sd1_1_cpT_L8
  | _ => fun _ => []
def Sd1_1_cbT_L4 : Nat → List Nat
  | 0 => [0, 2, 2, 4, 6]
  | _ => []
def Sd1_1_cbT_L5 : Nat → List Nat
  | 0 => [0, 2, 5, 6, 8, 8, 9, 11, 11, 12, 12, 15, 17, 20, 22, 26, 26, 30, 36, 38, 38, 39, 43, 45, 47, 49, 51, 54, 56, 59, 60, 61, 62, 63, 66, 68, 70, 72]
  | _ => []
def Sd1_1_cbT_L6 : Nat → List Nat
  | 0 => [0, 5, 10, 13, 16, 16, 17, 21, 25, 26, 27, 29, 30, 33, 37, 40, 41, 45, 47, 50, 51, 54, 55, 55, 56, 58, 58, 63, 64, 66, 68, 71, 71, 77, 80, 83, 84, 85, 87, 89, 90, 92, 97, 98, 99, 99, 103, 106, 108, 109, 115, 118, 121, 126, 130, 133, 135, 138, 143, 146, 148, 153, 153, 155]
  | 1 => [156, 156, 156, 160, 163, 163, 164, 166, 167, 169, 169, 171, 171, 175, 177, 178, 179, 181, 181, 185, 186, 189, 189, 191, 195, 196, 197, 197, 199, 201, 204, 206, 209, 212, 215, 217, 218, 220, 222, 228, 229, 230, 230, 235, 236, 239, 241, 244, 245, 250, 252, 253, 255, 258, 261, 264, 264, 267, 270, 271, 273, 276, 278, 280]
  | 2 => [282, 282, 283, 284, 287, 287, 289, 289, 295, 295, 297, 300, 305, 306, 308, 311, 313, 314, 318, 321, 321, 322, 324, 328, 331, 334, 336, 338, 340, 341, 343, 344, 347, 347, 348, 351, 354, 357, 357, 363, 366, 367, 368, 369, 371, 373, 374, 375, 377, 385, 386, 389, 389, 391, 393, 394, 395, 398, 399, 400, 403, 404, 404, 407]
  | 3 => [408, 408, 409, 413, 415, 415, 416, 418, 419, 424, 426, 428, 431, 433, 434, 436, 438, 438, 441, 441, 442, 443, 444, 450, 453, 453, 453, 453, 456, 457, 460, 460, 463, 465, 469, 471, 472, 474, 475, 475, 477, 478, 481, 482, 485, 486, 488, 492, 493, 493, 496, 496, 497, 498, 500, 500, 502, 504, 506, 508, 508, 510, 513, 513]
  | 4 => [514, 516, 518, 523, 526, 528, 529, 533, 535, 538, 541, 543, 545, 547, 550, 550, 551, 552, 556, 557, 558, 561, 562, 565, 567, 569, 570, 571, 571, 572, 573, 575, 575, 579, 582, 583, 583, 587, 588, 589, 589, 590, 591, 593, 595, 598, 600, 602, 606, 609, 610, 611, 616, 619, 620, 621, 622, 627, 629, 632, 635, 635, 637, 638]
  | 5 => [640, 641, 641, 643, 646, 650, 650, 652, 655, 657, 659, 660, 660, 662, 663, 665, 666, 668, 672, 674, 676, 679, 682, 684, 686, 689, 693, 695, 696, 697, 699]
  | _ => []
def Sd1_1_cbT_L7 : Nat → List Nat
  | 0 => [0, 3, 3, 6, 9, 10, 14, 18, 20, 20, 21, 23, 26, 26, 29, 35, 35, 39, 42, 45, 49, 50, 52, 53, 54, 56, 56, 56, 57, 61, 63, 64, 66, 67, 68, 72, 73, 74, 75, 77, 79, 81, 82, 86, 86, 87, 90, 92, 96, 96, 99, 100, 102, 105, 111, 115, 121, 124, 125, 127, 129, 130, 134, 135]
  | 1 => [138, 141, 142, 142, 143, 143, 143, 144, 144, 145, 149, 151, 154, 157, 161, 167, 167, 169, 172, 176, 179, 182, 183, 183, 183, 186, 186, 187, 189, 190, 190, 191, 192, 195, 198, 201, 201, 202, 202, 203, 206, 211, 213, 215, 216, 220, 221, 223, 223, 225, 226, 229, 231, 231, 234, 235, 237, 239, 241, 243, 244, 245, 249, 253]
  | 2 => [254, 263, 265, 267, 267, 270, 276, 280, 281, 284, 286, 287, 288, 290, 291, 292, 293, 294, 298, 299, 302, 303, 306, 309, 309, 310, 315, 317, 321, 325, 328, 329, 330, 332, 332, 335, 337, 343, 345, 349, 351, 353, 357, 360, 362, 364, 367, 367, 368, 369, 370, 371, 372, 373, 374, 376, 378, 384, 386, 386, 388, 388, 389, 392]
  | 3 => [393, 395, 397, 397, 397, 397, 400, 401, 404, 406, 408, 408, 410, 411, 413, 416, 418, 419, 421, 422, 425, 427, 428, 431, 433, 436, 438, 440, 440, 443, 446, 449, 449, 451, 451, 456, 457, 460, 464, 465, 467, 467, 469, 471, 474, 476, 479, 480, 481, 482, 483, 486, 490, 490, 491, 492, 493, 495, 496, 502, 503, 505, 505, 507]
  | 4 => [508, 509, 511, 514, 516, 516, 520, 522, 524, 529, 531, 531, 535, 535, 536, 536, 537, 541, 542, 543, 544, 548, 552, 558, 561, 561, 562, 564, 566, 568, 571, 571, 574, 576, 577, 578, 579, 580, 585, 589, 594, 594, 595, 598, 598, 599, 600, 601, 603, 604, 610, 613, 614, 617]
  | _ => []
def Sd1_1_cbT_L8 : Nat → List Nat
  | 0 => [0, 1, 2, 3, 6]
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
  | 0 => checkCutEntry dom_d33_1 roots_d33_1 7 s ws hint
  | 1 => checkCutEntry dom_d3_3 roots_d3_3 6 s ws hint
  | 2 => checkCutEntry dom_d5_1 roots_d5_1 6 s ws hint
  | 3 => checkCutEntry dom_d9_1 roots_d9_1 7 s ws hint
  | 4 => checkCutEntry dom_d17_17 roots_d17_17 6 s ws hint
  | 5 => checkCutEntry dom_d49_17 roots_d49_17 5 s ws hint
  | 6 => checkCutEntry dom_d35_3 roots_d35_3 5 s ws hint
  | 7 => checkCutEntry dom_d21_17 roots_d21_17 5 s ws hint
  | 8 => checkCutEntry dom_d67_3 roots_d67_3 5 s ws hint
  | 9 => checkCutEntry dom_d43_3 roots_d43_3 4 s ws hint
  | 10 => checkCutEntry dom_d29_17 roots_d29_17 4 s ws hint
  | 11 => checkCutEntry dom_d19_1 roots_d19_1 4 s ws hint
  | 12 => checkCutEntry dom_d97_1 roots_d97_1 5 s ws hint
  | 13 => checkCutEntry dom_d35_1 roots_d35_1 4 s ws hint
  | 14 => checkCutEntry dom_d99_3 roots_d99_3 4 s ws hint
  | 15 => checkCutEntry dom_d25_1 roots_d25_1 4 s ws hint
  | 16 => checkCutEntry dom_d57_17 roots_d57_17 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d33_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d3_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d5_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d9_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d17_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d49_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d21_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d67_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d43_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d29_17 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d19_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d97_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d35_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d99_3 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d25_1 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_d57_17 _ hc
  · contradiction
theorem Sd1_1_cutHit_sound {u ys} (h : Sd1_1_cutHit u ys = true) : ¬ RunD dom_d1_1 Sd1_1_goalM u ys := Sd1_1_cutHitH_sound h
def Sd1_1_symsG : List (List (Nat × Nat)) := [[((225176545447116 * 18446744073709551616 + 225176545447116), 14), (17361641481138401520, 60), ((4278255360 * 18446744073709551616 + 4278255360), 24)]]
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
theorem Sd1_1_z4_0 : span (Sd1_1_Z 4) 4 0 = true := by decide +kernel
theorem Sd1_1_z4_1 : span (Sd1_1_Z 4) 1 4 = true := by decide +kernel
theorem Sd1_1_z4 : ∀ i, 0 ≤ i → i < 5 → Sd1_1_Z 4 i = true := fun i _ hi =>
  (if h0 : i < 4 then span_ok Sd1_1_z4_0 i (by omega) (by omega) else span_ok Sd1_1_z4_1 i (by omega) (by omega))
theorem Sd1_1_z5_0 : span (Sd1_1_Z 5) 4 0 = true := by decide +kernel
theorem Sd1_1_z5_1 : span (Sd1_1_Z 5) 4 4 = true := by decide +kernel
theorem Sd1_1_z5_2 : span (Sd1_1_Z 5) 4 8 = true := by decide +kernel
theorem Sd1_1_z5_3 : span (Sd1_1_Z 5) 4 12 = true := by decide +kernel
theorem Sd1_1_z5_4 : span (Sd1_1_Z 5) 3 16 = true := by decide +kernel
theorem Sd1_1_z5 : ∀ i, 0 ≤ i → i < 19 → Sd1_1_Z 5 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_1_z5_0 i (by omega) (by omega) else span_ok Sd1_1_z5_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_1_z5_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd1_1_z5_3 i (by omega) (by omega) else span_ok Sd1_1_z5_4 i (by omega) (by omega))))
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
theorem Sd1_1_z6_17 : span (Sd1_1_Z 6) 3 68 = true := by decide +kernel
theorem Sd1_1_z6 : ∀ i, 0 ≤ i → i < 71 → Sd1_1_Z 6 i = true := fun i _ hi =>
  (if h0 : i < 36 then (if h1 : i < 16 then (if h2 : i < 8 then (if h3 : i < 4 then span_ok Sd1_1_z6_0 i (by omega) (by omega) else span_ok Sd1_1_z6_1 i (by omega) (by omega)) else (if h3 : i < 12 then span_ok Sd1_1_z6_2 i (by omega) (by omega) else span_ok Sd1_1_z6_3 i (by omega) (by omega))) else (if h2 : i < 24 then (if h3 : i < 20 then span_ok Sd1_1_z6_4 i (by omega) (by omega) else span_ok Sd1_1_z6_5 i (by omega) (by omega)) else (if h3 : i < 28 then span_ok Sd1_1_z6_6 i (by omega) (by omega) else (if h4 : i < 32 then span_ok Sd1_1_z6_7 i (by omega) (by omega) else span_ok Sd1_1_z6_8 i (by omega) (by omega))))) else (if h1 : i < 52 then (if h2 : i < 44 then (if h3 : i < 40 then span_ok Sd1_1_z6_9 i (by omega) (by omega) else span_ok Sd1_1_z6_10 i (by omega) (by omega)) else (if h3 : i < 48 then span_ok Sd1_1_z6_11 i (by omega) (by omega) else span_ok Sd1_1_z6_12 i (by omega) (by omega))) else (if h2 : i < 60 then (if h3 : i < 56 then span_ok Sd1_1_z6_13 i (by omega) (by omega) else span_ok Sd1_1_z6_14 i (by omega) (by omega)) else (if h3 : i < 64 then span_ok Sd1_1_z6_15 i (by omega) (by omega) else (if h4 : i < 68 then span_ok Sd1_1_z6_16 i (by omega) (by omega) else span_ok Sd1_1_z6_17 i (by omega) (by omega))))))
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
theorem Sd1_1_z7_18 : span (Sd1_1_Z 7) 4 72 = true := by decide +kernel
theorem Sd1_1_z7_19 : span (Sd1_1_Z 7) 4 76 = true := by decide +kernel
theorem Sd1_1_z7_20 : span (Sd1_1_Z 7) 4 80 = true := by decide +kernel
theorem Sd1_1_z7_21 : span (Sd1_1_Z 7) 4 84 = true := by decide +kernel
theorem Sd1_1_z7_22 : span (Sd1_1_Z 7) 4 88 = true := by decide +kernel
theorem Sd1_1_z7_23 : span (Sd1_1_Z 7) 4 92 = true := by decide +kernel
theorem Sd1_1_z7_24 : span (Sd1_1_Z 7) 4 96 = true := by decide +kernel
theorem Sd1_1_z7_25 : span (Sd1_1_Z 7) 4 100 = true := by decide +kernel
theorem Sd1_1_z7_26 : span (Sd1_1_Z 7) 4 104 = true := by decide +kernel
theorem Sd1_1_z7_27 : span (Sd1_1_Z 7) 1 108 = true := by decide +kernel
theorem Sd1_1_z7 : ∀ i, 0 ≤ i → i < 109 → Sd1_1_Z 7 i = true := fun i _ hi =>
  (if h0 : i < 56 then (if h1 : i < 28 then (if h2 : i < 12 then (if h3 : i < 4 then span_ok Sd1_1_z7_0 i (by omega) (by omega) else (if h4 : i < 8 then span_ok Sd1_1_z7_1 i (by omega) (by omega) else span_ok Sd1_1_z7_2 i (by omega) (by omega))) else (if h3 : i < 20 then (if h4 : i < 16 then span_ok Sd1_1_z7_3 i (by omega) (by omega) else span_ok Sd1_1_z7_4 i (by omega) (by omega)) else (if h4 : i < 24 then span_ok Sd1_1_z7_5 i (by omega) (by omega) else span_ok Sd1_1_z7_6 i (by omega) (by omega)))) else (if h2 : i < 40 then (if h3 : i < 32 then span_ok Sd1_1_z7_7 i (by omega) (by omega) else (if h4 : i < 36 then span_ok Sd1_1_z7_8 i (by omega) (by omega) else span_ok Sd1_1_z7_9 i (by omega) (by omega))) else (if h3 : i < 48 then (if h4 : i < 44 then span_ok Sd1_1_z7_10 i (by omega) (by omega) else span_ok Sd1_1_z7_11 i (by omega) (by omega)) else (if h4 : i < 52 then span_ok Sd1_1_z7_12 i (by omega) (by omega) else span_ok Sd1_1_z7_13 i (by omega) (by omega))))) else (if h1 : i < 84 then (if h2 : i < 68 then (if h3 : i < 60 then span_ok Sd1_1_z7_14 i (by omega) (by omega) else (if h4 : i < 64 then span_ok Sd1_1_z7_15 i (by omega) (by omega) else span_ok Sd1_1_z7_16 i (by omega) (by omega))) else (if h3 : i < 76 then (if h4 : i < 72 then span_ok Sd1_1_z7_17 i (by omega) (by omega) else span_ok Sd1_1_z7_18 i (by omega) (by omega)) else (if h4 : i < 80 then span_ok Sd1_1_z7_19 i (by omega) (by omega) else span_ok Sd1_1_z7_20 i (by omega) (by omega)))) else (if h2 : i < 96 then (if h3 : i < 88 then span_ok Sd1_1_z7_21 i (by omega) (by omega) else (if h4 : i < 92 then span_ok Sd1_1_z7_22 i (by omega) (by omega) else span_ok Sd1_1_z7_23 i (by omega) (by omega))) else (if h3 : i < 104 then (if h4 : i < 100 then span_ok Sd1_1_z7_24 i (by omega) (by omega) else span_ok Sd1_1_z7_25 i (by omega) (by omega)) else (if h4 : i < 108 then span_ok Sd1_1_z7_26 i (by omega) (by omega) else span_ok Sd1_1_z7_27 i (by omega) (by omega))))))
theorem Sd1_1_z8_0 : span (Sd1_1_Z 8) 4 0 = true := by decide +kernel
theorem Sd1_1_z8_1 : span (Sd1_1_Z 8) 4 4 = true := by decide +kernel
theorem Sd1_1_z8_2 : span (Sd1_1_Z 8) 4 8 = true := by decide +kernel
theorem Sd1_1_z8_3 : span (Sd1_1_Z 8) 4 12 = true := by decide +kernel
theorem Sd1_1_z8_4 : span (Sd1_1_Z 8) 3 16 = true := by decide +kernel
theorem Sd1_1_z8 : ∀ i, 0 ≤ i → i < 19 → Sd1_1_Z 8 i = true := fun i _ hi =>
  (if h0 : i < 8 then (if h1 : i < 4 then span_ok Sd1_1_z8_0 i (by omega) (by omega) else span_ok Sd1_1_z8_1 i (by omega) (by omega)) else (if h1 : i < 12 then span_ok Sd1_1_z8_2 i (by omega) (by omega) else (if h2 : i < 16 then span_ok Sd1_1_z8_3 i (by omega) (by omega) else span_ok Sd1_1_z8_4 i (by omega) (by omega))))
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
    [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 12, 13)] (by decide +kernel) (by decide +kernel) low_d1_1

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
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 15]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 fn 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100769__k11_aux

theorem PEqualNP.Outside.V_meta_100769__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920934765573702983060341956608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920934765573702983060341956608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_100769__k11_aux.upper, PEqualNP.Outside.V_meta_100769__k11_aux.lower⟩
