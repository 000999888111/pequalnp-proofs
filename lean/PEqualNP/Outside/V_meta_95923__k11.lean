import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95923__k11_aux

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

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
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

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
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

-- moveBits & lower_iso!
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

-- lower_slice!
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

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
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

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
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

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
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

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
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
    -- Use gvN_step directly on roots=roots:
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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1515373737377777151537373737777715153737373777771515373737377777
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x707777707077777373777773737777707077777070777773737777737377777
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xf0f3f3f0f0fffff3f3f3f3f3f3fffff0f0f3f3f0f0fffff3f3f3f3f3f3fffff
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x505373707077777151537373737777705053737070777771515373737377777
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x505053705075577151515371537557705050537050755771515153715375577
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (22, 6), (38, 6), (19, 17), (49, 17), (19, 18), (22, 18), (22, 20), (23, 21), (53, 21), (35, 33), (49, 33), (35, 34), (38, 34), (38, 36), (39, 37), (53, 37), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52)]
def r1sG : List Nat := [3, 3, 7, 7, 22, 38, 19, 49, 19, 22, 22, 23, 53, 35, 49, 35, 38, 38, 39, 53, 49, 51, 54, 53, 54]
def r2sG : List Nat := [1, 2, 5, 6, 6, 6, 17, 17, 18, 18, 20, 21, 21, 33, 33, 34, 34, 36, 37, 37, 48, 50, 50, 52, 52]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x83bbb4cc
  | 5, 0 => 0xfc6186b5b36517d0a5e2e6eb236d2b7b2352f7d623419d7911927a61
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00fa00facc00cc00cc00ccf000f000f000f033003300330033ff00ff00000000ff000000ff0000c800c800c800c8aa00aa00aa00aa
  | 0, 1 => 0x55005500550055c000c000c000c00f000f000f000f0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3256b5326a05325605326095356085327605325045
  | 6, 0, 0 => 0x325605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd9ebdff9e3c78985080fff8507e17f42cf5efebcf9cf
  | 0, 1 => 0xa1831851c38f061c38607a02f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc73e7e9860ceb1c38799e7cc5fff0007c07f000000700c78c5
  | 0, 1 => 0xf9c39d00000e0e3c7860fe03f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_87
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (22, 6), (19, 17), (19, 18), (22, 18), (22, 20), (84, 20), (23, 21), (85, 21), (67, 65), (67, 66), (84, 68), (71, 69), (85, 69), (71, 70), (86, 70), (84, 80), (83, 81), (85, 81), (83, 82), (86, 82)]
def r1sG : List Nat := [3, 3, 7, 7, 22, 19, 19, 22, 22, 84, 23, 85, 67, 67, 84, 71, 85, 71, 86, 84, 83, 85, 83, 86]
def r2sG : List Nat := [1, 2, 5, 6, 6, 17, 18, 18, 20, 20, 21, 21, 65, 66, 68, 69, 69, 70, 70, 80, 81, 81, 82, 82]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x72491b93
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff0000f000f00000000000f000f0f000000000000000f00000cc00cc0000000000cc00ccaa00aa0000000000aa00aaff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd4ff0afcf9cad4f90d6b5ff73bc6ffffa00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe007cf1c000f00c620da319c25fff000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 6), (38, 6), (22, 18), (22, 20), (84, 20), (38, 34), (38, 36), (54, 50), (54, 52), (116, 52), (84, 68), (86, 70), (102, 70), (84, 80), (86, 82), (102, 98), (102, 100), (116, 100), (116, 112), (118, 114)]
def r1sG : List Nat := [22, 38, 22, 22, 84, 38, 38, 54, 54, 116, 84, 86, 102, 84, 86, 102, 102, 116, 116, 118]
def r2sG : List Nat := [6, 6, 18, 20, 20, 34, 36, 50, 52, 52, 68, 70, 70, 80, 82, 98, 100, 100, 112, 114]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [130251158324742]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf93e2e6f9dfffff9d9efffe10
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0c639c31f5b8d8a7ffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (22, 6), (38, 6), (19, 17), (49, 17), (19, 18), (22, 18), (22, 20), (84, 20), (23, 21), (53, 21), (85, 21), (35, 33), (49, 33), (35, 34), (38, 34), (38, 36), (39, 37), (53, 37), (49, 48), (51, 50), (54, 50), (53, 52), (54, 52), (116, 52), (67, 65), (67, 66), (84, 68), (71, 69), (85, 69), (71, 70), (86, 70), (102, 70), (84, 80), (83, 81), (85, 81), (113, 81), (83, 82), (86, 82), (99, 97), (113, 97), (99, 98), (102, 98), (102, 100), (116, 100), (103, 101), (117, 101), (113, 112), (116, 112), (115, 114), (118, 114)]
def r1sG : List Nat := [3, 3, 7, 7, 22, 38, 19, 49, 19, 22, 22, 84, 23, 53, 85, 35, 49, 35, 38, 38, 39, 53, 49, 51, 54, 53, 54, 116, 67, 67, 84, 71, 85, 71, 86, 102, 84, 83, 85, 113, 83, 86, 99, 113, 99, 102, 102, 116, 103, 117, 113, 116, 115, 118]
def r2sG : List Nat := [1, 2, 5, 6, 6, 6, 17, 17, 18, 18, 20, 20, 21, 21, 21, 33, 33, 34, 34, 36, 37, 37, 48, 50, 50, 52, 52, 52, 65, 66, 68, 69, 69, 70, 70, 70, 80, 81, 81, 81, 82, 82, 97, 97, 98, 98, 100, 100, 101, 101, 112, 112, 114, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [113693807411457]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 181
  | 6 => 822
  | 7 => 577
  | 8 => 40
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee9a9518dda4520b94bfdf3289f5d2b4
  | 4, 0 => 0xffbeccf0ff087b3cfc4254a9f6bea874eac61426e9905999cfad369db3b8f3607989dd4d766f37c35efa80b83e67b912322193ff29ed91342902daf02497f9d40e01b52b08476d10
  | 5, 0 => 0x699da9f1691c7a366461158363fc7324631c09c362d1f4825fde02b25ee1271b5d18aec45a7c9e84596155ad5863ada658078a7a57061a9355d56e4154a02c8b527572e34ef3f1314e970db24e3b2be34b454a6c4a5c8e2346736ad4463ead17457630d9430adbc74258562541cf820f3cb774853a9338203a83609539dfd3ec39ab4ab9388fc2b831966c4e2f3301b32e4d130d2df3f1a22ababcf829fd542926191042252e59fe238c7b8d232983992150e7631ed7718f1a3c8f52183176af1396063d13384cd712a5d5ac127d74dc0fde31d40fc3dbed0da662120d9922450c3fd96b09ce6198093b38b506fa636104cfa9b903e0908401f32f6e01b5d6dc
  | 5, 1 => 0xb2292bd3b12747d7b03de0feaea67680ac106800abe4afd2aa8df213aa04b3bba7781bada70bc204a6aa42e6a4f7c5c5a3da52a0a35d75cea3270c99a2c78f2ba1af98f8a00b085d9f0bbffd9cb2806c9b40cd1199758a25995d0920954afd6b9546fff394851a0d93163d508fa9c6f48f898e2c8eade3e08ddacdb98be87ea28b5ad0ba8ac0fadc8a35d8bc8a33b4ce8967b20288e3719588bb10c588b3a04e871e99ae86b8b7ed8669bc308451cedd81f7825081eeb7f981bc0aed80a8b45c7fb4ba597df394e67dbab4517c512ae27be349ca7b8ffaa97b64da967a1ad9fe77040b29748ea8b77381d83c7159c3526e2318f66d3bb96b6bf85f4e6a092a23
  | 5, 2 => 0xfcb9e835fbd4c18cfb33fa4af503834ef4fb24ebf42832baf1377366f04785b7f0250928f0087611ee103db5ed423e4bed17ff36ec3a0ac2ebb28596eaa90dc2e92037e5e84972ffe49ac8e0e102c1fae07adf7cdd2e0188db8096e3db0634f9d83e7ca2d815cdb3d79b0e46d69ee52ad677f10fd64b6d4ad57fe1e0d5636fccd45b74b9d320a7aad2e8af60d2d48e0fd2820e96cf9d4b7acf5713dbcbd8b5abca33b363c7828172c678d5a4c656c36ec64bdc66c583fe71c565c83dc0abf20cbffaaed8bc9e0c5fb9608c44b5201129b4d339ff
  | 6, 0 => 0x11da9e6811d9e1f511b6084f10e0cb4b107e564c104b671f1000a21b0fc3dbed0f6563220f4099e50eda07e50ed154ba0e9e72680e6a93130df5f6e20d8c76e70d3aa97a0cc853320c7b80470c3918530c33698d0c09b0e20bef5afb0b46b4430aa0adf30a994f270a83aab509c4a1530991903708bd616608952b76089035f50858f10d08327f0707b123710754988506fb931806fa636106b8d6f606633fe9063afdfa063744f505f9e0a605ab3789059b4887058669c90565e53d04b6c8ed04707dea03e09084039bca4002bc26e302a6c851026ef918026e034601eca494017e1047016bcec9015ccc22010704f900f41e7800c0af2c0092ef4c000c0f92
  | 6, 1 => 0x2441bf7c2386820e22fa2c0c228162f22264839b22272f2e214ab2c3213d6a7e212aca6d20ea2f0320e6e9a720d9c71a206d093c2019c6761fcc5f941fc4d2a01fb7fa9b1f5171d71ec92f9d1e7d2d7c1e60709c1e5570141dfc03da1dee59f81dcee5ea1d6ebd441d2f51b71d0b76541cf1ebc31bbf30811b42e83c1b04980f1ace08e51a943ef51a858e801a45a4161a36497c1a00a54d1958578818f468de18ea216f18e237b71882c843182c5a521829682a17b6c12f170c92ad164fe456162a284f15fcd831155fe44d150b744d14dddf3f14c4664314ae3d66149f48a2147e9e8a1473815e145cf5bd14252aae132c9b5012468b5212073ef311e39e6b
  | 6, 2 => 0x383c962637944ba3371a3ecb3712cc733704256236aafd8d3674ec4835d6c9c735c4e9f035a3659d34f514db349c1028344bc8bf341a8fc033ac080f33aa7a0e32e2f03132d8023232ca5b333231c1c53223d9cc3215b3e73212d18031fd570f31edf67f31bb8e8531aac2c23167a96f315deb9230ec6fbf30e6b692304a33bd2f9326e52f4d86322e47cf042e300ca92d25b5c42b7805442ac28f242ac0faba2a8d4f002a4ba7462a43bc0529e81b3d299a608429611bef28b63f1c28964112286f3406285254af2822f73327ed42b5278f0125276fa6dc26ffa4c825c42ea625b3781a2509245624cafe1b24be4723248729cc246d9f9d246613ac24553092
  | 6, 3 => 0x4d99b2044d8ab3d24d0f5b314d04a4e54cb02eb74b6c3eec4b4d02904b46e2754b177c094ac28cc049d7b28a49049fbe48d4425f48d0729d48c73027489b2bf047e87d5f47a410b9466f5a35461eb0764582e7c3457a2e55456ea83644aa084643582e1b4337199242e770cb42a0fe0e429e14a8422c667b422bb5b9420ef5ce41b62ee541a1afe741739b7b414bde1340fc900a40b7f5f14010513e3ffddb293ff22d223f87c5c03f720e873f63970c3f365ad53f228a953ec94a3d3eb323d03e7c65ad3e1a964b3e0725353dfd6cc13d4fb04d3d1e0ba23cb7e0873c96c7913c886a283bd9d9263b83b2c13a0ef3c739d30975396f6611393ac20438f186ff
  | 6, 4 => 0x6287a2d6622aba9a62029d786166119460a8c2126087323b604be19d6037145c5f1fec355db4c19d5da3518d5da02d875d9af1555d66a0e25d18aec45d135c255d0c27a45cc8917f5c86d9315b0ca6295ad889af5aa989e25a414dc759c6899559ace4585968d2ca58937a20586fb8525865fa90584e9ef757ebcc485779c24356d65ccb56b2cd3c56930bb8567ddbf95608d1ed553387cb54e35e6554c8b97354a02c8b543309885314c12a52504ac65200ed4f51d2b04f517bcfb85168d0c3513dd1e5511b7098506989ae504154c6503ddb674fdb6d304fb56d7a4f69bc4b4f68cb564f409c844eed54794e5e025e4e28dc344e0353014dee9b5f4ddff579
  | 6, 5 => 0x7897e487789751b877e10f3777b58b2c7765934075c8c05d753d1fb5750862a1749def687489770e745e0c81744a9b6b7396f4ed732f8a3772d2be6772a963057296c6c8725c288c720366de71211ece70fb998770a5c85b6ff3e06a6fd4b8c16f3437716ef476836e8e1f2c6e86d3686e2318f66dd7c1d96d249bbe6cc0cb536c5339f86b9574846b8247d76b03379e6aef91bf6a9bc5cf6a4e98046a2abca16a27e70a69d370dc68e4603468a04e1868710c276863fbf96823de5c6821f993681653876808e3076769cc3a671c9e6f66759470663942516634a9316605a30b64a8249164980b2963cf13956341f29b632bce8a62eee31c62d5359c62aad3c3
  | 6, 6 => 0x8c9de60f8c4cea738bb7e97d8ba478678ba2a6a18b685d5e8b4833e08b1dcf798b05a8c18a628211893b67528922200a88e3719588a589fc88a2f90e88457215872e36dd87238d9f86ec79ea86b8b7ed86483e0a8624e19585ea98da85dde62485c3903d85ac418c8580c9a4857537b985319ed5850cc5d784d6420e84a5a29484236baf8398d695836ae8f5835f1d8c8346e12e82e436fb82c550b582c05b9881e60e3c81dcf70e8070dd3e7fce15e87fb23d667f9c469f7f2743147ee723747e4142967e1a37077d670ced7d45deef7d42af0b7cf134437c68edb87c68e5107c02018d7be96aab7ac059917ab9f4d57aaeb10c7a074d7179e044d478e18094
  | 6, 7 => 0xa0e84647a0e303d2a0db5eeba0cfc61ca0825fb19f9f4f119eccadcb9e828bda9e6b084d9d85a9549d808b169d304eae9d2ac8899d061e889cbce1c19cb90aa69c79d3549c17f6e29b880b7a9b7d48ab9b373f0b9991658d998c2fdd982c70a69805d88d974f185b972a8f9697011ae29645cd7a9611fa0695f388ac95a3b8d195858a7794b04f33946890f793e8fef893da8dc79311092892d30e069285958b927af01891ce39ca91c22aca91aaca0991727f01916ced759164150d914d034591422d3a9116206090fe3954907088b4904c834d9006b7188f4bacc88f4268f58f2b66848e3a5bbc8e312aff8d9d05fb8cf480cc8cdebb448cc3eb648ca70c0d
  | 6, 8 => 0xb3353c2bb334aa79b29dec62b20ee071b1c7aaa2b1a16512b15c38dcb0d252a5b0c7a8e8b07acadcb06138e8afc6e00bafc0815dafaaff09af3dbf50af15cf16aeb1e06cae144cedadc8085fada90976ad6c9ed4ac99c93bab32532eab16b87eaae1659eaa0c0567a9db4fa0a9d7cc31a9a61f7ea98e7169a8d3ec47a89c560fa841119ea8090927a7e14bbfa785c436a7609414a6fa68f9a6854380a5cb3586a5be19a9a5a43571a5a2923ba5598a5ba53cab04a52cb4ada5242c75a4dab3a5a4d19562a4977f73a4735cb5a40fbc0fa3da52a0a3bf9340a3a5dbf0a36351ada3374112a2a40bc9a1f5456fa1d5afcca1930d00a19166dea146add4a0f4342a
  | 6, 9 => 0xc294dff8c27a8a11c252915ec23bbe75c23b429ac229057dc1fe6304c1bac198c1af7d7fc19d57e6c193a762c1850b08c1725d41c08006b2c01df073bff6330bbfd1f157bf9007f0bf74b848bf47a399bf357cd6bebdefecbe8faf57be73b6aabe5b38fdbd29ff91bd0d60e7bcfd2222bcd7711abcb59e0ebc2b725ebbd1d526bbadf9c3bb75e529baffbbdbbaf91a7fba8fe03ab9dc4ccbb9da4b22b9422b1bb92a373bb929d7c1b91fd178b8c91b4fb8a08ad0b8661437b7ffbb30b7ef1e22b771d2ebb74e947ab7472d57b726baddb6f2b729b6973ea8b60fc8c4b58c0b52b519306fb50f724bb4fc0135b43aa50ab4389b39b435e2c4b412e7a2b365199b
  | 6, 10 => 0xd4ae7e83d46b1e2ad41e2431d3cbc9aad3c68d54d3bae44fd3ba80cdd38820aad38337e0d38262b0d373c4e4d2fd2c71d2e2d68ad1ab60eed137aaadd13629c7d0ca067bd0c3ff20d0b81ce2d03c0f27d031be4ccfe07d54cf000d1dce40ab83cdf594cacdf2f633cdb94820cd9cb120cced5c35cce90fd4ccc67b02cca21558cc63521bcc39113bcbd52291cbb0baf8cb66a89dcaddfb65cace8208cab28c69ca8e8775ca5ebb05ca570213c9175d91c8f6d7dfc887d2c1c8817525c81b7c9dc7857374c77b40b5c717bd7ac6ff8b21c65da756c5d06fd5c592ce15c547f556c502e672c4d4d179c496c202c47a3160c477beddc3ae0080c39dba51c2e15bce
  | 6, 11 => 0xed82ea7ded03bf79ec085b7feb787581eacda1e0ea713594ea3bbcc3ea0617d8e99a417ce98bb740e96dbd59e9553a5be8d48315e8a312b5e828e3dee8136cc6e7d5ce8ee7adb4d4e7a92fb0e78d391ae789408ce778bc94e7778b2ce70db58de6fb4973e6d48cd0e6ab762ae66e9462e5ab14e6e598e4bee54bb6f3e449d5e3e422cd46e28b1830e1f8139ee1a1e6d3e175c964e0b6e774e08013bbe07964a3e04157cedf952a18dee9c291ded73bf6de8dea2bdbc3c8bddb96f8cfdb58ba28dacb2a24da61837bda3c7df6d9436febd89c7907d863bfd1d84bc084d695d7d2d695cf2cd5e98c53d5bb52b7d58657c5d572e6afd55e7696d513eff1d508ac0f
  | 6, 12 => 0xffe8342fff411521ff1a299bfef584b5fe3c7409fde155eafd15e4a3fce8b746fcdf74dafcde52ebfcda15fdfcca4556fcb86c3dfc5fbd76fb8f8bb7fb406c5af9f63c82f917f8d7f8d7d82bf8cfa660f8a44449f7ee6c49f7e83228f7d3419ff78f9bbdf6829831f609592bf56057ebf4a50a83f3e61043f3dab8cff2de94dcf2b02afbf2ab7e44f217f57cf20619dff1a108e0f1869fa2f17c3027f17a8bb0f17270f2f12f025cf128825cf0de2674f0d8a20bf08528e8f053b1c8efc35216ef8c685def816660eec664c3ee5a6f40ee23721eeda1a5fe
  | 7, 0 => 0x19bbeabf18b39ffb18117ee517eaaf8f17d5641c178a9df51788d1ad1786905f176a78691737ab2816f987f316e2b82216bfbe0316ab1cc4169bafda169628ce164fe45615ac82ad1527dec914edab8d14543f84144b8616143049bc141068ae1349993b122985dc1187bfca1020b08a0f9c58b10f6563220f5842d40ef2b9110e9b0d340e6bfd2d0df5a29a0d8b40ac0cc8c6bb0c730dd40c0f5fe50bef5afb0b853ec70ac9f1760a83aab509e4a63d095f2c0509264cc0085ee89b07cdee1a05a2c166056e5461054b61180510ea7f0447ba2b043a100c02f4351c02b7c1cb01c6c79501a25af1016bcec900e57b52005894860047c90e0013884a000c0f92
  | 7, 1 => 0x3915c8b3389eb0313885bb833847de3e37d2487f37787828368b3f44354de8fd345aed4d3418b02733b4c17d336b1f0732a06b563273146f31ad259a3156816d3129b62e2fa4386f2e91f75f2e09f1da2d2aea032cd16d942c7660ee2c18afd32b18e4bf2ac0faba2a62c7212a5b8bb7299a6084293d8f86293808ff292c55cc28a74f8c28380d7927f7b49627019c2426a5da6b2695ba4b257209f42536d5d12451e8d623ba803323558415231af6912226c16921bbebb720f6098b20a1dd3e208029bc20786b83200bb9b71fdb03f01f7219181edcd1541e8278851e08bd771de1000f1d2f51b71d28449a1c4545841ba2468b1b9bad2c1b14db171a60f38d
  | 7, 2 => 0x55a81a3d54f94b3754e35e655432c092534014985274a286526be69851e7b30d51e18ea0516b562c51619f355159565950b4b1655095a062503c3246501c643950137b694fb56d7a4edae85f4ec1a13e4e4c53e14e4a27214e0f353b4de51c404db40bfd4d96db6f4d8ab3d24c387a284c026c324a42883c49efdc9049d7b28a4987d4fa48943256480baa0647eb42a24778819e4582e7c3457a7ca845491f7644fbf1ab442b4a9043b8fc70430c3cf14214ade740a5c60540976c824061a9a840552ebf3f5191923ebffbeb3e57e5893dffb7673d6536cd3cd8e3963cc8dea13c2c3ca83bfdc31d3be6379c3b1af7c73a3271b739809e653947b420393d861b
  | 7, 3 => 0x6e8b54746dd4fc126d82d35e6d2c3f376cfa4a3d6ca80bac6c19aef86c0037cf6bfe2a846b9ea1516b2803c46b141e516af03d376ad3d4086a9bc5cf6a5b061b6a4e980469eef55069d0f5a76981f9dd68c18cd868bc7bea68a91a6068a04e186776413566ab7b9565c860c0658e96d0652e58d16502e0db64f4aa6964d18cb464980b29642a015e6401fe6f63b542496390cb3c63548af5634bd18763039f2962ffe49b62d82733627bab786129d14d60f10ad15fce0b355ea706175e23572d5dbbdf6e5d9190a25d7870e45c8a50b55abe33c85a6619ed59cd4d195951a0b458f7489f58bdc56058a4851457ffa30157d2d3e557d1f6e05741ccb956510f6d
  | 7, 4 => 0x88413b2f87f1293987ce25af870c7ed485e85c6385e5317085c3903d858fe934850ef0a384eb154084d9840a84c38e0284b95f0e83bda2bb8397e52783792c09834f0cad82ee0ddf82e436fb827ec1ad827bf05e826fc0388241fd608218825681dcf70e81a0b6c7817a339a816f442381572bcf812c6ba280640038801658e67fe9432a7f8dc6797f53fc897d8a49607d077db57ceb13397c979d667c78e71c7b9afcd77b0c3a3c79e044d4796e2e19796b0cea79675eb6792a6484790b305e78edd714788e7f3978382b0c773ca50e75c101db75986228753fb1c074f539057486e23473da1a3673aa7b107370b1207326532f71af608e713a240b6fad8d06
  | 7, 5 => 0xa755c55ba6ec240fa6c1234ba606ceaea4348835a42fc0f9a42974bba36351ada3058ae0a26f9808a1ce1149a09e7c51a06a4b03a01865279ee3c44e9e012eda9d85a9549d5b78939d1fb3389d1b52099d145ff69d0e82e09c681b3f9c21a01e9b34a9dc9b08d8a69b006f679a0fd29199f8b87f99ee594a99d5cd5a97b38a8897393fbb96a71b47967cc30996475a6b96197ac695af760692fbfafd92efca3d91bc625491b10985917c1da590d842bd90cdca0390cdbd359093f345907b600a8f515e738df9b8d88d9bb81d8d26be568c9ed8f18c998ebc8b82cc898b4bf2108a741f498a65daca8a24dd2a89c15d6189419dd9891fffda88e3719588b02394
  | 7, 6 => 0xce360e7dce2f4b74cd6f62c8cd4aed19cd2b19abccf14fbbcccef40dcb91f9bccb219187ca119da5c9e4c72ec9334073c8ba4324c8acd7d5c88860fec6ff8b21c6cb2032c561b975c5580fd0c3d3c782c32d5628c236661cc220ecb3c2147f52c1bac198c14cb6e0beae3d26bc070673bb948494bb690351bb1cfa40ba86b80bba768e7eba54aadab988aadbb91d70d1b7f8594db73a2bf3b726baddb655fd5eb63da14ab62eca5ab5f1178ab5d13cafb59dcfffb59772bfb152957bb144af7db0b3e14bb00cc024af3cba3eace1eaa4acac4225ac74a098ac0285d9ab8fe1eeaac70fb7aa97b731aa1745cfaa0c0567a9981de2a96de1b4a84d4061a7844403
  | 7, 7 => 0xe69cb4a2e6826355e650365ae5d0f2f7e590e7f5e531045ce4ec3c67e47f18cce422cd46e3a43ba2e380603fe371475ae338c113e2e3556ae24e8f19e2026c9fe1da6333e1bfe3c0e14fe21be08d1d6fdfffffcadf952a18df152681de51a9e4dded0382ddb33992dd2f9a45dcd4d7f1dcc891a5dad1dbb1dab96939daaa1e49d934b397d9258256d91336afd89513fbd862bfc5d84f4eafd7eed8a7d70a55f0d6f174aad69cfe7cd667fd04d61f2136d5c4e459d525f279d44c9dbcd40e7f37d360e36fd33b58dbd329a4ced2e2d68ad276d73cd21de57ad20785f6d1cbb570d1b30fc8d1782012d13f6effd06f8f94cff66a26cfef6917cfb39fb8cf32a0be
  | 7, 8 => 0xfee325e5fe7f0466fe7280eafdd5d6eafdaa1356fd6d6e9afd2341effcb86c3dfc1593c9fbce600afb74ec09fb2103c3fab221f7fa45480bf9eada21f99e83bdf993e6e5f8ad5c21f8739231f7dcab5ef79ab2b4f74f4708f68df75ef682a279f648d889f610c9ebf5dc4082f4897741f4647da5f342635bf3036102f2fa1950f2a773c4f22c7303f1b43e60f14f0746f09cea16f08528e8f0626435f01f12d2f001b95bef9ab1c5ee61fca2edbd8510eda32f29ecec2e1cecd007a7ec97a388ec7dc5a4ebe34b33ebdd5badeb787581eb778413eaaaabf5ea34f54dea12bcc9e9fb6bf9e9d46dc5e9577184e8d1fd0ee8439f24e7d17529e7adb4d4e716cde7
  | 7, 9 => 0xff0a2e82
  | 8, 0 => 0xfee325e5fdf919b2f8ad5c21f8739231eda32f29e37a9bc3e1bfe3c0dcd4d7f1d3ddc970c5580fd0b81bd132b16773e6ab989b5c9c3a8c3992f883ab87baa2dc85e85c63850ef0a38381e5777fb503087ec2570e79675eb67364ddb36fad8d066c19aef86ad3d4086981f9dd66c2c4d16502e0db64980b2963548af55fbc4a4a5b2202474c026c323b40825b292c55cc23e6a55f200bb9b714543f840c0f5fe5
  | 9, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00aa00aa00ea00ea00aa00aacc00cc00cc00cc00cc00cc00cc00ccff00cc00cc00cc00ff00cc00cc00ccf000f000f0000000c000c000c00000aa00aa00aa00aa00aa00aa00aa00aaff000000ff000000ff000000ff0000fa00fa00f000f000ea00ea00c000c0cc00cc0088008800cc00cc00880088
  | 0, 1 => 0xf000f00000000000f000f000000000ff00cc00fc00cc00cc00cc00cc00ccf000f000f0000000f000f000f00000ff00ff00ff00ff00cc00cc00cc00ccff00cc00ff000000ff00cc00ff0000f000f000f000f000c000c000c000c0aa00aa0088008800aa00aa00880088ff000000f0000000ff000000c00000
  | 0, 2 => 0xcc00cc0000000000cc00cc00000000ff00ff00cc00cc00ff00ff00cc00ccff00ff00ff000000ff00ff00ff0000ee00ee0000000000ee00ee00000000880088008800880088008800880088ff00ff00a000a000ff00ff00800080fa00fa00fa00fa00ea00ea00ea00eaff000000f0000000ff000000f00000
  | 0, 3 => 0xfc00cc00fc00cc00cc00cc00cc00ccaa00aa0000000000aa00aa00000000f000f000f000f000f000f000f000f0ff00ff00ff000000cc00cc00cc0000ff00f00000000000ff00c000000000f0000000f0000000c0000000c00000ff00ff00f000f000ff00ff00c000c0ff00000000000000ff000000000000
  | 0, 4 => 0xff00ff00aa00aa00ff00ff00aa00aaff00ff00cc000000ff00ff00cc0000ff00cc00ff00cc00ff00cc00ff00ccff00ff0000000000ff00ff00000000f800c800f800c800c800c800c800c8f000f00000000000c000c000000000ff00f00000000000ff00f000000000f0000000f0000000f0000000f00000
  | 0, 5 => 0xff00ff0000000000ff00fffc00fc00fc00fc00cc00cc00cc00ccc000c000c000c000c000c000c000c0fa00f00000000000fa00f000000000f000c000f000c000c000c000c000c0ff00ff00ff00ff00000000000000005500550055005500550055005500550000ff000000ff000000ff000000ff
  | 0, 6 => 0xff000000ff00000000000000000000ee00ee00ee00ee00ee00ee00ee00eeff000000cc000000ff000000cc0000ff00aa00ff00aa00cc008800cc0088f800f800f800f800c800c800c800c8c800c800c800c800c800c800c800c8ff00aa00ff00aa00ff00aa00ff00aaaa000000aa000000aa000000aa0000
  | 0, 7 => 0xa000a000a000a000800080008000800f000f000f000f003f003f003f003f330033003300330033003300330033aa008800aa008800aa008800aa0088f0000000f000000000000000000000ff00f000ff00f000ff00f000ff00f00000000000000000ff00ff00ff00fff000f000f000f00000000000000000
  | 0, 8 => 0xcc00cc00cc000000cc00cc00cc0000ff00ff0088008800ff00ff00880088ff00cc00ff00cc00cc00cc00cc00ccf000f000f000f000e000e000c000c00000ff000f00ff000000ff000f00ffff0000000000ff00ff0000000000ffff000000ff000000ff000000cc0000fa00fa00f000f000aa00aa00000000
  | 0, 9 => 0xfa00fa0000000000fa00fa00000000fa000000fa000000fa000000fa0000f000f0000f000f00f000f0000f000fff00ff0000000000ff00cc00000000fc00fc00fc00fc00fc00fc00fc00fcf000f000f000f000c000c000c00000aa00aa00aa00aa00aa008800aa0088ff00cc00ff000000cc00cc00000000
  | 0, 10 => 0xff000000ff000000cc000000cc0000fc000000fc000000cc000000cc0000ff000000ff000000ee000000cc0000ff000000ff000000ee000000ee0000f000f000f000f0004000400040004000000f00ff00ff0000000f00ff00fffa00fa0000000000ea00ea00000000fa00fa00fa00fa00fa00fa00fa00fa
  | 0, 11 => 0xf000f000f00ff000f000f000f00ffff00f000ff00f00000000000000000ff00ff00ff00ff00cc000000cc0000ff000000f000000000000000000000990099009900990099009900990099f800f800f800f80088008800880088f000f000f000f000c000f000c000f0cc000000cc000000cc000000cc0000
  | 0, 12 => 0x3300cc003300cc003300cc003300cc3c003c003c003c003c003c003c003c0f00ff000f00ff000f00ff000f00ffea00ea00ea00ea00ea00ea00ea00ea0f00f0000f00f0000f00f0000f00f00f000f000f000f000f000f000f000fff00cc0000000000ff00cc00000000f0000f00f0000f00f0000f00f0000f
  | 0, 13 => 0x30003000300030033003300330033f800f800f800f800f800f800f800f8aa00aa0055005500aa00aa00550055ff00ff00f000f00000000000000000ff00c00000000000ff00c000000000cc00cc0033003300cc00cc00330033f000c000f000c000f000c000f000c03f003f003f003f003f003f003f003f
  | 0, 14 => 0xf000f000f000000000000000000000aa005500aa005500aa005500aa0055aa00aa00aa00aa00aa00aa00880088cc003300cc003300cc003300cc0033370037003700370037003700370037f800f800f800f80000000000000000fc00fc00fc00fc0000000000000000ff00f000ff00f000ff00c000ff00c0
  | 0, 15 => 0xfa00aa00fa00aa00ea00aa00ea00aa0f003f000f003f003f003f003f003ffc00cc00fc00cc00fc00cc00fc00ccc300c300c300c300c300c300c300c3ff008800ff008800ff008800ff0088ff00ff0000000000ee00ee00000000a500a500a500a500a500a500a500a5fa000000fa000000ea000000ea0000
  | 1, 0 => 0xfa00fa00fa00fa0000000000000000fa00fa00f000f000c800c800c000c0cc00cc00cc00cc0088008800880088ff00ff0000000000cc00cc00000000a000a000a000a000a000a000a000a0aa00aa00aa00aa0088008800880088ff00ff00f0000000ff00ff00c00000ff00ff00ff00000000000000000000
  | 1, 1 => 0x33003300330033ff000c00ff000c00ff000c00ff000cf000f000f000f000f000c000f000c0ff00cc00ff00cc0000000000000000ff00ff00ff00ff000000cc000000ccff00ff00ff00ff0000005500000055ff00ff00ff00ff00c000c000c000c00000000000000000ff000000ff0000
  | 1, 2 => 0xa000a000a000a000a000a000a000a8f008f008f008f008f008f008f008fff00ff0000003300ff00ff00000033ff00ff00ff00ff000f000f000f000fff00ff00ff00ff00ee00ee00ee00ee0000ff000000f0000000ff000000f0ff00ff00ff00ff00ff00cc00ff00cc00000000ff00cc0000000000ff00cc
  | 1, 3 => 0x8800ff008800ff008800ff008800ffff000500ff000500ff000500ff0005ff00ff0005000500ff00ff000500050500ff000500ff000500ff000500ffcd00cd00cd00cd00cd00cd00cd00cdff00ff00f000f000ff00ff00f000f00f000c000f000c000f000c000f000caf00af00af00af00af00af00af00af
  | 1, 4 => 0xff00ff00ff00ff00fc00fc00fc00fccc00cc00cc00cc00c000c000c000c0f000c000f0000000f000c000f00000ff00ff00ff00ff00ee00ee00cc00ccff00ff00ff00ff00ff000000ff0000330033003300330000000000000000cc00c800cc00c800cc00c800cc00c8bb00bb00bb00bb0000000000000000
  | 1, 5 => 0xcc00cc00cc00cc00fc00fc00fc00fcff00aa00ff00aa0000000000000000fc00fc00f000f000cc00cc00000000ff00ff00ff00ff000f0000000f0000aa00ff00aa00ff00aa00ff00aa00ff0000aa000000aa000000aa000000aaff00ff00ff00ff00c0000000c00000aa00aa00bb00bb00aa00aa00bb00bb
  | 1, 6 => 0x300030003000300000000000000000f000f000f000a000f000f000f000a0ff00ff00ff00ff000f000f00000000ff00ff00ff00ff000c000c000c000cf000f000f000f00080008000800080ff00ff00ff00ff00cc00cc008800880f003f000f003f000f003f000f003fff00ff00ff00ff00aa00aa00000000
  | 1, 7 => 0xff000000ff000000c0000000c00000ff00ff00ff00ff000000ff000000ffbb00bb00bb00bb00bb00bb00bb00bb220022002200220022002200220022fa00aa00fa00aa00fa00aa00fa00aaff00ff0000000f00ff00ff0000000ff000f000f000f000a000a000000000fa00fa00f000f000fa00fa00f000f0
  | 1, 8 => 0xff00ff00ff00ff00cc00cc00000000ff00ff0055000000ff00ff00550000e000e000e000e000e000e000e000e0ff00ff00ff00ff000000f0000000f0ff00ff000000aa00ff00ff000000aa000000000000000055005500ff00ffff00ff00ff00ff0000000000cc00ccff00ff00ff00ff0088008800880088
  | 1, 9 => 0xff00ff00ff00ff00c800c800c800c8ff00ff000c000c00ff00ff000c000cff00aa00ff000000aa00aa00000000000000000f000f00000000000f000ffa00fa00f000f00000000000000000ff00cc00ff008800ff00cc00ff0088ff00cc00ff000000000000000000000f000f000f000f000c000c000c000c
  | 1, 10 => 0xff00f000ff000000ff00f000ff0000500050005000500050005000500050ff00ff00ff00ff0000000f0000000fff000f00ff000f000f000f000f000f0000000000000000ff00ff00ff0000ff00f000f000f000ff00f000f000f0fa00fa00fa00fa00c800c800c800c800000000ff00f00000000000ff00f0
  | 1, 11 => 0xff00ff00ff00ff00ff00ff00cc00cc000000000000000033000000330000ff00ff00c0000000ff00ff00c00000f3000000f3000000f3000000f30000fe000000fe000000fe000000fe0000000000003300ff00000000003300ff550055004400440055005500440044ff00ff00ff00ff0003000300030003
  | 1, 12 => 0xff00ff00f000f000cc00cc00c000c0f000f000f000f000f000f000f00000ff00ff00ff00ff0044004400440044f300f30000000000f300f300000000ff000000fa000000ff000000fa0000ff000000ff000000ff000000f00000ff00ff00ff00ff000f00ff000f00ffff00ff00ff00ff00000000000f000f
  | 1, 13 => 0xcc000000cc000000cc000000cc070007000700070007000700070007000000005500550000000000550055f000f000f000c000f000f000f000c0ff000000ff0000000f0000000f0000f000f000f000f0000000f0000000f0ff00ff00ff00ff00cf00cf00cf00cfcc00ff000000ff00cc00ff000000ff
  | 1, 14 => 0xff00c000ff00c000ff00c000ff00c0cc008800cc008800cc008800cc0088ff00ff003300330000000000000000cc00cc00cc00cc00c800c800c800c8ff003300ff003300ff003300ff0033330000003300000033000000330000f000e000f000e000f000e000f000e0cc00ff00cc00ff00cc00ff00cc00ff
  | 1, 15 => 0xfa00fa0000000000fa00faf000f300f000f300f000f300f000f30f000f000f0000000f000f000f0000fa00f000fa00f000fa00f000fa00f0ff00ff00ff00ff000000ff00000000ff000000ff000000fa000000fa00000000000000000000fa00fa00fa00fa0000000000000000f000f000f000f0
  | 2, 0 => 0x7700000077000000770000007755004400550044005500440055004400000000ee00ee0000000000ee00eefa000000f0000000fa000000f00000000000000000000077007700770077050005000f000f00050005000f000ff000f000f000f000f000f000c000c0f000f000f000f000f300f300f300f3
  | 2, 1 => 0xff00ff00ff00ff00ff00ff00000000f000c000f000c00000000000000000ff00ff00ff00ff00cc00ff00cc00ffcc00cc00c800c800cc00cc00c800c8aa00ff0000000000aa00ff0000000000000000000000003300ff003300ffcc00cc00cc00cc00cc000000cc0000ff00ff00ff00ff00cc00cc00c000c0
  | 2, 2 => 0x3300330000000000330033ff00ff00ff00ff000000aa000000aacc00cc00cc00cc00ff00cc00ff00cc000033000000ff00000033000000fffa000000fa00000000000000000000ff00ff00ff00ff0000003300000033ff000000fc000000ff000000fc0000050005000500050005000500050005
  | 2, 3 => 0x55000000550000005500000055000000007700770000000000770077f000f000f000f000c000c000000000ff00ff00ff00ff00f000f000f000f01100110011001100110011001100110000000000000000ff00cc00ff00ccea00aa00ea00aa00ea00aa00ea00aa0000000000000000ff00f000ff00f0
  | 2, 4 => 0xf0000000f0000000f0000000f0000f300f300f300f300000000000000000000000000000000fc00fc00fc00fcff00ff0011001100ff00ff00110011ee000000ee000000ee000000ee0000030003000300030003000300030003ff008800ff00880088008800880088f000f000c000c000f000f000c000c0
  | 2, 5 => 0xf000ff00f000ff0000000000000000ff00ff00ff00ff00aa00aa00aa00aaf000ff00f000ff00f000ff00f000ff0000f0000000f0000000f0000000f0ff00ff00f0000000ff00ff00f00000ff00c000ff00c000c000c000c000c0ff000000ff000f00ff000000ff000fff000f00ff000f00ff000f00ff000f
  | 2, 6 => 0xff00ff0033003300ff00ff00330033330033000000000033003300000000ff00ff00ff00ff00cc008800cc0088ff00ff00ff00ff000a000a000a000a00000f0000000f0000000f0000000ffc00f000fc00f000cc000000cc0000f000ff00f000ff000000ff000000ff000033000000330000003300000033
  | 2, 7 => 0xcf00cf00cf00cf00cf00cf00cf00cf0c000c000c000c000c000c000c000cf300f300f300f300f300f300f300f3300030003000300030003000300030cc00cc00cc008800cc00cc00cc0088f000f000f000f000c0000000c00000f000f000f000ff00f000f000f000ffff00ff00ff00ff00cc00c000cc00c0
  | 2, 8 => 0xff00ff00ff00ff00cc00cc00cc0000ff00ff000f000f00ff00ff000f000f0f000f00000000000f000f00000000ff00f000ff00f000cc00c000cc00c0f000f000f000f000e000e000e000e0ff00ff00cc008800ff00ff00cc0088000000000000000033003300ff00ff0000fa000000fa000000fa000000fa
  | 2, 9 => 0x30003000300030cc00cc00cc00cc00cc00cc00000000af00af000f000f00af00af000f000f0000000000000000ff00aa00ff00aaff003300ff0033000000000000000000000000000000003f003f003f003fff008800ff00880000000000000000ff000f00ff000f0000000000000000
  | 2, 10 => 0xff00000000000000ffff000000ff000000aa0000000000003300ff003300ff003300ff003300ff0000000000000000f0000000f000000000000000000000ff00ff00f000f00000ff000000ff003300ff003300ffff00ff000000ff00ff00ff000000ff0000ff00000000000000ff00000000
  | 2, 11 => 0xff000000ff00000088000000880000000033000000330033003300330033aa00bb00aa00bb00aa00bb00aa00bbff00ff00ff00ff00000000000000fff000fa00f000fa00f000fa00f000faff00ff00ff00ff0005000500050005320032003200320032003200320032ff000000ff000000cc000000000000
  | 2, 12 => 0xff000000ff000000f0000000f00000ff00ff00a000a000ff00ff00a000a0000000000000000000000000ff00fff000f000a000a000f000f000a000a000000000f000f00000000000f000f0f000f000f000f000a000a000a000a000000000ff00000000000000ff0000ff00ff00ff00ff00ff00ff00f000f0
  | 2, 13 => 0xfc00fc00f000f000fc00fc00f000f0ff00ff00aa000000ff00ff00aa0000cc00cc00c000c000cc00cc00c000c0f000f000f000f000f000f000000000ff00ff00fa00fa00ff00ff00fa00faee00cc00ee00cc00ee00cc00ee00ccfc00fc00cc00cc00fc00fc00cc00ccff00aa00aa00aa00ff00aa00aa00aa
  | 2, 14 => 0xf000f000f000f550000005500000055000000550000ff00ff00ff00ff0033003300330033ee00aa00ee00aa00ee00aa00ee00aa00000000aa00aa0000000000aa00aaff00ff00ff00ff00f0000000f00000ff00ff00fc00fc00ff00ff00fc00fcff00fc00ff00fc00ff00fc00ff00fc
  | 2, 15 => 0xff00ff00ff00cc00ff00ff00ff00ccee00ee00cc00cc00ee00ee00cc00ccfa00fa00aa00aa00fa00fa00aa00aacc00c000cc00c000cc00c000cc00c0ff00ff00ff00ff00a000a000a000a044004400440044004400440044004400000000cc00cc0000000000cc00ccff00ff00ff00ff00ff00f000ff00f0
  | 3, 0 => 0xff00ff00ff00aa00ff00ff00ff00aaff00a000ff00a000ff00a000ff00a0ff00fa00ff00fa00ff00fa00ff00faff00ff00ff00ff00aa000000aa0000ff00ff00ee00ee00ff00ff00ee00eefc000000fc000000fc000000fc0000fe00fe00fe00fe00fe00fe00fe00feff00ff00ff00ff00fa00fa00fa00fa
  | 3, 1 => 0xff000000ff000000ff000000000000000000000000000055005500550055ff00ff00ff00ff00ff000000000000ff000000ff000000aa000000aa0000ff00aa00ff000000ff00aa00ff0000ff00ff00ff00ff00ff00ff00ff0000ee00ee00aa00aa00ee00ee00aa00aaf000f000f000f000f0000000f00000
  | 3, 2 => 0xff00ff00ff00ff00ff00aa00ff00aac0000000c0000000c0000000c0000000000000000000000000ff000000ffff000000aa000000ff000000aa0000ec00ec00ec00ec00ec00ec00ec00ecff00ff00ff00ff00ff00ff00aa00aaff00ff00ff00f000ff00ff00ff00f0ff00ff00ff00ff00f000f000000000
  | 3, 3 => 0xff00ff00c000c000ff00ff00c000c0550055000000000055005500000000ff00ee00ff00ee00ff00ee00ff00eef000a000f000a000f000a000f000a0fc00f000fc00f000fc00f000fc00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x58281260803818c0a0401980802003
  | 4, 0, 0 => 0x120084603404018440340587418094108803e03401000141e402874380340d818340340c8080e0640c018080340105c140940b02c140340a81414034010501413409008220640803c1c0340283418034
  | 4, 0, 1 => 0x13808020641309414034
  | 5, 0, 0 => 0x1a8340c031528903a061a0c1448021902806a24010cc64035120c40c0a1828080c0a018bd40a0d0300c54a060500c502f5120b85a0314289020060500d458200300c54a2401018560351201856031428900406050a54040d0302454a240302852285
  | 5, 0, 1 => 0x120080c0a1e28900432018ed442200300c70a1806818522a50b02c3a0c01a890042b0184d40432018bc70a241d0803e0350a8143a0c01a8083a140604d44c020302806a1007818063751c8601a0601a8900432148e1442200300c6ea24010d814135
  | 5, 0, 2 => 0x12018063e1428083a47048a948c020302806a24010748a0950803c063d15289004440300d41e060190c54a420e818062a5138080c0a0f289082060500d44220018f454a27010740c4051200822061fa8083a0c0b8254200f0300c70a240100c7c3d5
  | 5, 0, 3 => 0x120080c0329a8800c03290a9404510302806a24011403e035279380c031c28089a06018a9448350e91406a4c0101814035108800c0315289004070302944802258ac06a240101894035120080c0a24a858041d2400d4480b0302806a2401018063e5
  | 5, 0, 4 => 0x803c0c032e28603a060e00d448020316406a2401074b62a5120085a032d28900c59018a1442200601806a020e87c062f512094b00a01a8900a1d2b80d448250e95806a1806818063751200814031ea8903a550300d4480a018f450a242a01814035
  | 5, 0, 5 => 0x120083e033128080c0a148bd4c21d0315c06a2430018062a5120085c2d14a89004060500d44802030cc06a180681806385130083a4501a8900c0a018a1430060197c54a10078300c035120080c2b14a85804170500d442200300cbca2612874ba035
  | 5, 0, 6 => 0x120c806281c2890042e019a1404140302806a24010b8640351207406671528601a031e8a9448020199854a02170b4062f50113c0c0a01a89004010300d442060199454a24080741c0350c8080c2201a8900464098e1404061580c5ea240300cc62a5
  | 5, 0, 7 => 0x230083a4501a890d2581e0a94044f1900c70a24010c80672512008640338a890e0060d00d448021680cdea24011b88a035010740c6d15288404060500d4200f0300cd8a6106818062a51200864031c29ac4006018a94041d3500c54a24011a43e035
  | 5, 0, 8 => 0x120080c291f289010060500d4041d060003ca39108800c035011e80c0a01a89004063c8a9448780302806a2110018063b5121380c0a01a8601a06019dd448020002806a24011a45c035120740c761528900406051d54481d3a00c54a240100ce6385
  | 5, 0, 9 => 0x408080c0a01a8080c031f0bd4300d0300d00a1b0101814035108800c291528900a020500d4481d0315c78a24011fc0c0a5120080c033f2890047d0500d424020302806a24011f0062a51c8401e0601a8409e06018a94487b0302806a18068300c035
  | 5, 0, 10 => 0xa8600c0a01a890041f1680d448020301006a0b0e818122a5120083e0a01a890040a01a154c2020302806a410e819080351200856031ea8909c32418a9448020302812a2401028523d512074a80641289004061494d4200f030a454a24270c806385
  | 5, 0, 11 => 0x24010190c035260740c5701a8984a1d0600d4040a018f45ea240e818ae495
  | 6, 0, 0 => 0x12094d258018a980024010181429512008dc06019c9848020322406626120081a06018dd848020600c7a626120844006018a9804880e818062f6120083a03398a984c020e818062a6120403a06019718484e0e81806876230083a06018e180406149885e2a6130943a06018a9848020e8300c296
  | 6, 0, 1 => 0x120740c5d018a18480b0e81806386120083a0601a2d8488e0300cc42a612074063d140dd800240101856035120e84006018ed848020e818525e6120091a06018a98481d0300c508c6120403a0c0300d848250e960782a6120080c0a01a0d8481d0300c508b6120083a0601a29848023201806386
  | 6, 0, 2 => 0x120740c03478a1848910e818ae036010740c03480a98041d1b050262a6120080c0a01a3d848310e8300c306010741806018bd8044f0300cc42a61c89074200300d848700101814036120083a062e80d83a0c0300c502f612008dc031e8a98040c03028062f6138083a1e1e8a9848020e81852806
  | 6, 0, 3 => 0x120080c984b8a9848020300d2c2a6230083a031e8a98481d10018782a61c8909c1d0300d92a020e818062a6120083a57018f58000203028062f5120083a0601a3d848020e81838036120083a031ea51848020e830640361200926060500d80024010b85a035120748a06018a18481d0300d242a6
  | 6, 0, 4 => 0x122783a06018a993a020e818062a6120740c3c140a9804140300cc42a612008a00641a1d8481d0300d382a6120083a9b018a98729a0103c0c03612094041d1700d8041d0300c5e806120083a360604d848690300c502a6120091006019898041d0300c5e5e6120943a58018dd848020300d322a6
  | 6, 0, 5 => 0x12008a0060500d848310101814036120094a06018a9848020ea900c0361228c3a062b80d848020681806386120083a2e018f58480b0e80c7a2a612074063d14289848020ea84062a6120e84006148a9848020e80c7aa0612008a006019b1848020300cbe2a6120740c034f8a98480234818062a6
  | 6, 0, 6 => 0x130083a0c0300d848020e81806ac6120740cab550a9848021680c7a386121383a06148a98481d018f450386120083a065480d848020e818680361c890f61d0300d848020e819502a612008180601989842020300cc42a60b0083a17018dd848025381814036120083a0c5300d8480c0300cc4286
  | 6, 0, 7 => 0x1c890044b1680d848020300cc45e6120083a065900d9340207818522a6120083a06149b18486e0300c502a6120080c03588a9848020e80d603d6138740c1e140a9848410e818062a6120095e1d0300d848020e80c7aae6120083a065680d84802030280630612008dc2d018a982a020e818122a6
  | 6, 0, 8 => 0x4d0401e06018a9848100e818066c6120083a061580d848025b018062a6120080c570500d8481d0300d2828612008a006148e18041d030a45e376120080c0331201848020e81814296120080c03312d5848020300cc4b46120091a0c0300d848020e81806b361d0800c03178a987224011400c836
  | 6, 0, 9 => 0x120083a2e1680d848020300c7c2a6010740c03179b182c240101814036121383a32018a982a050e818062a6120081a031e8a9848020e818ae036010742806098a988c1d0300c502a6270740c03178a9848250e818ae036120083a0601a51848250e96006386120083a031e9c58481d0315c06286
  | 6, 0, 10 => 0x11400c03178e1848020e8197e03612074063d5f0a1848020eaf5782a612008962d148a984802170185a036122ec3a06180a9974020e818062a6120745c06018a1848020e81806b96120097006018dd82a350e818062a6120083a031eadd8041d03028062f6120085c060500d8044f0e81806376
  | 6, 0, 11 => 0x1c984041d0300d8f61d0300c5e2a6120083a450184d848061680c50386120080c29310dd848020e80d803d61389004060500d848020e8300c3c612008a032018e187224010740c096120083a031eaf984802348300c0360b0083a17018e18722401074523d60b02c3a06018a98481d0300c50a26
  | 6, 0, 12 => 0x120080c03640a9804500320c5e2a60112c5a03178a9848020eb1c063d6630083a06148a98041d030a45e386120080c294a189848026281806386120740c03143119861d0300c502a6121380c03310a98041d0a01806376120740c03580a18481d0300c50ae6120083a0601b09848020e81806c16
  | 6, 0, 13 => 0x12009700601b2d84e020e8300c1e6120080c2d019c58481d0300c5071612008a032418a98480228018063b6123283a06018a9872020e80c7a2f6010740c17048a9848020300cc46c61202c3a0601b25848020e81852876121043a0c0300d872150c0740c036120603a062b80d848020e81806c46
  | 6, 0, 14 => 0x12074a806018a98044f0e81806386120083a066780d8c2020e818522a6120081a06018a982c0206818062a6120089632018a98482506818062a6120340c03140a999c020300cc42a6010180662178dd848020e81806cd612008dc0c0300d8480203028066260103c0c03660a9842020e81806376
  | 6, 0, 15 => 0x120081806018f98481d0300d7c286120080c0a0d00d82a180e818522a61c8903a06148a1848020e819a20364d09004060500d8041d0300c5e876010740c03680a988c020e8300c03612074063d140a9848025c01806386121ec0c03310a9848020500c7a2a6120089603340a98040601a50c42f6
  | 6, 1, 0 => 0x1c89004031e989848d710018062a6120080c036b0e1848020e818340360113c4006018a9848020ea24063d6120083a0601af9848020e81806d56010740c09178a98481d0300d80286120083a0601b5184802030a4c4386120083a3201a1d9a624010740c036123484006018a98041d148f45e2a6
  | 6, 1, 1 => 0x10740c03178ed848020681806776120740cc7018a1848020e81806de66e8083a06018a9848dc0e80c7a2a6120943a58018a987224080740c036000900406018f9448020e8300c4961236c3a06018a98041d0300db42a61202c3a0c0300d848020e819b22a6120083a0601b618041d0a01806386
  | 6, 1, 2 => 0x1238c3a06018a9848020601806c86120080c033121d898020e8300c0361c890621d030c18483a1001806376010180662178e1848025c00c7a2a6123883a06018a9842020e818063861c8740c03140bd8481028018062a60113c3a031e8a9848020e81806e16120083a0601b819be020e81908036
  | 6, 1, 3 => 0x12008961d2280d8041d0a00c7a2a6108084006018a9848060500c502a6120080c09310a98484e0e8180637612009101d018f5848021680c2638612008523d310a9848020e819ce0360b0742e03140a987224010746403612009cc06018a9848020e81806e56000844006018a9404e40e80c7a2a6
  | 6, 1, 4 => 0x120080c03310ed8041d07818122a6120080c890500d8480206028063d60e8185228178a98481d0300c50ea612074a80c0300d8001007818062a54d0081e06018dd8481d0300c502a6120081a0c0300d8c2020300cc42a61c890041d1b04d84802748180662612075d006018a9848100e818522a6
  | 6, 1, 5 => 0x120081a0601a018480276018062a6120083a32148a9804031e9885e2a6010401e06018a9848020e81912036120083a0c018f5842020e80c7a2a60a8600c03310a9872240300cc4286120080c03313ad8041d030a45e2a6120740c89018a1848020e81806ea61207418031e8a1832240101814036
  | 6, 1, 6 => 0x120080c0a018f9848b80300c502a6120e84006018e18481d7800dde2a6278740c03140a9848020e80c7a5e6123703a06018a9848910101814036122383a06018a9848020300ddc2a6080740c03178a987226010740c03600090040a018f54487b0e81806376010740c1e768a98c2020e818068c6
  | 6, 1, 7 => 0x123dc4006018a9848250ebd8062a6121383a06018e18480614988502a6010746403178a9848020e818063e6120083a031ebd5848020ebd0062a6188740c30178a9848f30e80de42a612008a006418dd84802258b406376120080c0a1100d848250e830b0036120083a031ea018480278818062a6
  | 6, 1, 8 => 0x108744006018a982c020e8302e036120740c03143ed848fa0e818062a61228c04060500d8041d1b04c5e2a6130083a06148a9848027c8740c0364d0081e06018e18c2020e818782a60e8500c03140a9848020e8189003630808d206018a9848020ebe00c296120080c29310a9848880e81806286
  | 6, 1, 9 => 0x120083a291e8dd80c03310a05e2a61c89004690300d848020e818528c61200a0206018a98481d0601806286120e840031e8a98421d0300c502a61200a000601a3d848020601814036010740c037f8a9848100300cc42a6120300c0a018a1848027f018062a6120080c037e8a9848027e01806386
  | 6, 1, 10 => 0x80741e06018a9848021001814036010741806148bd800240302806285010740c03828a9849040e818062a601075f006018bd84831030c0c42a6010180662178a9848020e81812376120083a062e8a582a240101814036121ec3a06018e1848020e81807036120080c03810a987224010740c3c6
  | 6, 1, 11 => 0x120083a0601ad1848020e81a1003612008a006418e184802258b406386120080c0a018a18481d0300c50806120740c03838a9848020e9140c296120088a061580d848020e818528f6120740c0314179848020e81a0c2a60009004060500d448021900cc42a6121383a031e8a98c2020e81806376
  | 6, 1, 12 => 0x12008a0031e8e1848020ec30062a60e81a1603140a987227010740c1e6120083a0601c298041d018f45e376120083a0a018f58041d0300c5e8c60a8603a06018dd848021b01814036120086c13310a9848020e832120361209404060500d848020ea4c0c8264d0081e031e8a9848020e80c7a6c6
  | 6, 1, 13 => 0x8789004060500d848020ec340c03612008d20601c39848b882018062a612008962d019c584802088181403612009700c0300d8481d86818062860b0083a47018a98480203028063d60b090041d2280d848250e91c062a60113c3a0c0300d87224011b80c036010740c5d018bd8480234818522a6
  | 6, 1, 14 => 0x12008a0831e8a9849110e818062a6120080c580500d848020e8a47a38601074280c0300d87246010740c036130080c03310a9848020601852626120083a062b00d848350e8180637612009f006019898041d22818062f6010740c03478bd848020e8a47aa26121ec3a031e8a9848020300e20386
  | 6, 1, 15 => 0x12454041d0300d848020302806296120080c83880a987224058740c036120080c03312318c2020e81806386120080c98018e182c020e800062a6010740c3c178a98483a10018062a6120740c038a0a9804690300c5e2a6121383a0601c4d848020e81812386120083a0601c498481d030a450376
  | 6, 2, 0 => 0x120403a06018dd848020e81852946010742e038b8a98040c0300cc42f6000900432018e1448fc10018062a6120740c03144598484e0e818062a6108083a0c0300d84802031740662601074063d17a89848020c018140361200a020c0300d848020e818065a612008063d310dd848020302806826
  | 6, 2, 1 => 0x120088a060198984802030285a036120740c0a018a1848020300d1e62601074063d178e184802018f5286260a8603a06018e18491a010740c036120083a062b8a5848020ec640c2a6120080c170500d9340f0300c502a6120740c03141b184c020e818ba03612460041d0300d84802280b80c036
  | 6, 2, 2 => 0x1202c3a06148a984802370c8062a6120083a091e8a9848020e8c8063766f89004060500d848020e81a3a036011b80c03178a999c020e818062a6120c43a06180dd848020e818140361200a38060500d848500300c50386120083a031ea1d842020e818065e6120083a138d8a983a06018a05e376
  | 6, 2, 3 => 0x12008063d31289848020e8d8263761c890040d0300d848020e818072161200a4006018e18041d0315c062f612008fa2d018a9848020e81852a260a8601a06018a98041d0300d282f6308083a031e8a989e4e0e818062a6120740c308f8a984802030f0c42a6010740c038f0a9848020e8b80c296
  | 6, 2, 4 => 0x120080c03312b1a48020e818062a60a8603a031e8a984802258b4062a61c8903a031e8a1848020e81852ae6120764606018dd848020e8300c756120080c0a018bd848500320c502a61212c5a03140a984802030b45238612008a006019c58001806818062a5120740c29140e1848021680e442a6
  | 6, 2, 5 => 0x1d0844006018a984e0203078c42a61200896891680d8041d17018062f6120083a069500d848060198850376124a43a06018a984a610e960062a6124a00c03938a9848020e818788c6010601a06018a9848020e80c7b26612008063d310e18045027818063861200a4a1d0300d8480234818068c6
  | 6, 2, 6 => 0x10740c0317b058480601a50c4286120083a069900d8481d0300e6228612074b003980a98481d0300c512f6130083a06018dd848020e81852716120080c0a9700d8492d0300e582a6120740c57018c1a56180e818062a6120083a0c0000d8041d0300c5ea26120403a06018e18483a100300c036
  | 6, 2, 7 => 0x120c43a06182b98041d0300c5eae6630083a06018a98481d0300c50876120c43a06180e18483a10018065e61c8904a1d2c00d848020300d28626121383a0c0300d848020300cc53460b0083a17048a9848200300e662a6120083a0601cc58480206818522a6010185a03178e183a06018a05e386
  | 6, 2, 8 => 0x120080c32018e1848029c818062a612008d2061e0a9848020e8a47a2a6120740c09140a993402078300c036120083a069c00da6e020e80e6c2a6120083a32018e18481d148f4502a6230080c03310a9848020e81a6a036308744006018a98041d3d0300c036011409e06418a9848020315c06626
  | 6, 2, 9 => 0x10340c03178a98480217018066261202c0c03310a9848029f80e7c2a6120080c296b0e1848020300cd0386120083ae90300d848020e81852be6120083a36098e1848029e80e782a6010740c03179c5848020ecec062a6308740c03140a98481d030a57c286120083a069d00d8481d0300c862a6
  | 6, 2, 10 => 0x113c3a0601a1d848020e81806eb60e80c7a28178a9848020e818066f6120083acf1900d848250e960522a6121ec3a0c0300d848020e81807416120080c033128984802030b4063b6120081e060500d84802100c8062a6120403a031e8a987216010742e036120740c03a00a9a560207818062a6
  | 6, 2, 11 => 0x120083a061e0dd83a0601af8502f6120080c035818984802a1818062a612014041d0600d848020e8198e296120080c03312b9848020302806136120e80c03328a9a84020e818062a612008d206018dd848310e8c07a2a601074063d178a9848023e87418036010740c000f0a9848060198850386
  | 6, 2, 12 => 0xb0083a17148a9848020e81a8e036120080c0a018798480280018062a6a30080c03a28a9848020e81852e56010740c03600bd8041d0300d7c2f6120083a060190184c020e818063861c8083a06148bd84802280300c83612008960c1680d8301d06818062a6120080c840500d848020e81a88036
  | 6, 2, 13 => 0x12008063d310a9848020e80c7b4b61200c7a62140a987224012e00c03612008dc06018dd848020e818074a61200a7a031e8e184e020e8183c3761c8089e1d0300d8481d030a4502a6121ec3a0601d25848020300cc5486120080c0a148a984a1d2c00c5e2a6120080c03311c5848020e990262a6
  | 6, 2, 14 => 0x120080c03312f9848100e818062a6120083a0601d3d848020e8329c036120080d4d018a98483a01018140361202d4a06018a9848020300da86261c890040614989848020e8300c096130083a031e8a98494c010740c0361201806625f0a1848020e81912296120083a0c148f5848020ebe0063d6
  | 6, 2, 15 => 0x120080c0a018fd848252c00cc42a6120083a061e0e183a06018a05e2a612008d206018e1804060500c5e2a6120083a0c01a15872020e8500c036230083a06018dd848020300d80626308083a0c0300daa624010740c036120083a0601d498485027018063864d0081e06019b1aa21d0300ea02a6
  | 6, 3, 0 => 0x10740c89018bd848020e8803e036120083a0601d598041d0600c7a2f6120943a03aa8a9848020331c066261202c3a06018dd848020e8c8062a60a8603a0c0300d848020e974063d6130943a58018a9848020300e7c386120083b540300d8481d1900c502a60113c3a06148a9848020e80c7a8c6
  | 6, 3, 1 => 0x10742806148a984e020e8183c3861200a000c0300d848250e960068c612009101d030a5848020e914063d6120083a031ea3d8481d1b04c502a6121409c06418a9872020300cc42f6120083a03ac8a9848020e81ab00361200a860c0300d87221010740c0360c0740c03ab8a98040d0300c3c2a6
  | 6, 3, 2 => 0x120083a0601d798044f0e8c8062a612075f006018a1848020e81aba2a6120081806050a5848020e8f07a2a6120180662140a9848020e818075c612008d2031e8a9848029e818063861256c0c03140a9848020e818075a60a8603a0601a01848023701806386120943a5d2c00d82c020b80cc42a6
  | 6, 3, 3 => 0x108083a06148a984c1d0300c502a6120083a452c00d848022581814036120083a0601d7d8481d0601852286
  | 7, 0, 0 => 0x10740c03148bc54e24010740c57018a9c48020e80c7a62153808a04f0e818062a7120083a0601a5054e24010d80c03310a9c4825010180662153890051c0e818522a7120083a0c0300d06e24010180662140a9c0026010740c03153090041d030b4522a7b0090041d0300c54e020e818b003178a9c7224010740c0317b80048020e8300c296
  | 7, 0, 1 => 0x14703a06018bc54e9a120083a031e8a9c48020e818522f153890041d018f5782a7010740c2d018bc54e24128083a0601a31c2c24010740c03153800041d06018062f68789004060198854e2401075260c0300dc0024010740c5d01b058481d0300c502a7010740c0317d8454e00120083a031e8dd848020e8300c0347b8900406018f4c42a7
  | 7, 0, 2 => 0x9004690300c54c24010740c03aa8a9e8c24010180662153890041db2018062a713890041d0300c54e16138083a06018a9c48020e8186403153898041d03160062a7120083a031ecf054e27120740c03140a9c480203160066215380048020e9140c036120083a0601d8c54e00120083a0601a3d82a020e818061e153890041d0300ec42a7
  | 7, 0, 3 => 0x120083a360304c54e39120083a0f0300dc48020e81852d615389004a70e8300c0371200830060198854e00120083a061e0a9848020e8180668153890041db3818062a7b3090041d0300c54e24010740d2e148a9c480228074180601b8900406018a4c42a7120c4041d0601806e24010740c03580a9c48020e8180765153890041d5e80c7a2a7
  | 7, 0, 4 => 0x90041d018f470c15120083a06018ddc48020e8180662153890051c0300cc42a79b890041d018f454e24010740c038d8a9c7224010740c0309b89004061680cc42a7120740c03310a054e0012008180601989848020e818ba5801b890041d0601806307120080c170198854e24128083a061e0a9c002401074063d5130904a0234818062a7
  | 7, 0, 5 => 0x1200ad21d0300c54e240e81806be140a9c4825010740c031bba68481d0300c502a7120083a06018a06ee24010741e06148a9c4968010740c031538e448020e818061e700090046e0300c54c240107418062b80dc0027010740c1e1530083a069700c5e2a7120083a200300c6ee00120740c03140dd848020300cc545153890041d03298062a7
  | 7, 0, 6 => 0x120083b6c0300c54f6b120083a06018a9c48020eda80c03153890041d0300e782a71200a7a1d018f454e24010740c031e8ddc0046010740c03153090041d0300d802a7120080c03310bc54e00120083a062b80d848020e81806be15385848020e8300c03700090041d0300d28c24010746c06018ddc481d0300c50aa153a6848020e818062a7
  | 7, 0, 7 => 0x903a06018a070c24058083a06018a9edc24010740c031538083a060184c5e2a70a890041d0300c70e2401074d206018a9c48020e818b0031bb890a04e0e818062a7120080d2e0198854e00120083a2e0300d80024058740c03153090041d0331c062a713890041d0601806e39120e8041d0300dc48020e81ada03153890041d032f4062a7
  | 7, 0, 8 => 0x120e8041d030a454e24128083a06018e1c48020e818063d513890041d0601806627120083a06018a070e24b80083a06018a9c48020c0740c031bb89004bb0e818062a7120083a0601cf854e00120083a0601ac1848020e81806291bb890041d9f818062a79b890041d0300c54e24010744006018e1c4802b78740c031538004802030b406386
  | 7, 0, 9 => 0x120080c030998854e15120083a031e8a9ee224010740c03153890053d0e818062a74d090041d0601806e00120081a06018a984802370740c03153890041d03224062a7120083a0c018f454e24010740c031e8e1c4802078180662153890041d030b4063770a890040d0300c54e24010740c17018ddc48020e8d80c031c389146020e80c7a2a7
  | 7, 0, 10 => 0x12094041d018f454e00120083a0601af980039120083a0614b090041d018f4502a7010740c0317dcc54f2b120083a06018a9c48020edc80c03153890041d031600638712244041d0300c54e240112ca006018a9c00240e81806be1430e8041d0300c5e2a700090041d018f454c240107440031e8a9c72240112c3a0601b800481d018f4502a6
  | 7, 0, 11 => 0x120740c03144b054e24010740c03bb0a9c002412874b00315309004180e81806387120083a06018a470e24010740c035f0a1c48020e80eea3d153891e6020e80c7a2a7120083b740300c54e00120083a0601b01848020e9900c03153890041d1b00c7a2a7120083a0601c5c54e39120083a0601a0dc48020300c3c62153890041d0300c5e377
  | 7, 0, 12 => 0x120083a0601c9c54e240e8300c03140a9c483a010180662153890040c03028062a7000e4041d0300c5ec24010740c2d018e1c482501074b003153892f0020e818062a71228c3a06018a054e00120083a066380da1e2401074063d153890041d0305c06387120083a0601cb054e240112c3a06148a9c48020e818077715389004500e81806877
  | 7, 0, 13 => 0x903a06018a054c24128744006018a9c48020e80c523d153808961d0300c5e2a70009004060500c54c15120083a06018a9c2a16010740c03153d44481d0300c502a71200840061680c54e240e8800c03140a9c2a24128740c03153854481d0300c502a7120083a0601de454e000b0083a17018a9848020e960063d153890041d0300dda2a7
  | 7, 0, 14 => 0x90041d0600c7ac240e8d80c03140a9d3424010740c03363890041d0300c502a7120083a17018f454e24010741e06018ddc48250e8180628153800041d030a45e2a6120083a06018bc70e24010741a06018a9c7224011403a0601b8e44831010740c037a8890041d0300c54e24010744006018a9c48020c074063d153890041d030a6f42a7
  | 7, 0, 15 => 0x120083a060184c6ee16120083a06048a9c481d0300c7a28153890041d0300eea2a71200a381d018f454e24798083a06018a9c48020e8d80c0315389122020e8300c037000e448020300cc4c24010740d7c018a9c48020e8b4063d1538e448020e81806307120083a0601dec54e24128083a06018a9c0024010740c8901b0083a0601a0c5e2a7
  | 7, 1, 0 => 0x1235c041d0300c54e24128740c58018a9c48020e80c7a2f1538903a062c00c502a712348041d0300c54e24015f43a06018a9c48020e818061e1bb890044b0300cc42a70009004b80300c54c24010740c03778a9c4802280740c2915389062020e818522a7000089e1d0300c54c240e8180628778a9e1e240e8180628153890041d0300c7a2a7
  | 7, 1, 1 => 0xbf890041d0300c54e02280740c03178a9c62020e818062f153890301d0300c502a7a3090041d0300c54e00010742806018a98481d0300c5228153890041d018f5e42a7120080c034198854e0012009101d0300d8002401018526215309146020e8300c037120083b7e0300c54e24010740c58018a9c7216120083a0601b890301d10018062a7
  | 7, 1, 2 => 0x120083a200601806e24010740c03ab8a9c00240e8300c03143090041d0300ec22a7120e8041d0300c6ee24011403a32018a9c041d1b0500c0315389005810e818062a700090040c0302806c15120083a0c0300dc48020ecb8063d1538e44e24010740c037120740c17018a054e24016003a06018a9c4928010180662153890041d0781806387
  | 7, 1, 3 => 0xc1890041d0300c54e27010603a06018a9c48020e8300c0314385848020e818522a7120083a061680c54e24010740c03098e1c00020300cc42f153092381d0300c502a700090041d0601806c00108083a06018a98041d0300c602f15389005820e818062a7120083a060500c54e240e8185a03140a9c4802032600662153858041d0305c062a7
  | 7, 1, 4 => 0x13890041d030a454e24010741806018f5c4985010740c031538e448020e81806627120083af00300c54e24010740c030f0e1c48020e8180784153b7c48020e818062a712075e006018a054e24010746c0c0300dc2a24010740c03403890041d032245a037120083ac50300c54e24128083a0c0300dc0000120080c0a01a890040f10018062a7
  | 7, 1, 5 => 0x120083a0601bc854e240107406131e8a9c041d0300c5f631538e53424010740c037120080c031818854e24012e03a06018a9c48020e81a1203153858041d0300c5e2a7120740c031454054f0f120083a0c0300df0e24010740c03153890041d0780c7a2a7120740c03140bc54e24011400c03310a9c48310101806621538930c020e818062a7
  | 7, 1, 6 => 0x9074200300c54c2401074061e1e8a9c48020e8300c03413890041d033d8062a7120083a0601b5854e24010741806018a5c48020300d2862153890041dc4018062a7138083a06018bc54e24010740c29310a9c48020e81806651538903a069700c502a712008961d0300c6ee9a12008a006018a9c483a010740c031c3890041d06018b0037
  | 7, 1, 7 => 0x120083b890300c54e020e8180662178a9c4c24010740c03153890051c0e8300c037120083a0c030b406e16120080c03310a9d3424010740c29153800484e0e818062a6120083a0c0302806e241d0084006018a9c48020e8300c1701b890041d0300d06377123dc041d0300c54e2401074063d9b0a9c0024010740c291bb09004180e8300c037
  | 7, 1, 8 => 0x90f61d0300c54c9a010740c03178a9c481d0300c2628153890041d1680c262a7c5090041d0300c54e27120080c03310a9c0024011400c031c3058041d07818062a7000083a06018bc6ec241d0083a031e8a9d3424080740c0315380048020e818140366f890041d0601806e240e83c0c03140a9c4802270740c03153801340207818062a6
  | 7, 1, 9 => 0x120083a0601c7c54e24010740c03c60a9c4802258740c0338b800722401074063d6120083a0601a0c70e0012008a006418a9800240112c5a0315309316020e818062a700090041d030a470c24010740c47018a9c481d0300c3c2815389004500e81806377121ec041d0300c54e24188083a06018ddc4802258740c031c3890041d06018062f7
  | 7, 1, 10 => 0x120083b900300c54e240163c3a06018a9c483a010740c03153890041d0300d982a7120e83a06018a054e24010740c00018a9c00020e818062f1c3090044b0e80c7a2a700090040601a50c4c9a120080c03310a9c483a0e8800c0315380048020300cc4376120083a0601e3854e24016343a06018a9c48020e81806301bb890041d0601a5c037
  | 7, 1, 11 => 0x120083a200300c76f0f120083a069700dc48020ee4c0c0315389062020e81806ae712008a01d0300c70e24188083a06018e1f2424010740c0315389004fc0e818062a700184041d0300c54d91120083a06018a9c48020e83c180601b85848020e81806377120083a03418f454e9a010741e06018a9c0024010740c0915300048020e8a47a2a6
  | 7, 1, 12 => 0x9004060198870c24014fc0c03310a9c48020e8180795153800041d018f45e2a6120083a06018c070e39120083a200300dc00150c0740c0315311848020e818062a7000e4481d0300c50c27120083a06018ddc48020e8300c8401b8e42a24010740c037120083a0614dd854e24016503a06018a9c48020e8300c0309b894c2020e818062a7
  | 7, 1, 13 => 0x1c890041d1b01806e24028083a06018a9c48020e81807221538932e020e818062a712008a01d0320c54e240112c3a2d018a9c7224128083a0601b890047d0e818062a70a808301d0300c54e39120083a06018a1c48020e8300c030f389146020e818522a712008a0200300c54e24010740c03980a9c48020300cc53e153890041d03658062a7
  | 7, 1, 14 => 0x1200b301d0300c54e00120083a06148a98481d0300d062815385848020e81806387120083a20030a454e00120740c29140a9848021a8740c0315385448020e818522a712008a01d018f454e24188083a031e8a9c48020e81806621bb890044b0e818062a71c890041d0300c7ae240112c0c2d018a9c48020e8300c29153890961d0300c502a7
  | 7, 1, 15 => 0x10741806018bc54e39120083a062c00dd3424010740c031bb8904a020e818522a712668041d0300c54e24010740c5d018a9c48020ee640c03153890041d030a4502a70009004031e98854c241d0083a0c0300dc7421010740c031538900406019892e2a7120083a03180f454e24010740c034a189c48020e8180710153a8c041d0300c5e2a7
  | 7, 2, 0 => 0x120083a930300c54e020e8800c03178a9c7224010740c0314b8003a06018a05e2a6120083a064c00c54e24010740c291e8a9c2a020e818062f153890041d0300d1e2a7120e8041d0300cbce24010740c03bd0a9c48020e818073315389c48020e81806387124a0041d0300c54e020e818062fbc8a9c0024080740c03153090041d1b018522a7
  | 7, 2, 1 => 0x120c4041d030c054e24014b43a06018a9c4a020e818062f15385848020e80c7a2a71c890041d0305c06e00120083a32018a98041d0300c502f153890041d030a7362a7124b43a06018a054e24010740c03428a9e1e24010740c2915380048310e818602a6000083a06018bc54c24010740d4e018a9c7224010603a0601b89004100e818062a7
  | 7, 2, 2 => 0x13890041d018f454e24011403a06018a9c4831010740c03153890040c0300cc42a712094621d0300c54e240e8800c03180a9c041d0300c7a2f153890a01d0300c502a7120c43a06018a054e00120083a36098a9848020300cc527153890041d0300cc4387120083a062c0a454e24518080c03310a9c7224010740c2d01b8083a360300c5e2a7
  | 7, 2, 3 => 0x9004060198854c24010740c17148a9c48020ec800c03153890041d91818062a74d090041d0300c70f9c120083a06018a9c4802100180662153800480601988502a6120083a065580c54e240e8180630140a9c2a24010180662153890044b0e8300c03712008301d030a454f0f010740c03178a9c481d032ac062815389004a70e818062a7
  | 7, 2, 4 => 0x48020ebe00c036
  | 8, 0, 0 => 0x120083a360300c54e24128083a06018a9c48020e818062815380048020e818062a6120083a200300c54e00120740c03140a982a24010740c03153890041d06018062a71228c041d0300c54e00120083a031e8a980024010740c031c326848020e818062a700090041d0300c6ec24010740c03310a9c4e24010740c0315385848020e818062a7
  | 8, 0, 1 => 0xe448020e81806c241d0083a06018a9c48020e818061e153890041d0300c262a7120083a0f0300c54e24010740d2e018a9c48020e818062f153890051c0e818062a7120083a061680c54e00120083a0c0300d848020e8182e0315389004180e818062a7120083a06018a454e24010740c58018a9e1e24010740c03153890041d0300c7a2a7
  | 8, 0, 2 => 0x9004060198854c24010740c03180a9c4802280740c0315389062020e818062a7000083a06018bc54c24010740c03418a9c0024010740c29153090044b0e818062a7
  | 9, 0, 0 => 0x48020e818062a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff7aeffffc7bf1772eb59e977ffffebafffedffebe25d4d1c5e305c778ecbcfc73fe8bf54fe17fd0fffb7f3ffffaf31752ab59e916f
  | 0, 1 => 0xaf80203cf08083ffffffd9edf7faf89753cf1f8c3ffffffd9edf7ffffff53fffffc2be25fcd1c5e3c5c768acbcec73fe8ad54fe17e90
  | 0, 2 => 0xc5d020167a0083fffaebfffb7fffffff53fffffc377c8807ffa0a044548ac24a453fffccb8ffff0acffffffffffffffe8ad54fe17e90
  | 0, 3 => 0xefddfff67b7dfd71c8002f3a080af897f3cf1f8f3ffffd4d9edf70ffa2203ff48282a82554d005e10fffb7f3ffffaf3e88800fe12080
  | 0, 4 => 0xfff7aeffffc7bffffac0fffb7f0ffffffffffffffffc880fffa0a0efddfff67b7dfebe0080d1c0020ffa2203ff48282a82554f207e10
  | 0, 5 => 0xddfc0017d7fbf77ffd9edf7f85883a147058f3fe8880ffd20a0af897f347178f3ffffff8004800a38871343038c01740ab01e802f
  | 0, 6 => 0xfa2fd52001200377fefb7fff7fffa2e903f84df43f9ff7fd92df5fefddfff67b7dff1772eb59e977ffe7fdfffcfff7d609e102e171c0
  | 0, 7 => 0xc010e0041403141da032e3a1c33a23452985a20171de3b2f3f1cfaa095520012003febffcffd7ffc0000001ffedffebe25fc8004800
  | 0, 8 => 0xc5dcb0167a5dc3ffdaabfffb1effffffff67b7dfebe25fcf3c7e3c05d4aac07a05bfe8882bfe1208ffa2fd53f85ff43ffedfcaf3e880
  | 0, 9 => 0xfff2203ffe8283e8bf54fe17fd0af84a0fcf0858fffc880fffa0a0efddfffefbfdfebe25fcd1c5e305c778ecbcfc73fffffd4d9ec820
  | 0, 10 => 0xfa2fd536017d43a83754d805f50fa2fd53f85ff43e8bf54fe17fd0af897f343138c001777f002df5ffff2203ffe8283fffffffffffff
  | 0, 11 => 0x50768ac30e073ffebffc8004800fffffff6017d43e8ad5480048006654cbe24a653fbf77ff892d94faf897f347178f30032405801750
  | 0, 12 => 0x3ff36fe9ffa2bda95717aa2e94355f6aac37e07bf77fefb7fff7ff55a6aa037407b141da030c381c3fff2203ffe8282a96557f22fe13
  | 0, 13 => 0x10220009848203bf77fffbeff7f5c7a510bceba43ffedfc8004800ffa2203ff4828317459459ec820af897f3cf1f8f1e9df17ae3e9c3
  | 0, 14 => 0xaf897520012001669e902ed71e05c778ecbcfc73f00324058017503a23452985a203bf77ff8004800efddffe0012003febffcffd7ffc
  | 0, 15 => 0xfe7fdfffcfff7d41da032e3a1c3efddfffefbfdfe56a8e855d16bcfe7fdfffcfff7fffc880fffa0a00c010e08c1c033e8bf54fe17fd0
  | 1, 0 => 0xffffffe0012003ffedfcd9ede3cc5dcbac24a453fffc880d9e80200c010e08c1c03171de3b092d14ffffb753ffffac3ffffd48004800
  | 1, 1 => 0x9848203e9ff57fe3ffd3af897f3cf1f8f3ffffff8004800ffffffe07b20bfffffff80c4820fffffff47178f00000007e137d0
  | 1, 2 => 0x507680c30e070d51da2b0d391cffff2203ffe8283ffffff8c3c9c3fffffffffffffc1740a801e802cfffffffffffffc00377f0005f5f
  | 1, 3 => 0x45d4aac27a45bfe8bf54fe17fd0fff2203ffe82801740ab01e802fc5dcbad67a5dffffedfcffffebc507680c30e070d71de3b2f3f1cf
  | 1, 4 => 0xfffffffefbfdff1772eb51c163caf89753cf1f8c3fffffffffffffffffffff85ff40e88d148004800c5dcbad67a5dfdf9df3f8004800
  | 1, 5 => 0xc5dcbadefaddfff9ff7f8004800efd97f367b2083ffffff8c149c05df7aecbffc7bc11402b012800ffffffff401784171df3f2f3f9cf
  | 1, 6 => 0x2a014520012002be25fcf3c7e3cffffffe30f2203ffffff882c943af897f20416033ffffffd9ed96f507680c30e070fffffffaf3e880
  | 1, 7 => 0xfa2fd534017843ffffff81ec82f7e77cfebcfe73c608c102616080fe7fdfffcfff7fffc883fffa0a3af897f28c1a003ffedfcffffebc
  | 1, 8 => 0xfffffff67b2083ffe9c4fffaeb08d893e1cf1d8f3ffffff81c482cfff22afffe82bc00000050c177fffffffe0017d7fffffff892d94f
  | 1, 9 => 0xfffffff67b7dffffda83fffa1e3fe7fd52bcfa2000012030000143fffb7f20012003ffffffffffffffffff52001200141da030828143
  | 1, 10 => 0xffaff53ff5ffc28e21c4d0c0e30ffffffe00b200fe9ff578c3c9c30000001ffedfc3feadfcffd7ebcfffffff67b7dfc00377c0005f5c
  | 1, 11 => 0xfffffffffffffc0000002612080fffa303ffedac2e8ad54f617e90fa2fd53f85ff4000053f000480fa38830343018c3ffffff8414880
  | 1, 12 => 0xfffb7f367b78f2be25fcf3c7e30fffffff43138c2fe8880f7d20a0fa2fd53f85ff43e8bf54fe17e90ffffffe37f27bfffffff8004943
  | 1, 13 => 0x5d02ac07a00bc408800041008000085100003842be25fcf3c7e3cfa2fd523052702be25fc81c482cfffffff77f7fff1740ab59e802f
  | 1, 14 => 0xffafff3ff5fff311726b592975ffff365200120031772eb59e977ffa2fd53f85ff40e88d14a616880af897f3cf1f8f31772eb59e977f
  | 1, 15 => 0xddfc0017d7ebe25fcf3c7e3c507680030e0703febffcffd7ffcffffffe07b2083e8bf54fe17fd00000001ffedffc00000073c363c
  | 2, 0 => 0x18020003000828e21c4d0c0e30000d9ec0015d7fe8ad54fe17e900000001db49ac00012030000143af897f3cf1f8f2be25fcf7d7ebc
  | 2, 1 => 0xffffffffffa282be25fc8004800fffffff67b7dff1772eb59e977f5df2200bfe828000000027fa0afc5dcbad6005d43ffffffd9ede3c
  | 2, 2 => 0x14500012003ffffff812c80fc5dcbadffedffc00002b000000ffa2fd520012003ffffff8004800fa2fd53f85ff400000000000000
  | 2, 3 => 0x18020003000800025540004e10af897f34712083fffffff3c7e3c220041200020000000007ffb7ffdc7f9edfcfdf7c0000007fd37fc
  | 2, 4 => 0x50268003040702feadfc80048000000001efaddffffc984fffa8a0d82f941f85df404088000410080fe7fdfe24b653ebe20e8f3c363c
  | 2, 5 => 0xafd97fe0012003ffffffaf3f9cfafd97ffcfbf8fc1600a801c002cfffb753ffffac3febffcd1c5e3cfa2fd5ff85ff4fe9ff57fe3ffd3
  | 2, 6 => 0xfff3653fffa280e88800a612080fffffff64b7d7fffffff8c3c9c3005000c00a000fbe37fcd805f50afd97fe07b20bc0000000000000
  | 2, 7 => 0xd5febad77e5ffd0152030828143bfab7f3df5faf0a80514a206800c5dcbad67a5dfebe25fcd005e10af897ffcf1f8ffffffffd9c5f7c
  | 2, 8 => 0xfffffff67b7dc3ffda83fffa1e3507200030e0203febffcd9c5f7caf897f3cf1f8f3fffaebfffb7ff0000000984df7c1740ab01e802f
  | 2, 9 => 0x88080031772eb59e80205c7680cbce870c0000007f3b7dffa2fd5200120000000002e3a1c3fe7fdfe0012003e9ff578004800
  | 2, 10 => 0xac000003fe8bf54ae168803ff36fe9ffa2bc00000072036100000001ffedaf01740ab27fa0affff22afffe82bc17408001e8020
  | 2, 11 => 0xfa2fd52201650000000026120805c778ecbcfc73fffffff800480fafd97ffcfbf8ffffffff80048003a23452985a203e8bf54d804800
  | 2, 12 => 0xfa2fd53c81f843ffccb8ffff0ac00000000005d7ebe04b8f3c702c00095f00017872be25fca30780c000dd500017d43ffffffffffebc
  | 2, 13 => 0xefd97f3efbf8f3ffde90ffff1e0c5d83a167a58f2be25fcf3c6820ffffffffffffff77fefb7fff7ffefdcbafefaddfff9de3bff3f1cf
  | 2, 14 => 0x30e070e882144d000e10ffffffe985a20371fe7b7f3f7df00058ec001453ffffffff207e10fffffffffffffffffffffffffff
  | 2, 15 => 0xffffffffffffff77faeb7ffb7fffff7aeffffc7bf1632e859c177cffffffe8c1e0320620c050c0630000c9ac0005d7fffffffffd7ffc
  | 3, 0 => 0xfffffffffffffff8bf7cff17fdcffffffffffffffffffffae179c0ffffbeffffdfffa83754fa07f50fffffffffffffffffffffffffff
  | 3, 1 => 0xfa2fd53f85a20000000050c0630ffffffff85a203e8bf54ae179c0fe7fd53fcfff43ffffffffffff0ddf7aedfffc7bebe25fcf207e10
  | 3, 2 => 0xffffffffcfff7e0020405001610000000007a00bfe89e10fe171c0cdddbedefbddffffffffffff9efffffff3ffffff3fffffff3c6820
  | 3, 3 => 0x3ffe8e8fffb6bca3802034300083fffffffffffffae095f3cc1f873be37fcfbc7f7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf338640c7c3170330e2186033af0cc38bf180ce83c000000000000c338640c7c317c03f00fc07fc00f303f00c600e30300001860000
  | 0, 1 => 0xf000038e00003c330e2186033a0f000038e1f003ffffff186033af0cfc03f19ff003c00fc00000380c300000c60003c00000fc00000
  | 0, 2 => 0xc0c00006180003fff0e2fff833affffc03fffff0333c0001b7800000000000000003ffc018fff80000f33bf40c7c3f7c00000fc07c00
  | 0, 3 => 0xc0cc3886180ce830c00003180000f003f38e1f0f3ffff001860300ff00003f0000000000000000000fff03f3ffe00e3c00000fc00000
  | 0, 4 => 0xfff3867fffc317fff000fff8300f0cff8bf19ffebffc000fff8000000038000000e03c00000000000ff00003fe00000000000e007c00
  | 0, 5 => 0xfffc001ffff3f30fe186033a000038000000e03c0000e380000000038000000e3ffffff0000000f3cc79bf383ce83fc0ff03f803f
  | 0, 6 => 0xf00fc00000000333fefb1b7f3fff00c003f000c03f0ff1918003000f003f000000e00000e00000038fc3fc67fc7ff14000e0000070c0
  | 0, 7 => 0xc000600000003c3ff03fffffc73f33c779e7f314000e0000070c000000000000003fc3ffcff87ffc0000003ffffffc3c00fc0000000
  | 0, 8 => 0xc0cc0006180c03ffc000fff8000f0cff886180ce83c00fc03000380fffffc0fe0fffc000fffc0003ff00fc03f000c003cc0fc0318000
  | 0, 9 => 0xf300038e60000000e00e007cc00f0fc0f8e00f0fffc000fc60000cfcc3fbef9fcf83c00fc00000000c33864001c303c33f001860000
  | 0, 10 => 0xf00fc006000c030030001800300f00fc006000c03c03f0018073c00f003f000000e003ffff007ffff0f300000c600003ccefde39fcfd
  | 0, 11 => 0xf0ffffc71e0ffffc3ffc0000000ffffffc6000c03c000000000000330041392030003c00fc00000000f003f00e000f30030001800300
  | 0, 12 => 0x30c3f8b919f3eb3f301efbe7f06ffffffc7fe0ffc30cef9031f0fdff0fff07e00ff3c3ff031c783c3f0c0003f18000003c003e07fc03
  | 0, 13 => 0x3033c079e7f3143c00fce387c3c0c3c7980c63cebffc0fc0000000f000003f000003030f1d1867cc50000383801f0e3ffff1ffffffc7
  | 0, 14 => 0xf0000000000000f0ee600e70fa0c338640c600033cf01d1b98305ffffc7ffffff1c3c00fc0000000cfcc3f80000003fc3ffcfc07ff8
  | 0, 15 => 0xc338640c7c317ffff1ffffffc7c0cc38be19fce8c0cfe104180f9f00fc03f01ff03ffc0001b78000fccc4687d9cc18000e0000070c0
  | 1, 0 => 0xf33bf400000003cc0fc0000038c0cc3880000003ffc00018600000c000600c1c01030ce190000000fff0003ffe0003ffff000000000
  | 1, 1 => 0x39e7f317c33f02fc67fc20f003f3801f0e3c33fe20000000ffffffc01800ebffffff00e003affffffc00000e0000000fc07fc0
  | 1, 2 => 0x338040060307c3ff031c783c3fff0077ffe0017ffffff1c783c3ffffffc6dfcffc3fc0fc03f803cffffffff19ffe8003fe20007ffa
  | 1, 3 => 0xff03fc0fe00ffc33f02fc67fc2fffc40bffe0c0bfff1ff1ff833ff0cc7887180cebffc0fcffffc3cf0cfc087180f0bf3ff1b1f7f3c7
  | 1, 4 => 0xfffffffef9fcfb0330e200000380000003801f003ffffff1b7833affffffff01ff00fccf1d0000000c00c3806000ce0fccf1d0000000
  | 1, 5 => 0xc0cc38bef9fcfbf0ff190000000cfc03f06180003ffffff1c003c00ff3bfc0ffc3fc30c0190318005ffffffc000000030cf1d031fcc5
  | 1, 6 => 0xf0007000000003c0018e387c04ffffffc71e0003ffffff18603020f003f00000003ffffff1860000ffffc7c7fe0f1fffffff0318000
  | 1, 7 => 0xf00fc000000003ffffff03f803f3f33c779e7f31430ce19031f0c50c338678c7f317ffc003fff80030f003f00c000003cc0fce39fc3c
  | 1, 8 => 0xffffffc6180003fff100fff8f000c003e00c1c0f3ffffff038003cfff0067ffe0014000000fce7fffffffffc0000cebffffff0000000
  | 1, 9 => 0xffffffc00000e3fff002fff8302fc3fc000c60000003f0300003c30f303f00000003c33f00fc67fc0f0cfc000000003c3ff031860302
  | 1, 10 => 0xff0fc03fe1ff000c00e4e080c38ffffffc01e000fc3ff031c783c30000003fffff03fc00fcff87c3c0f33bf400000e0003ffc0007ffc
  | 1, 11 => 0xfffffffffe0ce8000000e407cc0fff0003ffe0000c00f00e407cc0c00f803e01ff00000fff0007cfff3cc38bf380cebffffff04180c1
  | 1, 12 => 0xfff03f061800e03c00fce387c00ffffffc6180ce8fcc000e798000f003803f01f303c03f00fc07c00ffffffc7fe0fffffffff00003c3
  | 1, 13 => 0xc038801800ebc3ff031c783c3000c7980003ce83c00e0e387c38f00fc007000f003c00fc038003cffffffc71e0fef3fc0ff1bf803f
  | 1, 14 => 0xf00ff83f01ffe30030001800300fff3c7400000030330e20000038ff3fc77fe7ff14c00f00e407cc00c003e38c1f0f33ff0ff1bf833f
  | 1, 15 => 0x3bf4001f3f43cc0fde39fc3df0ffc0071e0f003c0efce387cfcffffffc0fe0003c03f00e007cc000000038e7f3f4000000e387c3c
  | 2, 0 => 0xff03fc0fe00ffc331e2fc60f3a000fbec001cffc000000e007c000000003fffffffc33f031c603c30f003f38e000e03c00fce79fcfd
  | 2, 1 => 0xfffffffffe00000000e00000000ffffffc6fe0cff0300e018600380ff00000fe0000000000e7ffcffc0cc3886000c03ffffff1860038
  | 2, 2 => 0x3c74001f317ffffff0318005c0cc38bf19ffe83cc0ff039803f00038000000003ffffff0398005f00c003f01fc03c331021c60302
  | 2, 3 => 0x3c039803800e8003fff0007fff0f003f00000003ffffffe387c3c33004139203000000000fc67ffa0c338640c7c314000000ff87ffc
  | 2, 4 => 0xf00fc007000f00fccffd00000000000003ef9fcfbffc104fff8c00c00f800601cf00c0cf0104180c1f00fc0000000003c00e0e380038
  | 2, 5 => 0xff03fc0000003ffffff031f0c50ff03ff8fff0fc3c00fc038003cfff0003ffff003c03fe00000038f00fc0ff01ff0fc3ff03fc7ffc3
  | 2, 6 => 0xfff3c77ffff314fcc000e798000ffffffc6000c03ffffff00180c100f000c01e000f3c30fc18003000ff03fc0fe00fc3cc01d0398005
  | 2, 7 => 0xf0fff8c71e0fef03300218603023f33ff79e7f3f43c001ce387c04c0cc0006180c003c00fc00000000f003ff8e1f0ffffffff1800338
  | 2, 8 => 0xffffffc6180c03ffff03fff83c3f0f000071e0003fc3ffc18003380f003f00c1c0f3fff000fff830000000039e7fffc3cc0fd039803d
  | 2, 9 => 0x38e1f0130330e21860000fcffc0c7de0f0c000000ff1ffc5ff3fc740000000000000fffffc7f00fc000000003c3ff030000000
  | 2, 10 => 0x3fc00000ffc03f0000000003ff3fff9fff3fc000000e007c000000003ffff0f03fc0ffe7ffcfffff03ffffe00fc3fc00003f8000
  | 2, 11 => 0xf00fc0000000003cc01de79fcc50f338740e7c317ffffff000003f0f303f78e7f0f7ffffff1c603020f338778e7f317c03f001800000
  | 2, 12 => 0xf00fc03801f003ffc018ffff0040000000001fffc3c0018e38700400003f0001f0f03c00fc0307004000fc00001ff03ffffffffffc3c
  | 2, 13 => 0xcfc03f3ef9f0f3ffce00ffff0c0c0c038061800e03c00fce380000fff3bf7ffff3f7033ee218673facfcc38bef80cebf0ce19ff1f0c5
  | 2, 14 => 0x71e0f0fc03100fc00f00fffffff9e7f31730fe191b1f3c50003864001c317ffffffe007c00fffc3fbffffcfbff3ffeffe7ffe
  | 2, 15 => 0xfffff8bfffffeb33f0e21b7833a0f338678e7c3170030e01800338ffffffc0c1c0130330e2186033a000c3880000cebffffffff87ffc
  | 3, 0 => 0xffffc67fffff17f03f18ff07fc4ff3fff7fe7fff7ffffff00070c0ffffbeffffcfff003000f807f00cfffbffeffffffffffffe39fcfd
  | 3, 1 => 0xf00fc03f000000000000fce0f3affffffff000003c03f0000070c0fc3fc03fc7ff03fffffffffffc0ccf38646dfc3143c00fce007c00
  | 3, 2 => 0xffffffffc7ff14000000000000000000000fe00ffc00e00fc070c0cccc3e86d9ccfbffffffffff0c5ffffff3ffffff3ffffffe380000
  | 3, 3 => 0x3ffc0e0fff8038f3c0003f380003f3fffbff7ffff0c000638c1f0133c30fcfb87f3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 413 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 413 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 413 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 413 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 13
  | 6 => 271
  | 7 => 250
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf33a6fa6e3179ff1b435e2c48938898179fa6c82717410c3715fdc216e1f67dd6605a30b285d8c590e6a9313072a4192047ccfcc
  | 6, 0 => 0x3bfdc31d3b9a1fb93b40825b393d861b3915c8b338e512ec380e88c635e6ddb635d533b63481955a3418b02733f2118233b4c17d333a3b9732ecb2f13119a178310d9f3130addcce309b1c8e2eb1b2792ce42da62cc007e12c7660ee2bb1003a2ba2c5162b87abd72b1bc8ba277a36a5274097bc2673ee4726627ebb24fbe4c424c67fea249640e92451e8d623e6a55f23558415232c280821bbebb720b4abca208029bc204f73f51b14db1718c21a9e18938d48178a9df51648d8321616f972146750581407643d1020b08a0f83da8f0b853b630b5af78d0b23985b0a96f67109264cc008da407e087415fe0861fe9d06d7443e06af86d60508e176036227dd
  | 6, 1 => 0x7e28771e7ceb13397bfdbd767be6154a7be39a257b0c3a3c7a562ad77a00a73c799c43fc77f2aa4a77d3b4c47538bfd37486e23474757d7273d938aa7326532f728011db71ca2ca36d4f6a996c7989b36c16f9346bfe2a846afec7da69df3474685875ca66c2c4d1650358346446bccd641e4f066390cb3c63681e7f617bba6f608a3bad5fce0b355f857c045ca320dc5c0f73dd5abe33c8598b374658c12c1d58bdc5605897d17c52de584a51c90bc4516b562c502c28744edae85f4d36be974c1e44314c026c324b1411164af3116246fb0ce146b6dae2460ca63b441d6c59437697bb4001e6653f92ade63e50acaa3d4745a53cc07a573c9b81d93c3e0b35
  | 6, 2 => 0xb65709ecb63da14ab62e02dbb60ceb83b53599d4b53120b9b4daffd0b39fedf0b2811632b13d9553b0b3e14baf60ab9dac0285d9ab7c5535aae7c2deaac70fb7a9860da7a7844403a7737fdda76764aca751ab32a6dd619ea561d4aea4517ca1a14c5297a0faa192a04ef4179f4f07c59ee3c44e9a96efb69a3c5e7998ef20db98138e33973fdf8096bd71d6969bd34a95e2360395201a0d94f8a61794f722a79328f2fc9283b1f290eee0b290b5b0fe8ffd78548fbaaad68e5913108e3bfd1b8d9317068b9fdf6e8b6620fa8b6396a8896acb2987025eb5866e1e98850ef0a384eb15408499a6b983d75f6d80ea70928071dc1f805981e47fdfba987e87ac47
  | 6, 3 => 0xf6d49558f653a968f610c9ebf552cca9f418f012f405c9e1f04eacf9ef840123ee19e7dfedbd8510eda32f29e90f109ee7a0d215e4db7172e29cb8fbe1bfe3c0e0ccfa01e0b95b46e069a1cedfb8795cdf9e2fb8df8b0a1ddc143cb9dbbc2bccd93e360cd3f706f6d3ddc970d38973eed360e36fd3044fddd20785f6d1fd0ff0d1b30fc8d0c4872fd0abcfdbcff5f273cdcb38cbcd29b83accbd73b5cc68751bcbfdedf2cb2fdc4acb219187c9d3344ac88860fec54292d8c466781dc427f569c2de2d75c2c968f7c220ecb3c1f036ecc0e8a994bf7da8b3bd95aa44bc070673bbc46608ba952bd5b9b12349b91d70d1b8891252b79ce3e3b73a2bf3b6fae20c
  | 6, 4 => 0xffff6f72ff0a2e82fee325e5fec30908fe43e3d3fd4b70cffd2f9e35fcaeab4bfb674c8cfb5a0be3f925960df89e492ef89b9b82f8908261f7631e95
  | 7, 0 => 0x3b0fcc9435d533b6356b8d6f35575137354c812534b6b65e34989df7343a07d433d6a4d63318f021327905b430f45e8f3090d91b3088be412f9fbfd12f859d562f1626492ed23a712d0c838f2cc69b9c2c6492d52c4f2fda2b62c2a72aa7e5e52a4069c22a17b6c52988420628aa9842284b994b23e6a55f224067bb1ffb6b321f3585111e23f1621ce02ad8190153b618fe6057187ba7b11845e2d51647796015f9b15315eddc0215bd263b1465ecc913eadfc213c64c3813c3225a135bf42110828d5d0e7a6fca0e3e04a80c4fb6220b103a8b0a624fcf095590d8093473e808da407e0861fe9d06956d6005cfc8b405235fb7050e96a501e19976004c5a1e
  | 7, 1 => 0x7e28771e7c894f2b7bc5521179911df578f638a17763797b775cda78771b100375c7342a757ce6067521f3e37364ddb372ae5f9b70b849c37076e6096ef697eb6eed841e6e6f25296d1d52026a4a91dd684070ad67d1469b67c72ca86791b5b366c2c4d16679b06066137aa165be0cf9658ad44c616e68df5fbc4a4a5f1461785e77bab25c76a1055c3860665b220247595e6cc7579c533b55b172a3558b1d765443f5d0543c9f41538c39cc5210d32251bbe01c5073e2234d0a88404cd998854bce5d414b50e6464b2c3de747e29b3d46f9792b46d28cc846ab842b44de836a437697bb407be960406f2f053f67a3c23efc3b8a3eed471b3b9a1fb93b40825b
  | 7, 2 => 0xb5b2a4c9b5383a19b48d1143b3aecde6b2f3432db16773e6afe2f2f3afdc632cae8b2317ae6c16cdae0e3d16ac60696fac202a68ab9b5579ab989b5caaa34c1aa8a1f013a7f1eabfa76764aca69ad0dea4fe4c43a19abde69fe837d69fdecaaf9f13d1c49edb26699cce465a9c3a8c399c1005419b19da83973f37aa971cefa696b4601a955ada2293e71bfc93caca789340e5b993133d3992f883ab91f0a4e390eafaf18eaa7cb38e085d598d9317068d56cf7e8b6620fa8ad2a9c58abff85e89778eb989741e6e8968f9af894d077c88d5a87787baa2dc86afdf808574695e85019bed8381e5778348926e8214be537fb503087f2109a47ed387667ec2570e
  | 7, 3 => 0xfe93ff06fdf919b2fc69455efb589060fb2d8363f9d1b0d3f8da2a59f71ecf2cf5c234bef4e4e7b9f4d5a77bf3f0652ff3ba172bf0c74dc6ee094dc8ed7b321eeb7e2df2e9eca95fe78ebad1e73b9753e52ac1eae3d3a667e37a9bc3e343c758e30f5844e07fe252da8dfe87da118067d8f1b5bfd86344dfd7e7aadad52f0985d3ddc970d2a961d6d230e969d22a30c9cff5f273ce8958bbce785c3dccd74ee9cc4da295cbfdedf2c8aad897c83d06e6c76be989c5dfee95c466781dc2d49882c2d466bac1e9cfbbc057f763bfcda5e8bad8bdc6b99b7f08b88a936cb81bd132b80557afb770c560
  | 8, 0 => 0xfe93ff06da8dfe87b99b7f08ae8b231715eddc020e7a6fca
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x100118200003204000064080000c8100a2102402003204000042080800c8100a2102402002104040064080000c8100
  | 6, 0 => 0x20000000000000010000000100000004000000040007080800841010000c202000184040003080800000000000c20200000008000508080002101000000000000000000000008000a101000000020023040000000008000a1010000c202000000040000000800000010010820200038404000908080000002
  | 6, 1 => 0x4000000040000000800841010001c2020003840400420808000000200000002002044040000000800000010000000000028404000000080000002000000000000000400420808000000200000000000000000000001000000020000c202000000000000001000000000000000000000004000000100000000
  | 6, 2 => 0x2000000000003080800061010002420200048404006408000000002000000000000000000090808000000000000004000084040001080800000020000000200018404000000100002101000042020000000400000008000000000000002000000080000000000121010000000000000000000000100000000
  | 6, 3 => 0x2000000000007080800000000000000400000004000000100000002001022020000000400000000000e10100000004000000040005080800000000000000200000000000508080000001000000040002840400000010000000100000002000000040000000000000020001420200210404000308080000002
  | 6, 4 => 0x8000108080000001000000020000000400000008000000100000000000000000000000000000010000000200048404000108080000002000000020000000400000008000e101000000020000000400000000000000100000000000000000001080800000000000000200018404000000151081201
  | 6, 5 => 0x84040000000000021010000c202000000040000000800000020001c202000184040000001000000010010220200028404000000100012101000000040000000000000010000000100000000000000000000000000000020000000200028404000000000000002000042020000000400090808000e101
  | 6, 6 => 0x1c202000000080042080800000010001c20200000000000000000000002000000020000000000000000000e10100000004000000000000000800000010000000000000000000908080012101000000020000000800420808000a10100000004000000000000000800061010000000400028404000000100000002
  | 6, 7 => 0x20000000000000010000000200000000000000040000001000000020000c2020000000800000000000000100000000000000040007080800000020000000400000008000000080000000000000000000000800030808008410100000002002104040000000800000010001420200038404000000000084101
  | 6, 8 => 0x400000008000a1010000000000048404000000080000002001082020000000000000000000210100108202000184040000001000c8100
  | 7, 0 => 0x4000000080000001000000000000000000000008000000100000002000000040000000800000010010820200000004000708080000001000000020000000400000010000e101000000000000000000000008000000100000002000000040000000000000020000000000000004000000080000001
  | 7, 1 => 0x2000000040009080800000020000000000000004000108080000001000000020000000800000000000000100000002000000040000000800000000000000200000000000000100000001000000040000000800000010000000000000000000000040001080800000000000000400000004000000000000002
  | 7, 2 => 0x4000000040000000800000010000000200000000000000080002101000000040000000800000008000000100014202000000000000000000000000000000200000008000000080000001000000040000000400050808000000100000002000484040000000800000020000000000000008000000080000001
  | 7, 3 => 0x200000004000000000002101000000040000000400000000000000200000002000000000000000000000010001420200000004000000000000002000000040004840400000008000a101000000020000000000000008000000100000002000000000000000800000020000000400048404000000080000002
  | 7, 4 => 0x14202000484040000000000061010000000400000008000000000000000000042020000000400000008000000100000004000000040000001000000020000420200000004000000100000002000000000000000400408808001210100000004000000000000000800000010000000000000004000000100000002
  | 7, 5 => 0x40000001000000020000000000000008000000080000001000000020000000000050808000e1010000000400000008000000000000001000000040000000400000008000a101000000040000000000000000000000000000002000184040009080800000010000000400000004000000100000001
  | 7, 6 => 0x20000000800000000000e101000000020000000400000008000000000000002000000040000000800021010000000200000004000708080000001000000000000000400000010000000200000002000000040000000000000010000000400018404000000000000001000000040000000800000008000e101
  | 7, 7 => 0x800000020001c2020000000800030808000000100000002000000000003080800000000000000200000008000308080000002000000020000000400000008000000200000002000000040000000000061010000000400000004000000080000001
  | 8, 0 => 0x800000010000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 181 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 181 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 822 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 816 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 822 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 (range_split z6_736 z6_752)) (range_split (range_split z6_768 z6_784) (range_split z6_800 z6_816))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 577 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 577 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 40 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 40 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 10 := S_119.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00ff00ff00ff00ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_119

def target (x : Fin 7 → Bool) : Bool := (6672207234370501173229135378978919799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_95923__k11_aux

theorem PEqualNP.Outside.V_meta_95923__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672207234370501173229135378978919799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672207234370501173229135378978919799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95923__k11_aux.upper, PEqualNP.Outside.V_meta_95923__k11_aux.lower⟩
