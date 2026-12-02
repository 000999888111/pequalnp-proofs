import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129179__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x8833883388338833883388338833883388338833883388338833883388338833
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x7777777733333333777777773333333377777777333333337777777733333333
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xc033c033c033c033c033c033c033c033c033c033c033c033c033c033c033c033
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x3f3f3f3f333333333f3f3f3f333333333f3f3f3f333333333f3f3f3f33333333
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xc833c833c833c833c833c833c833c833c833c833c833c833c833c833c833c833
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaa118833aa118833aa118833aa118833aa118833aa118833aa118833aa118833
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x3737373733333333373737373333333337373737333333333737373733333333
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xff77ff7788338833ff77ff7788338833ff77ff7788338833ff77ff7788338833
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x5555777711113333555577771111333355557777111133335555777711113333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff55ffffaa5500ffff55ffffaa5500ffff55ffffaa5500ffff55ffffaa5500ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xff3fff3fc033c033ff3fff3fc033c033ff3fff3fc033c033ff3fff3fc033c033
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xea11c833ea11c833ea11c833ea11c833ea11c833ea11c833ea11c833ea11c833
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xff37ff37c833c833ff37ff37c833c833ff37ff37c833c833ff37ff37c833c833
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1515373711113333151537371111333315153737111133331515373711113333
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff55ff77aa118833ff55ff77aa118833ff55ff77aa118833ff55ff77aa118833
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff15ff37ea11c833ff15ff37ea11c833ff15ff37ea11c833ff15ff37ea11c833
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (3, 11), (9, 11), (10, 11)]
def r1sG : List Nat := [2, 8, 3, 9, 3, 9, 10]
def r2sG : List Nat := [0, 0, 1, 1, 11, 11, 11]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x68659dd021e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa00505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e9a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1443aba9e2a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3803e1c3e0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_25
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (17, 1), (9, 25), (17, 16), (24, 16), (17, 25), (24, 25)]
def r1sG : List Nat := [8, 9, 17, 9, 17, 24, 17, 24]
def r2sG : List Nat := [0, 1, 1, 25, 16, 16, 25, 25]
def mpG : Nat := 0xff
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa594776886d4074b1873211f
  | 3, 0 => 0xe0be1cc3c1fdaca6a5947768a148864574d57474
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0e0202028080000030003c000c01010303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb268882
  | 3, 0, 0 => 0x18c3d1182c8ca6633
  | 4, 0, 0 => 0x18c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf40b5e5454abab
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf807cec837c837
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (2, 34), (35, 33), (35, 34)]
def r1sG : List Nat := [2, 3, 2, 35, 35]
def r2sG : List Nat := [0, 1, 34, 33, 34]
def mpG : Nat := 0x1f
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x63fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x728a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_14 : Lower dom_14 roots_14 goal_14 5 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_38 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 10, 11)] (by decide +kernel) (by decide +kernel) low_14

namespace S_27
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (3, 11), (9, 11), (9, 25), (10, 11), (17, 16), (18, 16), (24, 16), (17, 25), (19, 27), (24, 25), (26, 27)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 3, 9, 9, 10, 17, 18, 24, 17, 19, 24, 26]
def r2sG : List Nat := [0, 0, 1, 1, 1, 11, 11, 25, 11, 16, 16, 16, 25, 27, 25, 27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63c0100ed137f3d1dc3734731c
  | 5, 0 => 0x7ca810b76a603d986a5fbd6e256ff9442543baa60650cdc4
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505f0f0505f000f00a0a0a0af0f0000f0a0f0ac0c0c0ca000a00
  | 0, 1 => 0xf000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x31784651746514432104
  | 5, 0, 0 => 0x351485351475031484325145035174351405
  | 6, 0, 0 => 0x35144
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd03ff13c9ca32fcfe10fbfea52500c8
  | 0, 1 => 0x3635
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe03fe83f1e0f1fcfe80f1fca160f1e0
  | 0, 1 => 0xe1f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 11
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfacfda24cb9141e8c49969dbc1bc9e2aa3fb4cc09d277db186753f207f7d67135edf49f8205d852e06d8a0f2
  | 5, 0 => 0xfe59022bf7612a1ee0c836d4dfc18511de06fcd5d6c30d03c60a764c9dfa85c59d824dfa9d277db17ce430df5ca6efbe551e2d114dec476039a061351a9db4f605d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8010106100000000210002101000010a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1ad423688
  | 5, 0 => 0x484c32484c84c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 34, 35)] (by decide +kernel) (by decide +kernel) low_38

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (2, 34), (3, 11), (8, 40), (9, 11), (9, 41), (10, 11), (10, 42), (35, 33), (35, 34), (35, 43)]
def r1sG : List Nat := [2, 8, 3, 9, 2, 3, 8, 9, 9, 10, 10, 35, 35, 35]
def r2sG : List Nat := [0, 0, 1, 1, 34, 11, 40, 11, 41, 11, 42, 33, 34, 43]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 14
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe70f7961e3443c2bd27c8c12bbba077aa3d018117da013c75c275ef04b5faed740bb770d40002ab52906bf9c256ffa8a0edadb010cb37862
  | 5, 0 => 0xf14aad25c26cf6d0bda03d2ab4f5a5f5b1a546b75e0d94a04f517d914d45e48736835fef126ce0d7
  | 6, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030000030370700000707f0f00000000a0800000a08f0f00000808f0000000f00c0c00000c0c80800000808
  | 0, 1 => 0xf0a00000f0aa0a00000a0ae0e00000e0e5050000050500f0000000ff0c00000f0c40400000404b0b00000b0b
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x321e45207452c745e7b45218452d04510b451cb45a2045219452874521645214432104
  | 5, 0, 0 => 0x5f21e5521e05052e74521e75521ec505210452d1e50521c4051eb45a21e5
  | 6, 0, 0 => 0x521e4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7287dbe0039ace0907caf8d7824
  | 0, 1 => 0xffbb9acfef4653e0d7fff18479ee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x253dd5ff5423a0ffc27e0dac22a0
  | 0, 1 => 0xbfb2bacfef1453607f7f05042bef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe835f142e1b2107cd5cfd886d0ea6063bc5bab33ba27dbcb7f92c8014144b9063869959f
  | 5, 0 => 0xde0dcf38bc0e117bbaa424b4b9e75b0ca82f04c788bebc24859934fd7b039cff54429f0f4c77250b3869959f1ecaff54
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20080821011420200000308080001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5a22688
  | 5, 0 => 0x10010400
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 1 => checkCutEntry dom_11 roots_11 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 7 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (17, 1), (2, 34), (17, 16), (18, 16), (18, 50), (35, 33), (49, 33), (35, 34), (49, 48), (51, 50)]
def r1sG : List Nat := [2, 3, 17, 2, 17, 18, 18, 35, 49, 35, 49, 51]
def r2sG : List Nat := [0, 1, 1, 34, 16, 16, 50, 33, 33, 34, 48, 50]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xac4939cf
  | 4, 0 => 0xcc3cd03a9e9958d1614609e041d5b1d22368236322ab64c7
  | 5, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000a000af0000000f00005000500050005f000c000f000ca000a000a000af000f00000000c000c000c000ca0008000a0008
  | 0, 1 => 0xf000f3000300030003c000c00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x613a42639461834761342615424134
  | 5, 0, 0 => 0x26134
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf96d74069ffff96f80aebf96
  | 0, 1 => 0x7f514a80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcec70e79e78186fc8a48000
  | 0, 1 => 0x375b7a48
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x98af60404213af5929c5ac2a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 6 := S_51.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000, 8, 40)] (by decide +kernel) (by decide +kernel) low_25

def isoMv_46 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_46 : Lower dom_46 roots_46 goal_46 7 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 10, 14)] (by decide +kernel) (by decide +kernel) low_27

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (2, 34), (3, 11), (6, 4), (12, 4), (7, 5), (13, 5), (6, 14), (7, 15), (8, 40), (9, 11), (9, 41), (10, 11), (10, 14), (10, 42), (12, 14), (12, 44), (13, 15), (13, 45), (35, 33), (35, 34), (38, 34), (35, 43), (38, 36), (39, 37), (38, 46), (39, 47)]
def r1sG : List Nat := [2, 8, 3, 9, 2, 3, 6, 12, 7, 13, 6, 7, 8, 9, 9, 10, 10, 10, 12, 12, 13, 13, 35, 35, 38, 35, 38, 39, 38, 39]
def r2sG : List Nat := [0, 0, 1, 1, 34, 11, 4, 4, 5, 5, 14, 15, 40, 11, 41, 11, 14, 42, 14, 44, 15, 45, 33, 34, 34, 43, 36, 37, 46, 47]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 9
  | 4 => 126
  | 5 => 160
  | 6 => 54
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf3458221d323d79dc8e03226c5c32ba8b80aac7e8b6a65ff71e462f22a509c681c9f28b3
  | 4, 0 => 0x78287d2476330c0374dd734a6f11916d6982e6fc68e05faa655d865b63737e78635d772f62f883c75f86a5b059661e7c4eaaa7b64d8c79284d87d1e64c293b734bd59bcd4b6013c949d87ee143d0119f43bf792a41838f3b40963536404218143fbaa80b3cfbd9e03cf809c23be3378c3acd9cef3678c9bd312b2496311a5db22d88c9d62d3f8c9a2ba3f7322b66f2fa28887b74282d169124348f352300076e221cdb2e1fa58fb61ef072a61a916d521a597b1917bc6169178fbead175790e916b27e6f1117e90e11120a0110b5ed750e23787d0e0bf21a0cdfada40c2e381a0ba9e3980b1f9aa40b127e8b08f6695a076421cf0604ad2c0348e2660107f336
  | 4, 1 => 0xf4cf73ccf3b5586ff2ee65abece78818e686e5b1e68485e4e5b2b49ee3414d44df899e0adf64ca0edea0c310dc1bcd3dda0a3e19d8aed7c2d574fb59d2c615a1d26a3773d02ebe3cce255bdbce0ce760cba708e1cb37db77cb20c76dcad30af7c9c28b94c9853205c8f04a2ec82fefd5c64b559cc0cd8a12c039a14bbda4c947b702b324b281ea0eb0c96ce3ace6550dac41b788a9c04b45a6f64584a5eed6cca1cea111a067f7279ee92e099edd9ad59de35b629c1422209baf51a09ac9358093ca50ad9371ac2d929b8ed8921c3d1e8f5078468d9487c38ac8c2eb89560ff7892cda178446a86383a197de829c26857cb0327f7a9fa6a6
  | 5, 0 => 0x58771c2f586b5fe75746a3be4f6ac9104ed1d8214ec9490d4d88a5e94c554c804b8c3fb44b68cebc4a4193b24a18620e498987a847d4907a474473a0441f955943051eb142bcbe454183c9573ef582d53e2c55fa3cb4b68d3ad69b6f3ab529e3394558ef3863fe1536e941e13657d9d03382cde7331dfd6731d02475317407e92e96480c2d88c9d62cc1a21a2bf04ec72b66f2fa2891e711288493bb282d169125271c07246395a423bbf65e22b289ff2091b2601f868a3c1eb36bbe1d2bceb81accdc7e188a34a418194bed15c9a8be1265ac171064f4ca0ed4da270e23787d0ba20c3a07133f6d06bd4467056b85070424a7ee0348e26602358f0c003913bb
  | 5, 1 => 0xcba8699fcaeefcd7c856d053c80b6aa8c7e21608c6dcf296c5ea423bc57895f6c2fa7688bf5f99e7bca2d123bb410298b99cb93cb3ab0639b2da5792b00e92baae52318bad3986d1acd4b651aba84cd5a90b8b84a8c2da56a720977aa650fcc59f461f919edd9ad59a4bc65f993ddab398cfb39598486a619827a88992025e4b902927408d85b8278c7f81a58c4515038b4af9de8a67cd9e88fe02cc885bbfb38845f6c28570ead9850c1a59838c4dea81faa57680d230eb7efd70df7e3dc6647c4a7b907b3c591c76b18e8f74cce26a741de87872f3caf671b327d26e6c159b6e4f9f9c6e0ff90f6b027c456935906968811002641b74d95e61fed05a13447b
  | 5, 2 => 0xfbbc9e9dfa88e9d5fa672f8ef5df7a33f506ac51f177cc87ef7648b8eed960c4eecb01d4ee1486baecaa83e0ec81523cebf5f5ebeb91256bea64bbefe7baa80fe5dd0694e4b07d99e2ea9916e05c8b91dca49f7fdbbc4737da0a3e19d8d053bcd75c83ddd3d1ecffd16408bad0ff383ad08adac8cfa3fc2bcf453ac4ce2a2c51
  | 6, 0 => 0xfc2d8754fa629f43f71d06d6f5a92930f365579cefb05c7beadfc3c1e8457dafe645f105e3dc666be1e8a0f2df139509deaec489de2c3c85dd60eb97da270f2ed04dd690cb17515eac2354a7abfa2303a49e7f3a9d0893a99812195e93b1e56a934b6f3190dcd981907809018e7b60388bed52b37cf4cfdc7c8fff5c7c1ba1ea7b34c34d7ad601e679baf37368028e146417500157c13b2847bec78945dc8d813db6972b3bb9ee6236dbc10033ec86d5326c9bbd312bf8992de4e6622a8e380129ce8d8626cd203e1e84921819fcdcbd19e066be0902586f
  | 7, 0 => 0xe9475e4dddfd62dfd975ad84a7be4e768fc6a7577bde9db2578aea253f42ac8c3c6da0a33c08d023
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc363600003636ffff00000033ff000000ff00c8c80000c8c8ffff00000000fafa0000fafacc330000cc33
  | 0, 1 => 0xffff0000c8c800ff000000fffa050000fa05cccc0000ccccc9c90000c9c9c8c80000c8ccff040000ff04373700003737
  | 0, 2 => 0x505000005ffcdcd0000cdcd040400000404ffcc00000000fac80000fac8fafa0000fa00333300003333000000003333
  | 0, 3 => 0xffcc0000ffccfafa0000fac8cc000000cc00003300000033050500000500fbfb0000fbfb00000000fffffafa0000c8c8
  | 0, 4 => 0xc8c80000c800cdcc0000cdcc000000003737ffff0000fafa050500000505fafa0000faffffff0000ccccfafa0000c800
  | 0, 5 => 0x500000005fffa0000fffafa000000fa00010100000101fafa0000fbfbfb000000fb00fbfa0000fbfabbbb0000bbbb
  | 0, 6 => 0x50400000504fffe0000fffe053700000537373700000000ffff000000faffff0000fefefefe0000fefefafb0000fafb
  | 0, 7 => 0xff330000ff33330000003300ff050000ff05050000000500ff0500000000ffff0000c800c8000000c80000cc000000cc
  | 0, 8 => 0xcccc0000c8c8050500003737ffc80000ffc8050500000404f0f00000f0f0aaaa0000aaaafecc0000fecc323200003232
  | 0, 9 => 0xffffff0000fffaf0f30000f0f3ffff00000505f0f00000f3f3f3f30000f3f3ffff0000ffccffff00003333
  | 0, 10 => 0xfefa0000fefaffff0000cc00000000000505aaaa0000aaffffff0000fa00ffff0000ff00f3f00000f3f000fa000000fa
  | 0, 11 => 0xccc80000ccc8cccc0000cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x868c304105982120cc104146084883080c39820818c284066080803
  | 4, 0, 0 => 0x41019c40410f0c402447194046888e4041098c40404e9c4041061b4086889941e10c0c4041061740410b154281098c404109114041019041e1008c41e3018e4
  | 4, 0, 1 => 0x410d0c4280460e4180c71940410191408046254047c2034488420343e5020340410d0341e106234041110c4041041143e5009d442082084041100c4047c2084
  | 4, 0, 2 => 0x4208213404101ac4041158c41e100914046950c40430a8e41e7c201404246154041149140830a99404101a84047cea34046060e404106274042408c404113234
  | 4, 0, 3 => 0x830419408301b440410637404d82034044860e40410635408304344660460e4640820341e118834041180c404b462f4041099141e1060840424623404b96914
  | 4, 0, 4 => 0x1e7c2034741060344810c0c4041019540a1008c404c418e4044518e408c4199408451994047c1b94040c73840469511408301a5404104154043040e4047ce834
  | 4, 0, 5 => 0x41208343e04e9940410d404047d6834044c60e404fc0be4084c61945cb46194281062341e0460e404f463c4761062341e10191404106154047c99d4423c2034
  | 4, 0, 6 => 0x47c218442100c7404fc2034046860e404106464040c88e408686194420818e428100914047c18e405146394080c899404106444050c04243e101994661008c4
  | 4, 0, 7 => 0x1eb820c408046074051568c4188c719404101b8404a8091428106034920820349008203404108954041188841f1420c4041060840410c114
  | 5, 0, 0 => 0x47c0ad18a0820c46394104188caa8208301b95041268c84b301040231411f084c6280041098c4000972d1880820c3a0d414a19087282092c64251e0820c06a007840231024a1908ca8208b46235
  | 5, 0, 1 => 0x3e1008c32a001043431260208311a82080462f5000820322801082080d010482046280047c203404f420118a082015a454104024862a404b820c5051420c06a0011f0275012e08048a8208048c05
  | 5, 0, 2 => 0x410d0c50a125422265413d08311a8208b460350a1218c84a082012239410402323a827e1008c504b820c06b381040231410402304282023088e5420808c1ca08f81183942011844ca8208686115
  | 5, 0, 3 => 0x4fe1c27ca0825184454104180c728208311bc5041008c70a0010c4639120208311a8208c40835920820118a0808c1d414004188cca040230e995041009146b201040231414a84447282080464f5
  | 5, 0, 4 => 0x5c1008c32a09f8402454a0487088ad2041090c5041188c46a001012239120208048a8008048994041008c20a0010434450104024c629f8676119504b80ad18a0820c068d400f08301a5204106235
  | 5, 0, 5 => 0xa40808c3aa0010c06391221080462a4041060353e5020118a0821a02314004180cca4804100915041008322a84104020d411f08041a8208694115080568c32a09701183941040230e2d204100915
  | 5, 0, 6 => 0x41250c50a84104188d411f08311a82023118e51e0820118a0820119414201188ccad3041008c5090c6420ea00104185502011838caa10410c0c5a40820c06a08231024540020860620208301885
  | 5, 0, 7 => 0x640820118a0821a0245410418751ad2040568c5041008caaa0010424310f94867612828a1008c5041218ca8a082012c3161c22238ca8f08046035050cec238a0820118b1410462301a8208308a35
  | 5, 0, 8 => 0x80460332a082570231411f0230ead2040460e5041008c80a08216188d400208304214863210e504d820118a901011839508208048a823e100915000460e3280820122f96b02080462a1047c2015
  | 5, 0, 9 => 0x41008c2aa09704188d41310230728462046195041009818a0808c1ce1400208c41a0209294115041060322a082011965400208451a020804e915420820c06a08f84180d4101180c728208046585
  | 6, 0, 0 => 0x8201180d4243190871960148104023169028630ec263e502431909a402090e1116000010118390024041008c5000020118650104863211c6a4082438445813f090e1116000a1c22239400487088995041218c8441800208046235
  | 6, 0, 1 => 0x41219d8445800208046115041218cb1098021041008c50008f840231411f8630ec26a40a18c84399082090e1116047c243844580431908719504121c222f9ab02090c64264208f848709810494321116000824a1909400208c408c5
  | 6, 0, 2 => 0x104180d0104870888e604fc24319098002080568c5050c64222399082863210e6047e18c843980025c1008c5090c64222658f84863211960000104024500023f0cec250000104188d0002080461d5000824a8445414319087386
  | 6, 0, 3 => 0x8201183941048632138692082431909824318761196900824319098104863214f6
  | 7, 0, 0 => 0xa40824319098002863210e5001218c84654104863210e6000010402310002090e1115041218c3b0981048632111642082431909811f090c6426
  | 8, 0, 0 => 0x2090c6425
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffc03fe299ff00000003ff28aff003593fc00000fff1bfb00038000
  | 0, 1 => 0xff003593fc00d7500f18a67fc38d75ff00759bfc00d7500ffca6c03ff29b
  | 0, 2 => 0xe75dffc39d77000e0047fc00000fff1bfb3ffc628800f1ca2803c728a
  | 0, 3 => 0xffffffffffc6fec000e00000000000000e400bffc7fee00fffffffc00d64
  | 0, 4 => 0xff000003fc39d7700ffca6fffc6fec000e404fffc6ffdff0e35d7fc00000
  | 0, 5 => 0x47fffffee00f18a200001002fff1ffb803c728afff1ffbaafc7bae
  | 0, 6 => 0xe404ffffffff000e404c0000000ff003593fffeffdffffbff7ffc6fec
  | 0, 7 => 0xffca2803c728a00ffca6c003900200000003fc0000000000003fc00d75
  | 0, 8 => 0xff00359003ff29bffffffb80038011f4f03f02af06b2cffffbff403c6288
  | 0, 9 => 0x35d7fffffeef4f03f03fc39013f4f1ff2bd3c7fcaffffffffffc728a
  | 0, 10 => 0xffffbfb3fc38000000e404eaf06f7dfff18a23ffff28af4f1ff2bfc00d64
  | 0, 11 => 0xff0e3593fc38000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x56b080dea43dcffa94f7f23ffc20c856b083fea5010f9f7bfb3e57afef
  | 0, 1 => 0xfffff0c0dc003dfcef7b0cf397ac30c856f08f215ac20cefff0c0dea53df
  | 0, 2 => 0x6084f7f397bc33060800433aa5010c8f7b083e7dec2031a14f3c00003cf
  | 0, 3 => 0xcefff0c3e7dec20c85eb080c4003cf06084043e7dffef0056bfbfe7dec20
  | 0, 4 => 0xc856b083397bc3000000f3fffffffc0608404fe7defeffffff0c3e7dec20
  | 0, 5 => 0x600004fe7fffecc8f7b0800001003f9f7bfbf23dfc20f9f7ffb2e78fbef
  | 0, 6 => 0x6084043ffffffc37084f7cdea5010ffa94f73ffffffcffffbff3e7defef
  | 0, 7 => 0xf9ffffbc0285000cefff0cc0021000cea94043ffffc30c856b0801800010
  | 0, 8 => 0xce5eb0c018213dfc8fff0801821010f0f43f02a70eb2cceffb0c0c6843cc
  | 0, 9 => 0xf3fffffffcf1f43f3ffea5013f0f43f3fc7d5fcffffff0c3fea53df
  | 0, 10 => 0xf9ffbfb3ffffc300000000ea70ebeffffff0c3ffffc30f0f57f00c4003cc
  | 0, 11 => 0xc85eb083397ac30
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 49
  | 5 => 124
  | 6 => 119
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe794875f5e485aff08fbb86eadfc3c1e757954be523a493dc3645d5d04dd690ce19e655c84bbb84c83a99b7c6dcf296c6b0261cb41ded41af7355acac2354a7a63928bca5fd56ab9d4c5ea09827a8899359effc90cfe60b8fac06088a0a8829876a1905840b49d7763df8da6e0ff90f6ccd14e068938e8165d8ffc264fb31a1627f8ceb5e61fed05873c4c05595ed14521376f145a5ff783c1fc7cf3645e794326c9bbd313b2acf300a541b2e3cf38d2de4e6622891e7111b19ef991af2b4ef016184f5
  | 5, 0 => 0x725cdb3b722143026e4d048a6ab7216f68714d8c67e6603966c43ae565ead3e8659c41a3641750015faeb4635e81c4ba5cb4e1d559b1b2fc5983f298573bf77352638aec51757f4a4ea017694d92ff5e4c882470499cf9b34927128648dd25c2465b26214446cba3409186083eab37e83e353e473dae107b3b576e793a9251ee3a5a6ad239ad88ec39ad65c639516c6037d19dbb3605aee435b6c9a134900be8330e1bc031c75b8731c35cc2305c41522efb188c2ec0abea2cca1d52284267f726c999f724e59174236477cb223217ff21cebffc1f14604518fcc35f142ebeb913a71bd212f3181e1187b9170f8615460e10540d0db932610902586f04048be2
  | 5, 1 => 0xff77b538fc2d8754fb166b45f4964ba0f2ed16a6f0b3fb96f0351de3f0043cd0e94775d3e7b08ef1e4e75d87e4060c3be05404e1df414e68ddfd62dfdbd4d636db7972bfd975ad84d562f7d1d3a78f80cf7b4e9ccf4a37a4ca9012b9c7a95eebbfd99885bfb9e463bab08c54b95abca0b6d248b8b4d30745b1ef0574ad675019ad0973a4acf24c17a674ab1fa49e7f3aa3b531bb9cb1171b9c2082a899f062e89676a4b493b1e56a927786738fc6a7578f1cccf28d7e08278a9998348a612d248a2428ec86825ad1833da75f83033abd7f32b52a7e7382ed7c6e6bdf7bde9db279aaad77764d83e6744376e473dc82a6
  | 6, 0 => 0x5ba028a85580c95553e31fd351f0573a5191496950d3c3544f45f8dd4d8837c64d81105f4d09940e4cf6d8ee4ab32bdd4a4e5b5d45e89c5645812a0a43aa6ef03f42ac8c3d6e2c573b576e793b28c1d23adc66a73aad9414395bdeed3654b14c362a5f5635ad773a302f8ce22ece6e812ca0dbd52ac37c4c27ff330127ea1e5326e19bf923f7e92422bc7a4a21de4b0821c360111f7033c91db20a241bd883b61bb76bd81b52350017fa5bd4176629e41720d1bf16b4c83a14abc546140214ae12550207117b9b0a115886ef112d08c50f49110e0e7023560d7c2e290bde243f09c790d6097b227808f80a7c06a6168f0641460f05427a1e053fdb7b0514ee4f
  | 6, 1 => 0xfa30de8bf74a6e82f1ebed43ec224d2ae36264dde14790c3dbed0874da8bdfaed8bda17ad3a78f80cef53eedcaa52767bfbf85dbb9c6c625b98a0a69b79f8e82ab087c5aa7be4e76a7a8cba99bc5e50594d83cf5915af28d907824a98ebfa1028a37eba78a2872cb8a2428ec87659d58870a39e184db3f7780538a1c7f3856a27dd631057cb1d1a97b0c15be794e7baa7855a138773b96547620d9db73774c1c7167d63b6f9af3566eef96c16ce020e06b6a5fa76b4aab856b133dfb65d0755f60b4f6295ef358bb5e850c2e5cdb44d75cb65ad25c1e4cd25bb97c52
  | 7, 0 => 0xdb303c9fd37ae575a2db35a4983672418151f4be7f3856a267219c705b081aa8499cf9b33b576e7914f99a1c14de6d040bf0396e058fe465058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6280c40a0001841404051008000000564814402002044020a40900000061000880c40a00000005a0429028000e1000501c40a0001840400000019000e2010101c402813148000c071009440220168102400d1100805a240900048812004081c400502048010203100000000040501c4020000000a084090000081103
  | 1 => 0x31441400648828000e1050010020200028414004208280085105001922020020440400608808000a10140988400000384050a05102a140e2050301440a060388158a05102b240620500004202000000010a03102a1484205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10504704404808530b04b2c7280248207183140103042040
  | 4, 1 => 0x104e4090483c53862c1102340
  | 5, 0 => 0x4f5cc15e68411a2ce68174f71b6996075c5216553513491
  | 5, 1 => 0x30021714469a68c46081a5e105e01a7162d800812074059f
  | 5, 2 => 0x2689e605180c0258876a31561240838c06811401cf6075a2
  | 5, 3 => 0x6ac68769aac80140080010da68302a01a1c8685129
  | 6, 0 => 0x5ac8d4cea45e8f2c7071cb188a28e27ac79eb23bedba2aad
  | 6, 1 => 0x5a371aca34635b472db9e52a8d65b2b11caa8b0be27a289a
  | 6, 2 => 0xcb4ca38a2b2aaacd51a96cd4b32caad22634cf68f4d6db6e
  | 6, 3 => 0x116914588a28a36a2518cafb22b238918d1
  | 7, 0 => 0x5a28965a259659659671671c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 126 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 126 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 160 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 54 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 54 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 34, 38)] (by decide +kernel) (by decide +kernel) low_51

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (2, 34), (3, 11), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 42), (17, 16), (18, 16), (24, 16), (17, 25), (18, 50), (19, 27), (24, 25), (24, 56), (26, 27), (26, 58), (35, 33), (49, 33), (35, 34), (35, 43), (49, 48), (49, 57), (51, 50), (51, 59)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 2, 3, 8, 9, 9, 9, 10, 10, 17, 18, 24, 17, 18, 19, 24, 24, 26, 26, 35, 49, 35, 35, 49, 49, 51, 51]
def r2sG : List Nat := [0, 0, 1, 1, 1, 34, 11, 40, 11, 25, 41, 11, 42, 16, 16, 16, 25, 50, 27, 25, 56, 27, 58, 33, 33, 34, 43, 48, 57, 50, 59]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 17
  | 5 => 50
  | 6 => 36
  | 7 => 8
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2372ab79
  | 4, 0 => 0xeed2287cd6ef3c4cd4c1a460d0d2c59893b8d904933769a17ad0e4687340a80b6f76068d6f1350815cb4ab1852b01fd751fadc362e6d3b312ae8002b17f807a8145cb715
  | 5, 0 => 0xfe8844abf796d05ff2115c2cf154b552ed157426e477c08fd65a8814d53287f6d1a9c82acc796940b835f2b1adb3ee32ac82a7aaac0ca8caa0b464b79e9636349e3d166999d11567924b328c91fc24ae8c09177f7f2c22bc6d8e007e6d2a177b6596dd86646cdcb06429ffca5a4cfabb5635ef4d52f21bb652b01fd75169ecd04d9eb6b44ae9541a3f9110073acd33a73960116d348b189a2e09e5d22cb086db27ae23d724e8c20422e2215a1edd63271b86cd7412ff8c0511a7547b05bb7c0803dd18710202ff9d
  | 6, 0 => 0xfccb9055fc4496c0f0dc2aa3ee6432c6ddc13115d83b7632d2502e8fcdeaa29bcb8d322bc51c6662bf8fd7bea66c171aa60b8ae69ed8dd2592cc13e390ee077c8f8041d08747e981766ca3b675854bd6740f33466f4330c962663c065c2420f9518fca974bc13e3c3e70bac730d8cffe3060454f2b535bcb1c2b91e017bf90de0feaa0250e5af45c0aebc7c9090c8210
  | 7, 0 => 0xff13f26acf7e460ebc5f363eb5f0be62aec74b759113e5435bafac8c0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0c0f0c0f0c0f0c505070705050707f0f0f0f00000000e0e0e0e0e0e0e0e00f000f000f000ff0f0f0f00030003f000f000f000f00a0a08080a0a0808
  | 0, 1 => 0x3000300030003f0e0f0c0f0e0f0cf0f0c0c0f0f0c0ca0a0a0a0a0a0a0af0a0f080f0a0f08c0c0c0c0c0c0c0cf0f0f0f0a0a0808101010101010101
  | 0, 2 => 0x20200000202a0a0b0b0a0a0b0b000030300000303f0f01010f0f0101a0a0a080a0a0a08000000005050707f0e0f0e0f0e0f0ef0f0f0f0e0e0c0c
  | 0, 3 => 0xf0f00000f0f0000f0f0f0c0f0f0f0cf0a0f0a0f0a0f0af0f00050f0f0005f0f0d0d0f0f0d0df0f05050f0f0505303030303030303505050505050505
  | 0, 4 => 0xa080a080a080a08d0d0d0d0d0d0d0d005000500050005f050f050f050f05f0a0c080f0a0c08f0f0e0e0f0f0e0e505040405050404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x247040414a183404a012424a00341510404409040414100f4141106414e040408d04c4141286424b04a42411004141008414704641440034
  | 4, 0, 1 => 0x2412864
  | 5, 0, 0 => 0x14128c1940147040414d04a5945347058515b04a6145341100514704c01456816195141280614504a3175141296554528c0d5500904a010550128c514b04a01453412935
  | 5, 0, 1 => 0x5044010534a003514d0446145044300515b04a3145781280515d04a0145681319514d04c214568a603514704c554570128c500504a190504a615514d10c0d4934128c5
  | 5, 0, 2 => 0x141280554534a603514d04a194528c003516204a3145347040516104a014535104c514d04a8145044315514d04c3d49341280514128019427c128c515f6190d4568a3035
  | 5, 0, 3 => 0x24128c014014a0034
  | 6, 0, 0 => 0x534704c5005341298500504a300514d04a31860057ca603515f741319615f28c603600534a303515f8c128c614d04a31560057c1619500568128c5005341280515f44128c616134128c615f04c6196
  | 6, 0, 1 => 0x57cc6435005681298515f06528c615f044298600534110c515a04a318615f741298615e34128c615f04a308614d74128c615f065298600504a315515f10a303615f04a324615f1c129860001412804
  | 6, 0, 2 => 0x14d04a300615f04a326615f8c1298615f04a30f6
  | 7, 0, 0 => 0x15f74128c60057c1298515f04a318615f1c128c600534128c50057ca30350057c1319515f04428c6
  | 8, 0, 0 => 0x57c128c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcdfdbfde01eb7eaffc000007fe77f7dff0ec0ebfe04804003c4fc57f852054
  | 0, 1 => 0x32024021ffffffffffffc3aff85275cfffb7fbd9b996197fc2902a00188082
  | 0, 2 => 0xe11fe149f7800003c5797fe092ff0a4eb801eb7eaffffffffffe77875
  | 0, 3 => 0xf2ffc021ffffffffffedfef797fe031fffff1efe5ffe2ccc8cd3cd007ad8a3
  | 0, 4 => 0x19a101d3337f6c738002402100f5bf57fff6e153fffffbe807ad821
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xecfe3fc0af4bd2fffe90a5077ef1f7c5705c07fff4bd2fea3e8fe0542d0b40
  | 0, 1 => 0x1301c03fd9fc7f83f3ffdb055ad0f5ca8fa3f8199986583fff8ff00810e083
  | 0, 2 => 0x300083956b43f7c0c0024ff87fe283a85a1e800003807fbff8ffe7fff1fe0
  | 0, 3 => 0xf0ffc401f9ffff82afe8fee7a7fe223fcfff7c7e9ffca8ccccf34faa52f0a3
  | 0, 4 => 0x150b43d0373b7cf1aa02e023fcffffc751f46d03fffffbe2a52f020
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 34
  | 5 => 107
  | 6 => 162
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff5b96cff4a296f5f2148015edabac94e33e4830ccbd7cbbc8c21c2fc37dd910c0691c31bcdeb830b2796d60a9e850bca4424757a089eb7b9f5d6ba99a96813092d9f7be807e7fed75e6012575854bd66fae36df68df85605f246be75e54a04d57601de85310d5264ecf014444441c312c160d5f27e3a805274f967611a7547b07bc30b001294c81
  | 5, 0 => 0xad32a242acbba71faa4ee80fa3d90d7fa30e18f19dc832839afea2c39179596a9113e54390a21d8789508c0c85ea107884e5d0f27d861bd07bf4df6978c15956785405cf7788de6773f1a863703a440d6fb3edae6fa3e6186e5a87dc6ca3d4b66b9a280b6a0684986722d10a660453be641386e26125a7a460c3122b609196155c97ebf75bafac8c5234682f4d409de23d997e743d8a7e9e3bff934c3a6b4c20393d3eaa3804c3bb353afde22b567fb427882bf8253c66e6251f9d7a22e6f7e92230c2ce21013bc41e03d84a1c73a97e1beea7c117bf90de171628990f11b2fe0f0260ba0970e87a0886f90b05ff7c5a03d738a502f5773902041bce00190844
  | 5, 1 => 0xfcbfd8aff9f793cef90edd25f620b7cff223f341f0b75505f02cc6dcefbb64c3e914623be5cff3aee2f37973e292339de0a5fac0dd9b534edd8446f6d9cbeb1ad83b7632d7920dedd6440ce0d54e995fd3d880cfd335c764cf7e460ecf0c7e52ccbd7cbbcc1bf75dca1c9840ca0e6cfac23297a8c22f898fbc96171dbbf07c9bb9c07f8cb99e6cebb8d7e6bcb3b99276b1591820b15103f8af2800c4af1387d8aec74b75aea4a4d8ae63f292
  | 6, 0 => 0x5a1c091958f1d00356fd873c55b5a91d53f08e0653de03915096e8204db527d74c2eb4744c2c264e4a25c114480b13b746fc9e734677704443e5a6ea42ab7d4b3f6af7753e7591563de9876c3d5622633d45a29b3d1938443ce606333c55fb053aa69dd83a9ef4f8396d0f6e385ec8e5380242eb378eeb7934996d143483af6e3339936d31a80ded2f4793972f3f7f6f2d2ec19c2c4877812b79399229dfe903296ec67b24bd8a78240767321f65d2121c2883c71bc5544f1bad763619e7fa5f15ba0beb15862d3b125ffa721227ae880fb6f6d10f0260ba0e9098fe0e310d2b0c77c7030bbb60490a625f7c06b4a15706a72c5f0447e24703506c99029e0a34
  | 6, 1 => 0xc62d9bbfc59e75ecc5700b44c3c051f7c0b515ecbffd4df6bf67a6ecbf2c1017bd59f062bc5f363ebb78fa15b960281ab2a3e9edb1857134ad33a802ac2d6267aa1a58f5a5e5d455a5a38837a576a76fa30e18f1a30732c0a15648f7a01711039f46535d9f150c9a9dae828596a54a32949eeb8493621e3d92e607d592590b099257979f907948c58fef09218be91fc38b7667ce8980914581abf49e81729c49812576f37cdff2217c4cd73c7bb00366754192eb74bf188e7493c4e06eaf9cda6d380ad06b26dd0e69e39a5d670c46a464a3b826629c355a61acb038608556705f90f1ee5f4421ba5edd3ff35dd032dd5cf4d2525c28f7885b72c26d5b25c004
  | 6, 2 => 0xff8168a2ff7f26a1fdd207b7fd61eb87fc9147a8fba20aa8fb749747fb02aea3f1098be0f0dd32ccee28bf84ec490353eac8395de8c92918e5fda6bee59d0667e390e7aee3671ea8e0fe902ae021f484dd1b0d1edceac13fd929f383d88f1b14d6572792d50c53cbd2dbdfc6d2a3c54dd0fd7416d0c36bd4ce1d5439cdef792aca1aedeac84a408c
  | 7, 0 => 0xff8168a2ebb17d13e4fac21be292339ddf9b2bafdd329d31bc640ccdbb341e12a967b5099d544d899374a8b289a9dbc07d6da2187a230fa478f12a1a771306257407ca1a6ecbae436cb2dc48638b81de4638bc0343cbfcf33d562263104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a01100800c5104804000000c206000080a20200000200810008100880800001002000031402201000000108100000000004000000c200001040220200200629008000000840c006290a40200104402020010a2010105900314c04000908040485400c53010010001100000000000080068900401403140a301000244010000040028808004000c400001000220220a0062980c2500314c0400688804040040085203
  | 1 => 0x411010000040881000000184040000014204000008110100000428808000000000c00000142020000002101000004288100000314404008010a40400244022010008205101000020288040000000000000080620200102031010000001840800628144020000806201000000108000000104408008498a402000180a202000246290080006028804000010a2060034402201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xc639030f38038d20c1cc0052c6001289207185103081040
  | 4, 1 => 0x380
  | 5, 0 => 0x6644ca8e20215e07de71d71b4da59961759329550a4d244a
  | 5, 1 => 0xad30195c0aa79294d39d5a0a8606644e75532a66c085e4a5
  | 5, 2 => 0x299aa9457c0a4d14dc61b86f4d94d39d56ca92e92d64ab1b
  | 5, 3 => 0xa4d786c8d3b139f1
  | 6, 0 => 0xcaad2ad2ae6ac96d35d38deddf55edd8ac97cb5d74cd2cad
  | 6, 1 => 0xb79dadd34eca756d0ada6dcab555eae72daa2a75fad97b57
  | 6, 2 => 0x5dd5f3cb3b6dda7d97856ef3f265f9e77e4ad39e34aadc8a
  | 6, 3 => 0x9aadaaa92572597ebab67b74eb2b575fce978745f8e56eb9
  | 6, 4 => 0x9d2d95b79b75aaddaacb58669bab6db76ebb5fbb57d6dab5
  | 6, 5 => 0xe79
  | 7, 0 => 0x3658a28a2ad28a59658ab4a28a596596dad28a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 50 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 50 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (17, 1), (2, 34), (3, 11), (6, 4), (12, 4), (7, 5), (13, 5), (21, 5), (6, 14), (7, 15), (8, 40), (9, 11), (9, 25), (9, 41), (10, 11), (10, 14), (10, 42), (12, 14), (12, 44), (13, 15), (13, 29), (13, 45), (17, 16), (18, 16), (24, 16), (17, 25), (18, 50), (19, 27), (21, 20), (22, 20), (28, 20), (21, 29), (22, 30), (23, 31), (24, 25), (24, 56), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (35, 33), (49, 33), (35, 34), (38, 34), (35, 43), (38, 36), (39, 37), (53, 37), (38, 46), (39, 47), (49, 48), (49, 57), (51, 50), (54, 50), (51, 59), (53, 52), (54, 52), (53, 61), (54, 62), (55, 63)]
def r1sG : List Nat := [2, 8, 3, 9, 17, 2, 3, 6, 12, 7, 13, 21, 6, 7, 8, 9, 9, 9, 10, 10, 10, 12, 12, 13, 13, 13, 17, 18, 24, 17, 18, 19, 21, 22, 28, 21, 22, 23, 24, 24, 26, 26, 26, 28, 28, 28, 35, 49, 35, 38, 35, 38, 39, 53, 38, 39, 49, 49, 51, 54, 51, 53, 54, 53, 54, 55]
def r2sG : List Nat := [0, 0, 1, 1, 1, 34, 11, 4, 4, 5, 5, 5, 14, 15, 40, 11, 25, 41, 11, 14, 42, 14, 44, 15, 29, 45, 16, 16, 16, 25, 50, 27, 20, 20, 20, 29, 30, 31, 25, 56, 27, 30, 58, 29, 30, 60, 33, 33, 34, 34, 43, 36, 37, 37, 46, 47, 48, 57, 50, 50, 59, 52, 52, 61, 62, 63]
def mpG : Nat := 0x3ffffffffffffffff
def pool6G : List Nat := [60710285475840]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 20
  | 5 => 99
  | 6 => 351
  | 7 => 381
  | 8 => 110
  | 9 => 15
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef2fcafecaf7836f
  | 4, 0 => 0xfa995d8de6fab6aadef73216db9c5279c8d26a088ea4129381770aa97996d9ec6a6111d9634cfe985b497a045a74bb9251f00c1c4e89c7d247aad3213692866a2a5b02fc20005aa31533b57c0dfa44f8
  | 5, 0 => 0x9c11fdee97ca18b896edc175944cdf85940e795a90335c948a4ab53188c5aa52844868d48225ce6d806fd277771aec7d7616e709740592c471b1be7271264aa96e1362756c4b81886c020e306b0b15ca6ab4dd5c65c41bd9648d39d46451040c643041375b7cfe2d5a74bb925542518a4f87be4d4b79617043f71d2a4375dcdc389f62c23761cd693407e61631ddf93031594a37307259943057fe8f2fd735f92f0ac176277e55ef26d966be22eb699722c3d82d2175b1f6202305341ed5e22a1d4d5e2d1cb957ac1c880af11b2c97d11b291dfc19dad3e516085b5814b5d3181329133d110a59a20c3dfa7309be228006afb14905d3867f03dd1d5d00789441
  | 5, 1 => 0xfeb8e0e4fd0d2493fcc21a65f98f0e4cf4a99b9ef3ebc40bed7c2a04e96bd273e08afd53df455fc2de5479d6ddece2d5dcce8298db17fd48d9d9ebb4d79956ced6c70380d4b5af3bd42b3d14d1d66720d0a029cbca8055fec7314bddbec38c08be272839bbf1f845bb1f8a88bab27a98b735ababb5e145d6ae92dbe4ad1f7386ac297de7a863db57a32e42e1
  | 6, 0 => 0x347781e63338718f31aadc233112eb242e34207f2cb0c3612c35553f2b678b2d2b533c942ac60bcc2a4eb135278c86e82724a9e32656562b251fc9002380f939233acb062301372722a177ae1fbb13fe1f21254f1bac45c61b11c6d51aff103c1afdb2931a0368b0198d7e3c19504bf518a84d281873ce3318405eba176862f0168791e91619dbf8150400c414f2541514131ad812edb173128d239a123973fc123931b21189f9a810f59f7f10d69e4a0feaeb3b0f8c02d60f64de5c0e1657640dbeada80d7aae910d57f7d00d4affe50aefd41209e9de160722bbae06b5ac7c054c2c58033f839f02911c0a018a1588010382b300d7a24d008291c3003ef700
  | 6, 1 => 0x6445535564091720632242f56312d27a62fe458262ca522361d8dc9161cdb89361ca342c613eef3e60d19ae4607c13145ffdacb85fa1b2065d24d6b65c7a20f2594ecf7858d774e158aa0a99587da1e55717ea6f561ac42955e1a63653a88cac530bff2f51c8007f51a4ea64519a394850eb38d3504aa24b501a5c0f4f9974e74f1080f84d53f09c4bc6fc5a4accd0644ab82a3049b6a1b648e7b43f479893a0472d16e746ee7c19468c5bc146556c78426b8d9b3e9da1c63d02d4383cef362c3c151c9b3bd3c3913bd2c6a83bbf824e3ba4c3a53ac12caf3a2114203a0567a6399bbe5f39166fb838df9f2e383ef5c9377c4b0136b5bc0136548c9136373543
  | 6, 2 => 0x8b00f28c8abc5a79885edf5e884a98d48833f7f187e4506287df7f7187b05a3d867f1bf9861c37dc85ea3a4085d9713b857f974381a7abe281380272805b5aca7f6462647f31549b7d21a6577d1e5cbb7c2933727a8bf72579bd41be79347dde77572245772dd0077705815d769d4aaa7671059f760b20f2753c68fd7288729171790e3170f2f211701bfb686fb5e60d6f5a34766f4faebf6dd32ea86db065f56d0913346d0095566c1d454e6be933226bb6c2bb6b9273516af7beef6a52314569e0bca469c687186903355c68d51f78687f97a867f27863679c9a326765c8f367278c906717eb396630fa9665cef93d6595d6fb651dfefe64c9627864bf90e7
  | 6, 3 => 0xaca95a0cabf06d3fabd5880babd523ccaaf915a2aa94d332a9c433c6a841fe74a7e63753a7bbe254a7851d93a74b060ea6e4ebaba6af8239a5f40167a597ae92a45d5d3ba3d20377a3c5c7bea346921ca20a228aa1c0af32a17986b6a0c9b6cca0737e5e9f1e0bd69eca218f9ebc5f909e3ea9b99e0b430b9df07cd39d4504219d13f6189b98b1a59b82bcdb9a855bec9a536ba69a1b36fd99eee2399949046a993d196f9820c7a898029f1297ecb871975de324974325b796c69cfb96aff25096995fb3967b3c0f9675880994efb6de94bdbc649327183893042a1992de629992682e9c924822c49183770790335c948f5a5e908f1022908ea69cb98d60dfd8
  | 6, 4 => 0xe7a6d6ebe77f97ace6b97b9ae529fb9be4ee7d3de4a04f91e2d86ea4e141ca78e047a092df99977ede203460dac10965d981d94ed89bee19d85e159ed80765b0d618aa29d4fd394fd46d1d43d209eb49d1e96dc4d1d09ef0d0bc9dfad05f04f3cd88b9baccac6277cb094b6dca3a9270ca0b8087c9dece07c9cd1a5cc8457d66c7006cc8c68bd58bc3c4a733c2c7ab7fc1f80faac0095633bfa986e9bf27cfa1bef36658be844b54be794a80be30d73bbe177aa0bb9046d0baeacdc3bacc42f9ba5cc9c7b8a03c6cb81d1b62b62e7379b62d52a7b61c3854b4d962f6b3ad772cb219bac1b1542507b110d3d2b0744b39b0693b14b0458308b0306f8ead663aed
  | 6, 5 => 0xfd1b4342fbe02f8efb3df035fa80ce36f8b2bb89f7c3c39bf5e88572f478737bf458d33df418b402f3e5c93bf30184faf221361af0711b9aefc03f07ef96949cee05fc0deca3d425ec74eee7ec1bc3a0ec0d1929ec017c18ebaf5966eb9fe6d8eafe0066ea5f9411e9ed97c2e9d2dd78e990ebf1e95f63cae7b1365b
  | 7, 0 => 0x2e94ca4f2e08d1e32d80e9352c6407552c12ac102c002f4b2af194632935e74628e3c4692565128123bf87f0238387f423396bd02262752721d3fb2b20e03fd520235ef41f4f8cf31f0666bb1e1f956e1d81babc1d3e38ae1d2710f51b35e73c1aad1e3f1a5ef093196e064f18970fa618917f9417e17fa417d76223173fcca61711194c17006b7a169c937015e3d4b9154ef3781530eee7125abdad12442677108dfb000fcf05c80f13c96a0e49db8d0de050250d2f75e70c1b94cd0b7ca3fa0ad7e80c0a9cd3050a8dac0c095e84ee0788554107493bb106a471e5068e12b90675b123053850ae037430a9028a27780156fab700fd20bf00d2b2d700c2468b
  | 7, 1 => 0x5ffed7895f4dc09b5eb499365e7bfcba5dd2db925d4b27ea5cfac8f65cc01deb5bff216a58ae9f19589ceb6e586d653b57ef3f8d57a5f30855f262bd55cf56fe5592a18653fd63be51aee7434f5a6fd74f004b644ed927454cacc4fc4bfbeabe4b59e9114a9b3bae49ba9ed547d68e3e454aa3d8448e9c8343f8662a43a70ae54385ce424362abf243394f934309a0e742e485104173da3e406bbb233dca06613d1792913c744d7e3aa5591d3aa0f6463a99cd023a8e316439f6d3fc383f3d5c380acf4537c61102374929213696434f34f2ac5c34678be93403b3df32a1d4893219032831f34f6831aadc2331345a303098c381302b6e7b2f45a48d2f434f70
  | 7, 2 => 0x8ff516208f0596a88e46ca478de4daa88d0783248bba63a28ae267d88ad5ef4889f282b58993e0e08888147b885bde8987638b6685b378e48406f47e8394a9d48374dae9836d072b83447fcf82fd936f81f2ef0781a29664816d22cc80fcaa618076cb327eeaeee67c810c2f7c1cccda7a45e6c37a2fb16479f15f8f796641d9760b20f27501c256720e91ee719264937162bd457155f405713d0e35700129326f987e2f6f29ed786e310df96c745d036bddb6766b3dc8836a6fd14e6920629d684124c667f2786367a5dec46722c013667b89e265fe36fe6516eece6413bd3a62cf7544626f64636222070a613ba4ef611cde0960fdff7e60a07002601dd90d
  | 7, 3 => 0xb73821b7b732dc51b68ce544b5faab07b5ec76f9b499ca37b3de4965b2eeaacbb2cecd8eb15c16f7b07cd920afedb434afac1eafaf4a1baeaf1ec88dadcf2e45ad9b1908ad15c347acc4225fac9074a0ac5bebacabae8fc9aa0d975ea9775949a923454aa78974f5a737af33a6b4cb06a6410c0fa5ff4951a4f9fe3ca4caabd5a483a7b1a468f3e0a4011212a3971464a2a80462a27c2314a1dbe650a1908e8da17563bda02ac8499fa66f5c9f03282d9e75d9ac9e5912e49ceeecf29cc727419bab3b2b9a9eaecb9a96a59999c7b8229863be119859555f967b3c0f9651769994ef59449487229193c3b93993bde8369357dab39303631891e2fa749026892b
  | 7, 4 => 0xe0a57a9ee07a9a3ee0537434e03a6273e017b384dfec358dde7bcefede6d3a9edda4d855dd580b4fdd2587bbdc4f2460dc03037edbf99c90db564f94da4b334fd9e8712bd99c40dfd94bf1b5d8054f0dd6e1b064d6b9751ed6968a6fd6827ea1d522d0f2d5220327d519df72d4c9cfbbd3d3e2c2d33722c4ced1b316cd4589fbcc6e9352cb5012d4cae3ff00c87eab19c85246a6c7e5f2fac736fee6c71fc81ac5d00f3ac5342b32c4f3c18dc47ed87dc4653dbbc4588134c3f04a81c3ebcccbc23b429cc210f4a6c1a1f633bfbe674cbf4ca0e7beee1fccbe4929dbbdc6c992bd350747bc3f83edbbf51af2ba0d7012b9f0fb2cb9cf7160b9125b9ab792a617
  | 7, 5 => 0xff2ba25ffe365f61fdba94a3fcd7b509fbd8e446fbc1bc8dfbbcb1d0fb88b486fb6c0be2fb2a5f25fa8c2d8bf95b18eaf9008fb6f8f99c2bf89be637f896582af87cb44af7e7d309f7b6b0acf72f125df6019973f5e7bc4bf59b1712f56827ebf539372af4b2075af467878cf437c485f42bd9dcf3f65f4df3d61ba2f399338af34fddc1f3087430f2ab5983f264f3cef0b9eb6ff09861a3f08698ddeff3f66ceff3c330ef956c91eed080b6ee2ae944ee05fc0ded39dc8aed105b43ece046c1ea174f92e9b79b0ee7efba21e6d4c376e65915f5e59b1a55e46cf6f9e4262797e402f227e3960050e2785dd5e1d79ed6e12a6add
  | 8, 0 => 0x895dd9a188c8f860861b4d85861a5c8183490ab0801c3ae37e07b0f47dd6920f7d57e2b57a98c065773a3b4c747725a77134998b6f36b6b86ee55b736e85fdac6e04382c6c3774eb6c15eb1f6535248a63e033f7608a602b5d319ff65b69bf0959d31add53ebb6ee509f8ca346cd9c5043cfd022408d44063eca17bc3bcc4b8e3b6b92a3386dc675376a4f6935db2393358af98e352b3a5934bca48e32c6a5cf31c32ec32f1583e82cfda1512c8c60822c33b3742974afef29667be12668afb32326239722b3913a213fea01207787b81fd5f0941d3ebfa81a2ecfee196939d21844b0bd0f4142b50db6ae63080127790737ed1e04be9b5d020fff7e01c0cf2f
  | 8, 1 => 0xff123350f87f3071f8350b36ef96d1c2ef2e9b0fece046c1e9877a69dc9a6785dbbb29aedb2c04c2d5e9694bd4b5a9d7d41a74ead2c7c583d1c37e0ed14ce07ad03a22d3cad7f953c82a4e78c77768a6c2d474bfc2157f87c026c9e4bf75efa6be620e8cbcc844cbb6b375dab3439a7eb141b29aafee5266ae1f5e05ae08364cad70d8e4ab4015eaaac32e09aa70fe3da7e190d1a77db8c7a4c9dd97a4ae5f18a156df129c5dc95196b370b895dc7a0f956af0e48c0b847c
  | 9, 0 => 0xf61649e1ee12c54deab44034d8af2972c0a94172ba47a138b749d50ab40748eeb158ad0f62a89ff75d017f513e51fe3b3ba45360358f846f26bd9f66
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc33cc33cc33cc33aaaa0000aaaa0000ffffffff00330033ff00ff00ff00ff00eaeac8c8eaeac8c8ffffffff00000000fa05fa05fa05fa05eeeecccceeeecccc
  | 0, 1 => 0x505373705053737ffeeffeeffeeffeefafac8c8fafac8c8ee00ee00ee00ee00c9c9c9c9c9c9c9c9eeee0404eeee0404c8c8c8c8c8c8c8c8fafafafafafafafa
  | 0, 2 => 0xaaaa8888aaaa888800ff00ff00ff00ff00000000ffffffffccccccccccccccccfffaffc8fffaffc8fa00c800fa00c800eeeeeeeeeeeeeeee1111111111111111
  | 0, 3 => 0xaaaaaaaaaaaaaaaaffffc8c8ffffc8c8ffffffffffffccccfbfbd9d9fbfbd9d90404262604042626ffffffcc00000000ffeeffee00000000c0c0c0c0c0c0c0c0
  | 0, 4 => 0xffffccccffffccccfafafafafa00fa0005050505050505050000333300003333f0f0f0f0f0f0f0f05555555555555555d9d9d9d9d9d9d9d9ffff0000ffff0000
  | 0, 5 => 0x3737000037370505040405050404fa00fa00fa00fa00f0f0f0f0f0f0f3f3ff00cc00ff00cc00f0f0f3f3f0f0f3f3fffffffffafac8c8f0f3f0f3f0f3f0f3
  | 0, 6 => 0xffffffccffffffccfac8fac8fac8fac8ffccffccffccffccfafafbfbfafafbfbffff1111ffff1111ffffcdcdffffcdcd00000000ffffffccffffffffff00ff00
  | 0, 7 => 0xfffaccc8fffaccc8ffffccccfafac8c8fffafffafffafffaaaaabbbbaaaabbbbffffffff00000033fafafafafafac8c8fffffffffafafafaf0f0f0f0f0fff0ff
  | 0, 8 => 0xff00cc33ff00cc33f0f0f0f3f0f0f0f3ffffffffeeeeeeeeffff0505ffff050533333333333333330000323200003232fffffefefffffefefafafac8fafafac8
  | 0, 9 => 0xffff0000ffff00555555444455554444fafafafafac8fac8afaaafaaafaaafaaf1f1f1f1f1f1f1f1ffff0055ffff00550005000500050005ffffffff00003333
  | 0, 10 => 0xaaaaaabbaaaaaabb0033003300330033aaaaaaaaaaaabbbbaaaaaaaaaaaa88880537053705370537ff00ff33ff00ff330000330000003300ffaacc88ffaacc88
  | 0, 11 => 0xfafafafafafffafff0f1f0f1f0f1f0f1f0f0f3f0f0f0f3f0ffff0101ffff0101ffff0000ffff0505aaaabbaaaaaabbaacc00cc00cc00cc00ffccffcc00000000
  | 0, 12 => 0xf3f3f3f3f3f3f3f300ff00cc00ff00ccf0f0f0f0f0f5f0f5fefefefefefefefe0000ff330000ff33f0f0f1f1f0f0f1f1ffffffff00110011cdcdcdcdcdcdcdcd
  | 0, 13 => 0x505050505ff05ffffff00ccffff00ccff05ff05ff05ff05050005000500050000000000ffeeffee04040404040404040000000000ff00ff0504050405040504
  | 0, 14 => 0x3232323232323232ffff0000ffff11110505050505000500ffffcc00ffffcc00aaaaaa88aaaaaa88aaeeaaeeaaeeaaeeffff0500ffff0500fffefffefffefffe
  | 0, 15 => 0xeeaaeeaaeeaaeeaa5555555555554444ffffccccffaacc88cdcccdcccdcccdccffffffffcccccccc0000000000003333ffffffff00fa00fa0000003300000033
  | 1, 0 => 0xccccffccccccffccffffffffc8c8c8c800000000ffccffccaeaeaeaeaeaeaeaeffff0011ffff00110101010101010101ffffffffff00cc00ff00ff00ff00cc00
  | 1, 1 => 0xff04ff04ff04ff04f0f0f0f0f1f1f1f1ffffffffffffffccf3f0f3f0f3f0f3f0ffffffffaaaaaaaafafbfafbfafbfafbfbfafbfafbfafbfaffff0404ffff0404
  | 1, 2 => 0xf3f2f3f2f3f2f3f2ffffccccff00cc00f0f0f0f0f0f3f0f3ffc8ffc8ffc8ffc8ffff0005ffff0005ff05ff0500000000feccfeccfeccfecc5555554455555544
  | 1, 3 => 0x3300330033003300aabbaabbaabbaabbffffffffffaaffaaffffffffffeeffee00fa00fa00fa00faffaaffaaffaaffaa0055005500550055ccccccccccffccff
  | 1, 4 => 0xffffffeeffffffee000033ff000033ff00cc00cc00cc00ccffaaeeaaffaaeeaa0000000000330033ff00ee00ff00ee00eeeeeeeeee00ee00ff11ff11ff11ff11
  | 1, 5 => 0xaaaaaaaaaaffaaffffffffff111111110000000011111111ffffffffffffeeee00ee00ee00ee00eeffffeeeeffffeeeeffffffff05050505ffffffffffccffcc
  | 1, 6 => 0xfefafefafefafefa000000000505050500001111000011110000000000550055fffffffffa00fa00fffffffffefefefebbaabbaabbaabbaa3322332233223322
  | 1, 7 => 0xfffffffffffafffa0011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x5040330201003
  | 4, 0, 0 => 0x2041c1040204111b41a040d11419040d114050418174020d10164040d101540204110f40201140640213121140204100f4020e0d0c405040906402040b06402040a094020807064
  | 4, 0, 1 => 0xd111615402110f16404110f15402041c114
  | 5, 0, 0 => 0x2902040d11502141f0f165022004112150208111624502042814175022704261150204112524504141f0f15504081124155052004091f502202307225022004211050220040b1f5020411140f5021e08111651d02040d115
  | 5, 0, 1 => 0x22001141f50204080a1453002040d115020408112f502040d11165022704112e50d141f16155022704110f502040d2d11502040d11105022a14171650213040d11502042c14175020d111416502042b0d115042a1417155
  | 5, 0, 2 => 0x40d111540237040d11527041125155022704361150235040d11502270434115021e0408105023304091050232041125502040d110c5000204110f402040d121150423141731502270d11165052023071f527040d11155
  | 5, 0, 3 => 0x2080d111650227043a11502040d112550204341124504080d111550204141f0f53902040d11502372b08115021312141f502040d14105020408110f50233041109500020d11164022711251650204381417527081116155
  | 5, 0, 4 => 0x27040810155020e040d1150227044011502200e0c09502040a14255023f0408115022028071f51a231417165023e04081151a040d141f502273d2d11502040d143c502270e080c50227040d1053b04231417505042314175
  | 5, 0, 5 => 0x20d1f43165022008071f50220091016502040d11245020446141754502040d11502040d110f50244041109502041f430f502320408115023d040d11502270810165020408114250002040d104022704102550241040d115
  | 5, 0, 6 => 0x21e0411255024723141f50204080d105
  | 6, 0, 0 => 0x220044d141f60227040811256020408141f42602270423113c6022004144c2560241040d141f60227044b111f60002201109165024a04231f43602202d141f496052023141f1664802042314176203d2d141f1563902270408116024404081114602270440141f6
  | 6, 0, 1 => 0x22004141f536022008141016602040d141f0f6025223141f51602440414091f6025004231f43602320408141f6022035091f166024f0423141f6270423144e1560220041410256023d040d141f60220352d091f6000204080d115440408141f1562004081410156
  | 6, 0, 2 => 0x2040d141f2460223143c16246020423145a246022035591f256042314172415620580436141f6022704231457602042b23174360423143c241560204231417566022723144e16602200438142260227042314556020423145424623141f1624156024408141f166
  | 6, 0, 3 => 0x21e04141f25605200408141f602200436141f60423111f24156022004261f4360220081109166020423174316602270446141f60220045e141f602270434143c60227045d141f602200411092560223141716246025c0408141f602270408143c6025b0408141f6
  | 6, 0, 4 => 0x4a0423141f156020423113c24602200465141f6022004281f436022064091f1660223141f166361d022314171660204081114246021e08141f1660223111f1624602270462141f661200423141f600022023071f502200408116060220045f141f61d02040d141f6
  | 6, 0, 5 => 0x2372b231f43600022704081050204141f2524605200423142260241270408116500423141f1560408141f24156200423141f6b602270e0408116024404141f6a6020423141769602272317431660227040d1f436022004141f68602206714221660223141716666
  | 6, 0, 6 => 0x20434143c24602045d141f2460213040d141f6022004141f6f64502270408116022004261114602042b0d141f6020408143c2462902040d141f6042b23141715602273d0408116026e0423142260208141f162460520231f4316602206d141f6c602270426141f6
  | 6, 0, 7 => 0x252042314176022704081124602372b231473602200814721660423141716156027104141f25602207004091f6022028591f5660227044b141f602200e041109627042a141f15604231422241560244041f4325602203528591f602270428141f630022b2314176
  | 6, 0, 8 => 0x22004141f7563002040d141f6020423147324602272a141f166022314221624602270423143c6020408141f2f60002200409105023704231743602040d141f166022704141f2e6027404141f256022704141f0f6022735230c1f602040d2d141f60227042c141f6
  | 6, 0, 9 => 0x22004114325600022317431650227081f431660227042a1417679200408141f60220141f6a166022b23141f78630022314171660002040d1f435022026141f166022004081177602760423141f602203d04110960227042a143c60227041f432560227040d11146
  | 6, 0, 10 => 0x22004361f43602204b141f166022004601f6a627231417161560220047c1f256022028141f1667b022004361f627040d141f15600021e040811520044b141f1561d022704081160220081143166022723145416605200423141f602042314177a6200428141f156
  | 6, 0, 11 => 0x2040d12141f6022067224316602201f4325166027d0423141f602270423734360244041114256022004091f56602272322431660233040814106201923141f1660204231417786372b23141f15620081f43161560227042a111f602270d141f16620041f4325156
  | 6, 0, 12 => 0x2378023141f6020423143c2460220047f142560002040d1114502372b231417602352b23141760204080d1f436022704111425602270423147e6022004381f436270423141f316000204141f0f5042a141f241562723111f1615600020408112450220040809106
  | 6, 0, 13 => 0x2023224316156022004091f82602270434141f6022008591f5660002042a1417502042a143c246023204141f2560233040811146371a2b23141f6205804141f25602270811141668102042314176022a141f1624602370423145464404141f251560227042b08116
  | 6, 0, 14 => 0x23523141716600040d141f1552023141f1685602203536591f60237040d141f62704141f25156022004148425602270436141f60235040d141f61a0423141f2460244141f2516602830423141f602042a141724602270408111063704231417156205808141f166
  | 6, 0, 15 => 0x862008141f166022004891f43600020d141f165028804141f25602270423871f630022704081160227141f25166200411142515602270408111660023141716155862004141f25602200436111462708141f1615602372b23111f60237231417166022704082d116
  | 6, 1, 0 => 0x220048c2243602203523071f60220041109106020408141f0f6200436141f1568b02500423146205823142216602270438141f60220235922566371a0423141760227042a142260220048a141f60204231417666022011142516602042a111f2462008111416156
  | 6, 1, 1 => 0x227231473166026e08141f166052004231f436022004281422602200411091663902040d141f60220042d1109620141f2516156000227040d11502372b08141f62723142216156022036141f1660220041160256020423144e2460204080d11146022023071f566
  | 6, 1, 2 => 0x2372b23142260227042314906200408141f85602270408110c602208f141f25602080d141f1660220048e141f68d020423141760227043a141f602040d141f25602270e230c1f602203d2d1f436020434141f2460204640d141f604080d141f1560220281f43166
  | 6, 1, 3 => 0x5203523591f6000227041125502930408141f605270423141f6022704080d116002704081115502372704081160227350408116209204141f25602042a1422246026e231422166022704234e436020423871f246024404081f43602200491091f620580428141f6
  | 6, 1, 4 => 0x233044b141f602200428141f60002270811165270423143c156022004110c0960296042314176200423142285686203d04141f602273d2d141f6330423141f1563b270423141f602200495141f6052023591f566000002040d11402200e080c1460220942d141f6
  | 6, 1, 5 => 0x1a2723141f166792008141f166022004971f43605200428141f602270408141060227231f1016686203504081f6022723143c1660227044b1f10602270423145a6023f0408141f6023323141f16602203d2d11146023e0408141f62704231f10156
  | 7, 0, 0 => 0x2042a141f24620042314221615700022723111f16600026e23141f1667b022035042322702200e230c141f70220042398141f7020423141f245170220040826141f702200414591f25702206d0408141f700270423111f1560002372b23141f6000220081f431661d02270423145470237270423111f7
  | 7, 0, 1 => 0x2200408141f9b70227350408141f702270423141f10702209a231f4316730022023142216739022004081f4378d02270423141f700024404141f2560020042322431568b0220231f4316700022004087f14602200408110c147209a04231f43157022035042322437022004231f43997000227040811146
  | 7, 0, 2 => 0x86200408141f6000002040d141f502200464081f4371d020423141f24702203504081114700022704141f2569d02270423141f7000004231417155022704080d141f700270408141f1560002370423141760237270408141f70002202322431669c02200423141f700023504231417600200423141f856
  | 7, 0, 3 => 0x227350423142270227960423141f702270423141f99720350408141f157022004081f439f7200423141f101573002200426141f7022004230c1f43700022008111416602200423149e1f700022004111425602200467141f16700000223141716500022708141f166022004081f43257002004081114156
  | 7, 0, 4 => 0x220a00423141f7002008141f1615602279a23141f1673902270408141f77b022004231f56702203508141f167022023141f10167002004141f25156022035082d141f70027042314221560002200436141f68b022723141f1670220044b141f107023727042314227279a0423141f15702203504141f257
  | 7, 0, 5 => 0x4802270423141f70220044b11141f702270408141f25702270423143c1f7200423141f9915702200423a1141f70227046408141f702042b23141f24739022004081114700022014091f166000220141f25166200e580423141f7022004231f435679d022023141f16700022723142216602440408141f257
  | 7, 0, 6 => 0x227a40423141f739022008141f16730020423141f247002023142216156020423141f1624739022004141f257209a23141f1615702203523142216702200423141fa37022704230c141f7022004081114257022704a223141f7000204080d141f60002200438141f62035042314221570220042322439f7
  | 7, 0, 7 => 0x2004230c141f157a8022023141f16702a7270423141f702203523591f56702206408141f16702200414091f2570227042b231f4377b8b2023141f16702270423141f56702200464141f257200408141f2515700020423141fa6602042311141f2470220040836141f7022004231422a5720046408141f157
  | 7, 0, 8 => 0x22067141f1660002270423143c602200423141fab7022004231f436970002330423141f602203d04081f43702270e0423111f702aa0423141f2471d8b270423141f702200814091f167397b200408141f720355823141f167270423141f24157a9022004141f257022008141f25167000002270408115
  | 7, 0, 9 => 0x5200423141f64502270423111f748020423141f247020423143c1f247200423141f5615702200428141f567022004671f4316702270423141724702200423141fad70220350428141f7022704231f431670220040860141f702270423143c24700022704231f106ac02270423141f7022723141f16247
  | 7, 0, 10 => 0x220940408141f702200e04081114702aa2704231f4371d022704231417702270423111f247022004231f43b070220042314af1f702202314721f1670241270408141f7022723141f166670002203d2d141f61d022723141f1678b02209a0423437000002200411095ae02200423141f7022023141f16567
  | 7, 0, 11 => 0xa802200408141f73002200438141f7300220231f4316702203d0408111470002270423144e6000423141f241560002440408141f602206d04141f25702370423141f24700022004081410602270423141f69702350423141f24702273d0408141f70002203504091f60220700408141f72004231f4316157
  | 7, 0, 12 => 0x8b02279a04231470002042314172460227500423141f702270408141f24720350423141f8570002203508591f600020423143c24602200423b11f4371d02270423111f7022023111f4316727042b23141f157000223141f162464502200408111473902203d04141f72035580408141f7022004141f256a7
  | 7, 0, 13 => 0x227048023141f702330423141f107b202200408141f7022008141f169b70227042b231417702203d082d141f702200408141f7777b022004141f25702203d0414091f700022004081109602203d04141f25702200408141f4973002272b23141f702200e04231f4371d02370423141f7203d0408141f157
  | 7, 0, 14 => 0x1d0204231417600021e0408141f61d02270408141f700020423111f246022008141f431670220350408091f702200408141f56720355804231422702372704231f437a80220042314227022004141f432577b022008141f1670227520423141f77b8b203504231f7270423141f1615702203d08141f167
  | 7, 0, 15 => 0x2270423141f7a70233042311141f7300227042314177000220671f4316602272311141f1670227042b23111f7022704231417167000227231f431660220350436141f702270423142224700022004671422600022035235922630022723141f1678b02200423149970002200464091f602209a0467141f7
  | 7, 1, 0 => 0x2200e3523591f702aa2723141f16702200423142256702270e0423141f77b022035231f16730022004081f4377b022023142216702200408141f827023727042314737022004081f4316702270423111f107aa270423141f157022004082d1f4370002270423174368b02209a231416700024a0423141f6
  | 7, 1, 1 => 0x227042b08141f7202311141f16157022008141f16a573002270423111f70020231f431615602270423141f7877b8b209a04231470220231f431656702270423111f1670002500423141f6022035231f4316702200423141fb4700020408141f2461d0227042314227022023142243167b302200408141f7
  | 7, 1, 2 => 0x8102270423141f7a902200408141f7029a0423141f24702270423141f51720580423141f5670237272b23141f702200408141f6973002200423224370227352b23141f7200e0423141f1570220046408091f702520423141f2470220042322431678b020423141f2470502200423141f70002042b2314176
  | 7, 1, 3 => 0x200e190423141f70002200426141f63002270408141f70227042a141f24700205823141f16637270423141f1570002042314171660002740408141f602270408141f16700022023591f56602200e23141f167000227042a141f6022004141f256c7000204231422246022704082d141f7022004081114107
  | 7, 1, 4 => 0x2273504231417745022023141f16702200423141f567000220040811436002723141f1615602372723141f16730022004081114702273523141f167000220048c1f4360000020423174350220040811141670227042b231422700022704081f436022023142216a57022004082d11147003002042314176
  | 7, 1, 5 => 0x2200408141fb6702200460141f2570220042d141f257371a270423141f7200408141f16157000220044b141f602270423141f6672004082d141f15700270423141715602270423141fb577b02203504081f702270423110c1f7022004081f437770237270423141770220042314226970002200428141f6
  | 7, 1, 6 => 0x2004081f4315600022723141716630022004141f25702279a04231f43730022704231422702200414091f1670520350423141f7000274042314226022004141f2516702203504081f4370220042d14091f7022704231422167000227040d141f602200438141f697022004b708141f7022023141f16ab7
  | 7, 1, 7 => 0x227350423111f700022004672243630022008141f167b902200408141f7000220041f432569d022004231f437203523141f1615702209a04671f437300220082d141f70002270423224360220049108141f705200423141f56702200423141fb87
  | 8, 0, 0 => 0x3002270423141f702200e9a0423141f8000002740423141f60002270423141f1670002200408141f437a83002200423141f8007b02200408141f70002200423141f6970002203d0408141f7000227042b23141f700022023141f16a570002200423111f4370000020423141f246300220042311141f80220042311141f1680030022004231f437
  | 8, 0, 1 => 0x22035042311141f80002203504231f4370002200423142243700200423141f161570002aa270423141f7300220350423141f802209a0423141f438007b02203504231f7007b02200423142277b02209a0423141f800022004237f141f7008b02209a042314702200423110c141f80000022004671f436000227042311141f70000022704231f436
  | 8, 0, 2 => 0x220350423141f56800022004082d141f7000002270423141760000022723141f1663002200423141f698004502200423141f70000270423141f156000237270423141f7000227350423141f7a80220350423141f80002200e0423141f70002202311141f16700000220231f431660030022023141f1670020042311141f15700002004231f43156
  | 8, 0, 3 => 0x2209a04231f437003002200423142273002209a0423141f800022004231422167008b022004231f4379d02209a0423141f8000002270423111f6000220040814591f78b02200423141f16800002023141f161560002203523141f1670000022004081f436003002200408141f70020350423141f15700022004231f439f70002200408141f167
  | 8, 0, 4 => 0x22004141f256009d02200423141f7000002270423142260000200408141f1560002279a0423141f702200423141f43168000220350408141f70002200423141f1077b02200423141f168008b02270423141f702200e042311141f80000022004081114600000002042314175000002270408141f60002200423145922700000220042322436
  | 8, 0, 5 => 0x2200e350423141f8000220046408141f7007b8b200423141f7000002202314221660002209a23141f167003902200408141f700002004231422156008b022023141f16700209a0423141f157000220350423142270002200423141f9970220359a0423141f88b0220350423141f80000022008141f166450220042311141f8000002200414091f6
  | 8, 0, 6 => 0x22004231f431679d3002200423141f80220042311141f108001d02270423141f700022023141f431670002200423141f567007b022023141f1670002270423141f247000002200467141f6000002203523591f6000220040814091f7002035580423141f70002200408141f25700a802200423141f7
  | 9, 0, 0 => 0x22023141f16600200423141f1560220350423141f70002270423141f60220042314591f70220042311141f700022004231f4363002200423141f702200423141f16702200423141f4377b02200423141f700022004231422602209a0423141f78b02200423141f70002200408141f6
  | 10, 0, 0 => 0x2200423141f6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x28c821c2490702042b7208029a4000810fffff00249000204000003fc413ffc50afffff00ee9000eb53ffffc0000000000000000e0112f8e14a7ffffc73bec1c3af5
  | 0, 1 => 0x1f016fff14affffffffffffffffffffffe0fe9000eb5000000700039f8408d737d03ca4001cb1bff20873bec1c0831d737d00ca0000cb13fffff83fa7e3bfdc
  | 0, 2 => 0xaded700a69000a953ffffc03bec003af500000ffffffffffff5cdf4732c81c32e5ffffffffedfffff780000380400000000fffff1cefbe7efbf4000038c410604102
  | 0, 3 => 0xaded700a69e0eb973fffffffffc003ad4ffffffffff070ebd7fffff8ffb4607bd6000001c012e7e10a7ffffc00000000000fffff00000000000348da003200003280
  | 0, 4 => 0xffffffffff070ebd7fffff80403e38508000001f016071008c0000000003e3c50afa3e8e0fc0f80fe01484a3fd6587c51a3d737de3da4181cf1bff20bffffc000810
  | 0, 5 => 0xfff14ac000007c0581c002100000e0100f8e1423e8fa383f03e3ff8a00000ff1040700003e8fa383f03e3ff8afffffe0fe9000eb53ebfab83f27e03f90
  | 0, 6 => 0xfffffffffffffffff5cdf783683e3b7ccd737dffdb6fffdfbffffff83fa7e3ffdeffc82fffff181244bfffffffffc1c7af700000ffffffffffffffffffc413ffc50a
  | 0, 7 => 0xffffffffed070eb53fffff83fa4003ad4ffffffffedfffff7ab7b5c029a7e3ef5efffff000000000003fffff83fa4003ad4fffffe0fe9f8eff73e8fa383fefe03ff5
  | 0, 8 => 0xff1040700003e8fa383f03e03f80fffff1cefbe7efbf7ff20bffffc1c483328c82e334df8f34680000000003e38508ffffffffffffefff7fffff83fa7e3bfdc
  | 0, 9 => 0xffc82fffff00062c5484a3fd6581c10a1fffffe0da0f8edf32b7b5c7e9b79fee5efa3e8e3fc4f81fe0bff6abffffc0018b100000000120000087ffffc00003e3c50a
  | 0, 10 => 0xaded700a69e0eb970a320800924000810aded700a69f8fbd7ab7b5c029a4002a5428c821f25f07120cc00003fc413ffc50a0000000000f8f142ab7b5ffedb41c2a54
  | 0, 11 => 0xfffffe0ffbf8efff7e8fa383f03e03f80fa3e8e0fc0f8ffe2bff20bffffc004812ffc82fffff07120ceb7b5c029a7e3ef5e000001c00007000035cdf400000000000
  | 0, 12 => 0xfafeae3fcdf8ffe6bffffc03bec003af5fa3e8e0fd2f80fe87ffffff3fefffbffd0000000000fff142be8fa383f03e07f82fffff0000000000035cdf47f2d81c72e7
  | 0, 13 => 0x1feff071ebdffffffffffc003af500000ff116fff14ac000007c0101c400200000fffffffffffc00000700481c00210000000efb000ebd4000007c0581c4023
  | 0, 14 => 0x28c82e0349f8e3463ff20bffffc604912000001f004071000bff20bffffc1c0810aded700a69e0eb973ffffc03bef83befdffc82fffff071204bffffffffffffffff
  | 0, 15 => 0xaded71ca69e7eb971484a3fd6581c10a1fffffffb6d070a9535cdf47f2d81c72e7fffff1ccb2070cb940000000003e3c50afffff00ee9000eb500000000000000000
  | 1, 0 => 0xd737d1ccb2fffdfbfffffc032800032c400000ffdb6fffdfbeb7b5c729ef9fae7dffc82fffff0002040000000c010004002fffffff104070000000003fc4101c0000
  | 1, 1 => 0xff116fff14afe8fa38ff13e07f82fffffffffffffffffe8fa38ff13e3ff8afffff00a69e0eb973fffff83fa7e3bfdcfffffe3fedf8fff7bff20bffffc1c0831
  | 1, 2 => 0xfafeae3fcdf8ffe6bffffffc4101c0000fa3e8e0fc9f80fe435cdf7ff693fff7ceffc82fffff00020c40000000000000000d737dfcdb2ffedfb5484a3fd6587c51a3
  | 1, 3 => 0xe3104f8f142ab7b5c029a783ae5cfffffffb6dfffbd7bfffffffffffffffffffff00ee9000eb52b7b5ffedb7ffef5e521280049200042875cdf473bec1c3af5
  | 1, 4 => 0xffffffffffffffffc00df400003e3f7efd737d00cb2000cb96b7b5ffedb79fae5c0000000249000204000003fc4139f8408fffff1c000e7e102000003fc413ffc50a
  | 1, 5 => 0xaded700efbe0efbf7fffff8c41060410200000e3104181040bffffffffff9fbefdfffff00efb000ebd7ffffffffff9fbefdfffff1f016071008ffffffff6dbfff7ef
  | 1, 6 => 0xffffffcfe9ffeff70000007c0581c40230000000000181040800000012480010a1fffffe0100f8e1423ffffff3fefffbffdaded7e3b6df8fbd78a320b8cd37e3cd1a
  | 1, 7 => 0xffffffffedfffff780000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdc7f35cde72f2ff7e92000968a1010000fffff921d79493eff92c43ff8a3fff040e4b106de286b6c103ffffe48042524020e7f1cede3ffbec18f9ec71f78e1bdb060
  | 0, 1 => 0x34ef120179493eff9ef7fff8e3fffe7cfcb10edfe86b6c10392c41f78a3bfb040c47104ec272b3c10f9e031f78e1110020c43104cc202b2c103f2fcfb7fa3efbfdc
  | 0, 2 => 0xa4a1025a2861681006d3bc0075c000fbf000006dfef6b6ff7f1cc71730c0bcb060fcb10fffe8fffc10392c43b78a1adb040e7bdf7de38efef9f0610820871c404183
  | 0, 3 => 0xa4ad325a28e1eb973ffc43ffffdadb040fffffffffffffc183f3cc3bffbdedf1c3030cf1001084838f3ffc7248042524020e7bdf92010949008300c0123000a83000
  | 0, 4 => 0xfff1cfffff6f6c183f2fcfb78a3efb0400340c12017041008c0038c00002424f9ff83e0e8fc0fa0fe016d4b36975c7851a3dc730cede73b3c70fff003ffffd010000
  | 0, 5 => 0xef000009493efc0d0304805c100020e4b10ede28fbec103e0f83a3f03e83f9fe4b10ffe286f6c103e0f8fa3f03ea7f9ffffffffff8fffc183e1f8fa3f1fe83f9f
  | 0, 6 => 0xfff1cffffffffc18392c43b78a3efb040e7b1cffe38fffc183f2fcfb7fa3efffdfffc20fffff505060fffc73ffffdbdf063000006dfef6b6c103fffffff8e3fff060
  | 0, 7 => 0xfcb10fffe86f6c103ffc73fffe1bdb060fcbf3fffe8fffff7292bcc968a3c7efdffffff920109493efff2fcfb7fa3efb040fffffffff8ffffff3e0f83a3f1fe83f9f
  | 0, 8 => 0xe4bf3ffe286f6ff7fe0f8fa3f03e83f9ffffffffe38ffff9f3ff033ffffd11402338ce3a33cfd0d3e7c0038c00002420f9cffffffffffffefff3f2c43b7fa3efb040
  | 0, 9 => 0xffc00fffff404060d6d4336975c381020fcbf3ede28fbec10292b4cde8a397ee5cf87e0eafc7fa1fe0fff0b3ffffd0101a30340c00017000008fffffe48042524fbf
  | 0, 10 => 0xa4af325a28e1ebf7c6138c0071c000f9fa4ad325a28e1ebf7e92b4c968a387a0401b4ef121d70413eff92fcfff8a3ffffdf0000000000909000392c43ff8a1bdb040
  | 0, 11 => 0xfcbf3edfeffbeff7fe1f83a3f1fe83f83f83e0e8fc0fa9fe03ff003ffffd014003ffc00fffff404000e92b4c968a3c7ee5cc43105cc202f2c1039ec7248042524020
  | 0, 12 => 0xf8fe3ebfcffadfe7c6d0300075c000020f83e0e8fc7fa0fe0ffeffff7fe3ffbffc003f300000bfbff7fe0f83a3f03e87f83fffff921d7949068f1dc717b0dcbcf063
  | 0, 13 => 0x340c121d70413effff033ffffd010020e7f1cffe3ffffc18c0000048000104000000006de286b6f9700c0304004010002000000001c70003e7c0c03048040104020
  | 0, 14 => 0x388e3a13c8d0c3e73ff003ffffd0101830340c120100410083ffc43ffffdbdb040a4a1025a28e1e81029eb7c968e387ae7cffc00fffff4450003feffffffe3fffffc
  | 0, 15 => 0xe4bd37de28efef9716d4b36975c785020fff1cffe386f6c1831cc717b0c0bcf060fffffdec30bfbc1800000000000000f9ffffff921d09493ef00038c00000000f9f
  | 1, 0 => 0xc731c5cc30bfbc183fffff7b0c2fef060000006de286b6c1029eb7cd68e397ae7cffc20fffff404060c010000801c004003fffffffe38fffc18392c43ff8a3fff040
  | 1, 1 => 0xe7b1cffe38fffc183e0f83a3f1fe83f83fffffffffffffc183e2f83aff23eb7f80fffffb7a38f5fb9f3f3fcfb7fbfefbfdffcbf3effe8fbfff73ff033ffffd110020
  | 1, 2 => 0xf8be3ebfc8fadfe73ffc73ff8e1bdb060f83e0e8fc7fa0fe7f92c43ff8a3fff040ffc0cfffff404008f9fc7248042524020e7b1cfde38ffec1816d4336975c785020
  | 1, 3 => 0x20800a3208d0d0002f3bcc96fbf87afdffffffffe38ffff9f3fffffff8e3fffe7c180e3001c00003e7392f4fff8a3fffe5c1b42c001d7000068f1cc71737dcbcbfff
  | 1, 4 => 0xfffdffffffffff9f0003bc00002424fbf0300c00010000008392f4fff8a3bfbe5c00000001c70003e7f92c43ff8a3bfb040e7bdf7de38efec183f3cc3fffbffff1c3
  | 1, 5 => 0xa4ad325befe1ebf7fffffe4875e5241a300000001c7000060ffffffffffffffe7c030cf0001000038f3fff7ffffffbfbe7cfffff92017949008ffffffff8e3fff060
  | 1, 6 => 0xfcbf3fdfe8ffeff70000000001c0000030002000000101060c000000071c000183fffffffe38fffc183ffffffffe3fffffca4ad3a7a28f1fb9708230e8c823434e1c
  | 1, 7 => 0xfffffffff8ffffff0610800071c000183
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 66 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 66 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 186 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 186 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 186 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 186 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 34
  | 5 => 327
  | 6 => 1473
  | 7 => 2159
  | 8 => 700
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf0c1ffbeeda1ac09e990ebf1d9af0a37d6c70380d512729fd3925594ccfd79caca1e31afc9c436afc4f9f536c402fcd0bff2465cbebc02dfbbfedbf0b915c013b7eec1c8a4714876a10da8349c6dc3e2896a409a88cf1cff7d7777a17616e70972d2baeb63d8ea40517b297740777eb23c9c487123783d0420a262d31a99beda0ed92cdc0278f276
  | 5, 0 => 0x2e0a4a8a2de5c2172cc2388f2be41cdf2b8a1d562b01d24f299a67a1293b949528fc06352888c916270f5702243541dc239a1e4123396bd023224644219cb2bb2196e30d217db4a420e224bd1fce7b721f4f8cf31c902cf91c3692ba1c29ed4e1b35e73c1afe35921a7db8841a542c0d1a4d7c391a3247ce1994842919722d6217eb4d5e17d74fb9179a955015d9f9191530d8e815298da0147047b012fab0fe12e467f212a7a02012661a2a1106dcf8105a948b0f8c02d60f392ecc0d9dbc2d0d3ad5730a7b2d3e0a359f5f0950f69609450a9d08cec5ab084f26b1050002c0043628bd038cba38034c3247011c09700101dfb500de1e59006fd4e1001b6c0a
  | 5, 1 => 0x598704215967622957fa359457ee4b20576ac41f55fbd52d54f56cff540c461453f6027753e0c15553cac931533cbc875337f6f351f1919b5153e554512e0f8d505d746c4fa535eb4d607a124d1469d64c891ae94bfc10414bf27de34b9f5fbb4b3937f34afb857d4a423f8d4a1f42b0492a8af94784c9d9472384ce470972ce466cbc0d459bbb2b43de321941cac2a6416e1a5940e4ba8d40a9de9a40777eb2400e48c03fabf3283f5502d03f3c49b83de664433d9836973c0bf83a3bd055aa3a39b17e3a0f633e390bbd58390b641c383793783738c524358be41634fcef2034fa8b413420cc34336c4b44308c3d33308b6e082fd83b432f9d64c32e2042ae
  | 5, 2 => 0x94202d05930deb18912ed12190eb42ec8ffbed4c8f021a428e4f89068e13c3c28dc7cf018d0dd05d8cd21c848c3d52b38b8d01008b3823008a580969890d92b388aaddd088a0581986513eb0833165fe81fd673d811ad5318097377d8082b3387e2718977ce07e4d7c5315b17bdcb4487b6ecb437b2985eb7afc82677a2fb16479736a427893b2e975d4872574d9c04c73ec16a571ce4b3f6e1194cf6e0654956b902c33696b056968a29fcd689d9f1c67c87b0c6764803267552d766731b46c667295976642e6eb659393a764f50c0664e932f164d33acd63763e2962091bd960cb8881601dd90d601aa2b45fc4f6785ecdfe125b1454e15a59e73059cf8953
  | 5, 3 => 0xc93efbc0c84afebfc770075fc6d9f499c5fa0366c5a44e88c5411699c52702f4c490bf44c34a184bc0d5c6edbe433e46bd00fe26bc973b76bbfec185bbf47a0eba71844cb83cef74b74ba37bb695ad7bb5c80ae1b4e95affb40edaa7b3d60546b33618a3b329358db25d1a83b23f0556b1717102b00fd175af960113ae109689adc4864dac6eaed8ac5cca93ac53b68eac1b4860abd5880bab52c319aa9cd16aa9a42e1ea64331dfa4c931e2a3b01136a22682d7a1af88b8a19a4796a13028cba0df5305a024fded9f36a4059ed0409d9b30bd019a536ba699ac0424994ce1b198bcb5d698b50bbe98928c8296b370b896724fb196530d9a9579dccc95186f99
  | 5, 4 => 0xf99849ecf942a8f9f911fda8f803f7c5f74a191df7032a11f6e3e674f5756895f4d09f45f42d1234f40464bdf3f45a2ff1aebef8f18b89b8f0fa8618f08249d6f023c708efa7d956ef469489ef201ba2edd7a78dedbdecd4edbdc69ded4dc7c5ece5935febe83f77ebd6499feb3a171eeb0825e0eacdf2cae990ebf1e94e8c0de852f87be80cf1e7e8080996e5be17fbe46cf6f9e38b3bcae31dccf6e2a93d1fe13637a8e066bc6de050c449decb1631deada726dd021c79dc19727adb9d29e7db427ff4da9f92e8d9bfdb3bd93cde2ad87878fbd86337d9d84d3fb5d7818095d684a39cd62caf90cffd6863cf7dfc01cd7e147acc9443d8cb4a9154c9c4f493
  | 5, 5 => 0xffb6c1bffe8f9598fdd20e51fc1a5d01fbd998c9fa64386af9d35500
  | 6, 0 => 0xa5204380a46b7790a35ef680a35101c0a295acf0a0a94c909cd128209a834100955d5d109449fc60915f6e9090cd5f4090367d708e615eb08cdcdd708c77479089f82f40877e700085db157084f26b10838a80b082ba75e0822e6db0814fe3108116de307dfceaa07b7f68807783008076383fb0737ed1e06e9b711066c8b95064f821b062391e405e232d105dad58405636ce90548e6a10547c1fc04e4340b04c8cf8a04a8fbe60459384d043782d203fc09d703f0424803b34bc003a9915e03a3a127038f67bb032131ee02318b8801d8cbc60156fab7013d96d9012d49c30128f43e012573e5010de82d00ca49430087d54500827478002822ca00141016
  | 6, 1 => 0x135761e812c493e012c0bd7b129ed2e5124a458512442677121ec3fc1219e89f1216ea1b11ee3ca411e7018411e67d8111d8137c115b87f81147bea01135fcf011075a0610e6bbde103c2c9f10266b6f10091f1b100239a30fb579f60fb28dd10f7e7c3d0f67088f0f49a2f20f3865a50efd143c0eebc06c0ee45dff0eb8d1450e6c21bd0e5dec350e0d9eef0df97f4a0dee402b0dc59d9b0d98e8ef0d91b13d0d886ddf0d8687440d7bf7b10d4708a70d3048b00d29d7000d26c4fc0ce9dce40c87c0740c591d8a0c0c916a0c0b9cc50beb50920bb7f2590ba79e840b0871860af186640ad7e80c0aba204c0aad1a210a7968df0a76b0f00a718d010a644637
  | 6, 2 => 0x1f4f8cf31f220e851f1071b51f0d2d0f1f0c8edd1ec7f6401e88fa081e41220a1e3da3361d98e2a11d94347a1d5903701cdbcbe31cc4da031cb8e07c1c9250571c81c1361c51bcfe1c2febfb1b70c0e61b2571441ae97aa41aac0c6d1a97ec0a1a4dca191a1d6d331a0c534a196e064f194b43341867de21184550de184336ca17ed9e7717e690e0179058ea176e13de176c4021173fcca6173aac76170b3dfd16c7ae4516aa9c58165c8824165a93c9165701d01636c93816285e631622e8f215edcfac159ab5d8157f8bc9152d5b9415298da014ed01f814cf24c014bcb53c148ecbc3148b30d2147943a0144e386a14100e5913dcd6e51396e8cc13685b1a
  | 6, 3 => 0x2a08aaa129f66aac29c305bf29b322d1298bee032974afef297169f529433bbc29420fc9292d439828fdc77628cc41fd28741894286b19202843e83b28313604282a191f2767234a275a6bb7272567d4271e1eb82709a66726c2811a2682ec2a2668afb3266440aa2612ae0125d816d2258ac467257be6d0252fd65e251985b0251915d124bef27824ad3ecd2479a936243386332402d8e523cd253623a8da7f2396488f236b4ffe2331f062231b3614231005fb22bc3e9b22b5ed32229c9509223cdded2176921f213fea0121360a2e20e7902b20d3bc8a20799e00202cb2ed20235ef420061bfa1ff2102c1fd528dc1fcf02201fc65a7d1f9bb3c91f56e723
  | 6, 4 => 0x34702ab833a13f113390af53338a0961333c76583306099c32fc7e7c32c92cf732c1257a329f8c583263110b321e9da6321d8f8c3207a84f31da5a2631bcd4b0319839cb3174ee8930e807a030e488e530dc1f5c30dc142730d14c4130c21d2830a2ed8930917807308339e83061c2a6304455012fde63082f16dd022f0d2afb2ef7e9d92eed70f12ee3f11e2ee14c192eb311a52e998f702e8198412e3b324c2dfe11c22dd139c52dc298c72dabc3c02d526a162d2f14ad2d1c9a652cfa612d2cc9ab842c63b74c2c45e7eb2c2de2e02c26c0df2c2031b22bfa4c452b8684cd2b6ed4922ac5a8632ab5c0202a99fc682a3635652a243ffc2a1b19122a17bf90
  | 6, 5 => 0x407c84f44064dfc4404baeaf400e48c03fff77f53ffc3e0b3ff7364d3ff3ef1d3fd723e03fa469c13eb5bbdb3e9595b03e7b12783e51e7e43e22af993de0be6f3dd719173d949e263d66e1b53d5bf9b43bf6b2033bcc4b8e3b8439493b3d39543b24a4853ad9d0523aa310ec3a7d218b3a3931883a06514539f7ae4b39ec9a3e39d7056739d6b1e639cd6e273974084e3956271938f66e6138e80d7938cf7b2538ce83ba38c1f20038938049387061ad38571015384a469a37efc1d137c5c517379a7acf377e5c103771214f36ad56bc364f14323646764735dd39db35da0d0c35c212ae35846d373576ec6e357562c13563239334ff4fa434b0c9a33492bb6f
  | 6, 6 => 0x4c0a1a954bf27de34bd4a2b34b69ac824b40c3574afb857d4ae3ef4f4ad2b1e74ac1eb5a4a4adf6b49f837f949869523494735504940913c492606d448ebaa3648af6dc44893f8ca4818e055480951af4802432547f5c41a47d7f76347d3cd3147b3d88347a7ee55477387a6474fc30546cb29e646a3d4664673f86445f3083745b4b0af459270974567d2ac4563556a4556f79c454aa3d8454834ec4503f0ff4503762e44e56a4c44e12cf744423dbd443af6bb4429753e4418a12f43cfd02243bb1fb443436db3431b2c414283b1dc4205e9b541e57dd64183108f4169655241677800415764944153ace74148c71541204cd840fba89340f8196240db6d81
  | 6, 7 => 0x5778ba0c574be8875738c8965725df7b57180b2f56f53c0356a0c5bf5697d1de5629f485561754c255e32f6355c4f6d855be970055b7ac0b55719a6d5528fcfb552376a754fb8b7e5461d2e4540d648953f6027753e0c15553cac93153bc04c25391b86c538f09955368863552f3a08a52e773e352dd190c52dc833052a94d6952a34a4e526e4ac9520aa41b51e88e5051e7a34b51ba264a5142bba1513d3bd65116ba5c510d68e350b2f258504cc8575008f0974f8ead814f368e2d4f172ecf4ee790644eceae7a4e8b36754ddfaacf4dc3376a4db835434d95f0bb4d6e15d94d5d3fd24d46cd3c4d1ff2134d1ba5fd4d02bb824cce1ae64c9c206a4c76e5f8
  | 6, 8 => 0x64748b00640a84c863986b7563929bc763859312635a37d363461e0d63447c426329fb8862efb12262ba08316287eef761f1285961da81d360cf6b3860abd14960637a2a605f9847600ee3565fe9c7be5fa4174a5f3c4d2a5e788f4a5df820a75dea9a3c5d3edab75d3b956f5d319ff65d23ae095d07d0b75cd729fd5ccd4fab5cca7e685cc3f5f85ca8f6a45ca3fff25c64cb105c5a24ad5c4934f35bce51b95b820e7e5b4299795a8aa49c5a7528565a3eef8459cb851359ba2d9159af9b02593713da59362a3b58e5e1f358d16ea458c1f7c758a3698a58a0833c589aecdf58916e4d5869dd92582389655801c13c57f93b2557ea655657cbff6857b60744
  | 6, 9 => 0x6f8e91ff6f2000586eeef9706eca051e6e99c6166e6cca976e5197ba6e474c536dde3d526ddce5356dc6fe336db79b2a6d553a0a6d4e0d186d345f4e6d1b04d16cad2c756c15eb1f6c01328d6bdf4b4a6bdd55076b96205b6b5d8c616b4619c76b31f2bd6b2d801c6b21a9786af335b66ac93f836ac869a56ac41e056ab271816a8cb2b46a72f2d06a6a55866a1d90d969c1c82c69bdc53d69904ec9698937a268ef6d7d68b5176d68a7e3c668933358684124c66829d09f681876d468091a97679ded9e679d4f6c678b0d6b677c8f43674c2a2b66ce2c8a66cb750365d496fb65ad08be65ace16165a4baf96590e8646535248a64fd10c264f952e764c8b95a
  | 6, 10 => 0x79f1195c79c987037973c2e2796887ab794ca21f793e047678e4d34078d3a317788de5437855a9b9783068437811b7587782398a772384ec771d00737716bb7177091f4576fcc1fd76f643fb76e6c9d976d0506e769bd14476687f9c76479fca760cee1f7575c011756a942a753f237d7537e3e27508840674bff6b474b5b7a8747725a77470bc137468533a746125ee74375f0d7408bcc473fc796073f0be3f73e8949c73e5ad14739570f272d17560729e117d7276e6f072577a4472503128724ed9e57221156d71ff487371ed94c871ca993c7129c2c670f69c6270f4de9f70e8de0d70d0c1257065cd797006df626fff83ff6fec1dfd6fb4e2876f962011
  | 6, 11 => 0x82d30ad882b8d5e58287948b828199f982617bcf825abf028239efe581ea047c81d772b981d2fa2581c118b3819ba22a818607d8815f2d8a81522412815026b3814e01f7814a3594814413e080c1283c80b4da5b80b1f2ad80af7f6380920d57809169d7808545538033ecd780153bec7ff2f3c07fdde3b27fbee1157facd5a97f4ee0587f4a31687f1938727ea18de17e75bfb37e70de987e32a4137e07b0f47de371787dc2ae927d426cce7d1f45f17cd889d67cc813d07cb1701a7c2b5d0f7bff9f997bf42f987bf01ed37bdd82ac7bc00dbd7b958da57b72b0647b6d2d5e7b3832d67acd89aa7a98c0657a840ff77a525e797a4ea8d87a1b4ac279f96238
  | 6, 12 => 0x8c5455898c0b847c8bffa0348be2e6fb8bddcc438ba4b2d38b8551708b56e09b8b4e24678b396a198b2319798ae267d88ad67c318ac9ef528ab531508a72da988a68fc088a5ce2748a2dd3bf89e5e36d89d1668b89cbfcf5899f26be8994e96f8934036e88db829f88c4acd08888c9e788876309885a95c98818c9078806957187ec4b9987602194871d611686f1364486e5552c868a84e88682f25f865f32f4865ea74f865e63f38629e7ee861f7e8b85e01f1285c5065d85b378e4851dd98984e723c984ced8558486b3198468acc584183e2583fa1d7183f64db283e077ff83d4997383d456808373aa1f8369d31383608e8c834a9fd3833bb76a831f1b14
  | 6, 13 => 0x9926ed2d98447c6a9841ba06980388b197e7c1fa97e19414978e6c9e97724287976f11d996e098e796db147996bc98b096b370b8962e2f289609965396053d6d95f0e92595dc7a0f95d1b58995cb05b595c388df9507a68794c15ca794ad56fa94a6bbda948420e2943a25d893d9543793aab2b093963fee9394826193936eab936a0d2692da00c5926a302591fe80d791e9680191d86f8f90fcf3f490faf13690f9298090d4b28290bf34ea904c36589000041d8fff1a7e8fcbc1e68f4392098f42399d8f346e288e953daa8e783a7a8df7bd6c8de3a3a68de0fb728dcd77248dc781218db5c44c8db3c0148d0e89118d0783248ceaa85d8cc1273d8c81d2a4
  | 6, 14 => 0xa3869a6ba3548f93a34da95da3271047a2e2833ca2872fe3a24b1faca226acaaa19a4796a1844f72a15a390ca1045cc5a0f872eaa0f0a970a0c3b5ffa0c312059fdd5d009fb7a80c9faa67f49f9be00f9f9b8efd9f04223e9e746b8d9e58b85f9e57bb7a9e41c3569e1ee3bd9e151a209dfe4a959df46db99d579dd89d146c899cf0556e9cc584439c9d873e9c97444b9c86a0589c6dab3c9c5dc9519c59d8a79c559fea9c087d629bc6915f9ba91f9b9ba597429b99c4829b96f33f9b9327779b4a24c99b256ec29b1e78ce9b16c6139adefea89ad65b2d9acddc139abdcc269a9eaecb9a479b189a0a8edc99f5daa499ef1dd799c68c2f999087d7995a96da
  | 6, 15 => 0xb0a4fa5bb099c290b092519eb07cd920b060f908afee5266afa21ff3aef48215aeebf25cae8ae023ae53d53aae1f5e05adf80a76adf20eefadc5b240adafba1cad9b1908ad8be4edad70d8e4ad6e61b2ad4581c1acfdd836ac886de1ac745595ac540c72ac3960edab932827ab581427ab4015eaab33a3ceaad6926caad36a0caad10d41aabbf46baa9957d6aa79f4fcaa6afd03aa627ce5aa2e6ff2aa10f2d5aa109c37a9773285a95411f4a945bf7aa8b5e713a884881ba83062dca82bb8c1a7e045c2a7b0e629a7185b24a6fc3cf2a6a76c38a693aedda626eb7ca60afd36a4bac20fa4a10bd2a484e94da4712fd0a42698a2a406421ba3a91bd6a38fa393
  | 6, 16 => 0xbac60d17bac0a46fba9d89b6ba39a235ba07a6b3ba04a7adb915c013b8f718b6b8d5a8c9b89a7f6cb88aac22b882c5c4b857afc2b853d187b84037b9b834fc82b7e4f517b75a5a1ab73f049db736cbb6b72aadcab6ed774ab680fb90b659a878b621b6e4b617d09bb5faab07b5c936d4b5b35a86b5b33eb0b5abfea4b59c67f6b571e646b53c49b0b52bdd6fb4dd53ccb4c2a8cbb46cab82b43ce581b4351023b3d1d4b5b3b67547b3adf19eb397905ab37a605db3439a7eb32eea10b2d6eea0b2bd1fdbb2b64ea0b29ee532b25e7de8b2457c5fb2361da1b22eb7edb21a7613b2147769b2003efab1a9feb9b17a1e6bb14bc398b141150cb13f253bb0e39820
  | 6, 17 => 0xc44b4a92c42cf740c3d77954c39189dfc387bc29c36be440c35e40b8c32bd9c5c3179d11c2f8ccc2c2d89596c2d474bfc2cc715fc2caec3dc2a10e4ac296c030c290bd86c27e6bf2c2778dbfc1ec09bcc1b5ffa1c1622896c0f6c402c0da7efac0920075c08e6ebec08e30b6c088588dc078f43bc068d010c05b99acc016aa6bc0057460bffcf3b1bfb77815bf80a1adbf659826befea0cebefce834bec68dd1be4ece6bbe1b552fbe0ed5d4bdebf4c0bde9df76bd965feabd51bb6cbd2fe9a5bd2ada2fbd1530febcf9a929bce7bdbebcba1884bcb5ee88bca87fb1bc54949cbc2035c7bc089696bbcccc6ebb7de4f1bb6f543ebb2c8faabae137e7bac8f667
  | 6, 18 => 0xd125c1b8d114979bd1130d74d0e414add09a93b8d03eae76cfdf196fcf3f8e19cf289d6ccf2864e9ce8d2592ce7b56d8ce772967ce512d84ce20d3cacdf9a95ccdbb4b9dccfd2f39ccc43243ccbc76cbcc823923cc75070bcc5e467acc5c0316cc4ecf26cc1f76e8cbdafde8cb689b45cb4ad41ccafeff20cad7f953cab3d7e1ca015900c9a2f108c9910d29c973b6ccc95f3287c92d5e8fc9111307c8e76677c891f352c87d42f7c86f71e7c838ce16c7e0d270c7cef2d8c7bafca9c770075fc76d08f5c75ff353c75974f2c6b6c16fc62ccc73c5fd5e6bc5ac9506c59696d3c56b9683c5342b32c4ff3923c4c0bb44c4b740bec4a81475c4a6ab89c47eb48f
  | 6, 19 => 0xdc17a404dbbb29aedb53152fdb427ff4db3dac3ddb2c04c2db2b583bdb125288daead60ddacf325eda841248da7ece5dda2d10dfda02ec33d9f0008ad9e0a6c1d97b6c7fd973e9e3d91066dcd90d23c7d8b16585d8944a8fd88addabd8752833d86337d9d84d3fb5d83ec926d7a83841d770ad45d75fff6fd74d6721d74bd6ead71772ecd70b8180d6e6ece7d6dccbecd69b56ecd6855ec8d660e6bdd5e80059d5bed031d5abb41ad5902d47d521a8a2d504b2c0d5019a5fd4eeba9cd4e26c1cd4c3ec59d4bc6a48d4a0dab6d49be643d47f8562d46eaf2bd421dd10d34f909bd341a486d2d84655d29cb039d2609068d1f7a606d1bfdd2dd16fb7c8d159f698
  | 6, 20 => 0xe6f82d98e6d595dfe6c4ea9ce6be4f90e696b29fe659e571e5dc5f96e56ef466e547f2dfe4f36053e46ee387e434c250e434a85ae38e266fe2d2b6f2e2c9b3a7e26dcdebe24836b6e23acc48e221046ae2125790e1f754dde1f3851ee1ccd500e1776e77e0b558c8e07d6e60e07a9a3ee066bc6de050c449e023b666e00ecc10dfd2f932dfbf4f55df631424df4f5b7edf3a5559df2f8ce9df1c4d41df0a311bdf0422f5ded30812de7bcefede6d9e63de6acd45de640769de632978ddcf6268ddc5db80ddbea188ddb1a118dd9ac203dd71a4dadd6c667add580b4fdd446e4bdd3c7625dd252d36dcefdbbfdcd7c593dcd54b22dca5d980dc4f2460dc21e8ae
  | 6, 21 => 0xf54d7067f4e50e66f4d2538df4bd948af4a0e895f49a8a95f4113c65f3fcb820f35228cff2ecea39f2d57ebff2d50c30f2bf4b00f2a879b2f2a6b15df1ffe820f1efc49bf191b9cdf1750596f163918af13956c1f0ba2c04f040b624efe733c9ef6925d1ef38a176ef20a005eee8d02beeade55aee6a88ccee17011aee0b9025ede7404aedcc6361edab7a39eda5b131ed9ac4d4ed6b1e44ed616e09ed49ebd3ed20ef3eecc39b4aecb1d854eca25fbbec3ad689ebed4b1aeb9ec553eb8a4b12eb895db7eb85307beb66ad68eb4ec299eaa32b5ae94e8c0de8dd110ee8d88633e89cbad7e88288eee858350ce83eea99e7c538c9e79220dbe7132b61e705d5e9
  | 6, 22 => 0xffeae772ff991d09ff94dc60ff6de6f0ff2ee50eff280e83ff144998feff5658fec8294ffeb227e8fea48a30fe98cbfdfe700269fe68200cfe4d1684fe4bfd87fe478a67fe365f61fe347549fdd20e51fd56bc3dfcf5bcb6fca5789dfc98959bfc155547fbd49ab1fb94fb18fb6af617fb549f49fb53a2cffb40180ffb033c92facf4988fa4a966cfa03d20af9cb4398f99f9daaf9475c35f8ee09e8f8b52b37f8728062f8000df7f7efa9cef7d079dff7b1bafaf7a7c24df7746301f75720f9f727a6b6f72489eff7242499f706851af6ec54bff6b169eef69881caf6954769f6649b78f630f0b5f5c99623f5c79947f564f29df553acd8f55337a9f551e780
  | 6, 23 => 0xfffc76cf
  | 7, 0 => 0x7cb81340707450f06e4120e06d1977a06bdb89706b2f978068d4b130672c3e8065405ad06487f4b0628affa0620bd3c05eb878605e09f5605d2cb9505d05fe505c6c8a205b329cf058d4299057885bf056af0ba05636ce90554505405507aef0544cdf60512b2b4050cdc2204da22f204bfe6560489cb8d04734679046f3483045a6440044eb76a043c1e4f0420c2b40406a80e03faeced03b1b85b03afd0810335143e0331cac603117991028c367e027b17cd025908930229321f021e8041021aa41801c3b20001bf50c301b8a8df019520ef016150e001608235015da88e01271ba7011cb70800ac236c00a5a4d50064ad450062ddb200503e4c001528ba
  | 7, 1 => 0xf5896ee0f4449ac0f232de10f10f8270ed51c0e0e96a1cc0e497ead0e41de8b0e22363c0e1565440def0c1a0dd10bb00dccdd400db6ae630da533c40d9a0e580d8687440d66d9430d52fdb80d4b6ee40d235c840d0a77ec0cfdf2310cac829b0ca58de90c76b2fc0c6465da0c1f09b30bbbbeee0bb355150b97e4e20b7d8d990b2917490b1b25c60b0d46330b0965080b0871860ae95fc10a99c4020a6b59eb0a6346a50a5db90d0a5c8d270a5a9dcf0a4ca9000a396b950a3643350a2d502d0a2c0fb60a01adfb097f4255094eaafc09450a9d093426e00918ed4008f32fe808cacfa108c4ca8c08c04d1d087d4564086df8bb0816162107fe25ca07fc8ac9
  | 7, 2 => 0x18f4e10a18b26e22182bf8cf181b10ba17f7ae1017eb34b817bd685317a76cd4175242cc1747ce40173ff8fd172320be16fd531916e4f06916c7ae4516c4ecbb16979efd1674e95d165c88241656067a164e21151619d68b15e9e5de15c5249415b46e7815a0b19215919a3415907a51158e7f8e15736fd7156d65df150dfc8014d3ff0f14b11a89143dc2721425a52613e81e5613d693d213aedd4913ac2e7a138bc72e1383ce79137d428a136abd3a135963051315e4f7130e7cdd130c627a12e4a74a128628ed1229b7271227f09d1205328f1182c6e9116e72a11157f089113c00b610bf090910bc215b10ae9f6f104dd56b0fb372150f7d0cdf0f5e8c8c
  | 7, 3 => 0x1fb94b3b1fa9b9161f90ee121f2f304f1f1d1a3c1f0d2d0f1ed2190f1ed103dc1ecad99b1ec8714f1e56cbc31e1b2e8b1e135cbe1dfbcee61df5c4f81df400891df3a9141de5ae731de501eb1ddc81cd1dd645d51db7b0c81daa88951d9c03851d69801d1d64beba1d54c7ee1d31547f1d1a31a91cd8d0e71cc80f721cb356241ca711891c9436e11c92106b1c54452b1c28c9991bd07d241ba9074c1b9b06e31b8f8cf31b8f4bc21b7bcb871b7725391b60776d1b2d95681af0de741ae4f2fc1ac542801a9003491a583b2f1a2448241a19dd231a0f52ac1a09535519fe91cc19ed676819bfab7f1972931919728323196c97d41954cdfe194a9f6819324a89
  | 7, 4 => 0x2794709c27872db92775d9e9273c4f3c272e77ad26c8b5c626bd9f6626716826265293c52650f388263223d326144d362601ac8525f197ff25ce605325c57f8825c5372925c4c87525a95f1225a5bd0325a2fee7258e7c5125613c152510bf5f24c4815c24831ff6244ffd9d243ddeef241a19e723a2ef8c2399309c23777eea233614b02304dae022fac333228b5c7e226f30182265f74421f0ebfc21da66e821d6d25821bb080f21701c68216592fb2165732f213b8299212bd5322118d8ca211250652105e9d520fee97020e11eae20c54d0f20b6d82820aa522b2099d0312090380e20814bc4207787b82069571d202b40b2200272c91fd5f0941fcef5c6
  | 7, 5 => 0x2de088ea2ddc07642dd5ba392dca65fb2db8ca292db3a71d2d8f1ae12d7eac952d723a112d48cd4d2d3304032d0b08af2ceb381e2ce182462cd598532cbfb75d2c8637172c727c1d2c60eef42c22c1f92be357312bc026802bba3ca12baf016a2b739ca42aff1c0f2ad45f022ad101ba2acd3f012a7e41a82a71ab6e2a71985b2a53edc62a42f5712a3e98622a20277c29dab51829d34d2329c42b6f29a256b92974afef297400f82959a0af294a5cd629433bbc2930d59c292d555f292d4398290c466228ebeb2e28acf73c2896f208289037b828708577285367de28508030283bdc1f27f3380327d8185027d27a5a27c003a927bc39d027b6ea6927af0de9
  | 7, 6 => 0x34a7196c34a4326c348ee9a33470c8ea34647388340c055d3408359e33f8bf9833eb7d5533e9102333d9204b33b5a96033b3dc6c3390af53338b1457337f79483376f8993331e99a33102a5c32d7e39632d4864e32d41c5732c69f3432c2068732b863c932b5e4be328aacd0327f1b88327951d13278a3aa324b579632447a0d3207898b31deb3f131c427d731b9905d31955a173163e45e313e553b311243d130f3a87130e462f930c5a98230a99e14309c69a13088824930341d6c303247ff30228499300748df2ff39f242fc81c1b2fb2927d2fa732f32f829b7e2f7b6cba2f114bbe2ef7e9d92ee6a1a12ee11b4d2e47ef152e3aa9572e1add622e170da3
  | 7, 7 => 0x3c7eb0e93c5fea2a3c0bf83a3c05e1c63bd23dc43ba9b0b73ba453603b7a7d2d3b356e2e3b3501913b050e923ae45aa93abbe85d3ab24f0e3a7c283e3a7a71b03a7a6f103a1fbb533a046aa139be70d739bb472c39a6d15b3933b08b392699ee3918d83838f9f1d038f63d0838de45a838ad22a838910023387cf5323865c14c3837a200382ca96f38168c59381520c53807062b37f723b837c36f5d376a4f69374100aa370a73e836d40a5d36817d7636669b4a3664453f36467647361b133235f870da35dc57f135db239335d968a535d7765e358f846f358af98e35862d473582312935660ea4354c0f9d3532e67c350e8d4334f515e434e922e134c730bd
  | 7, 8 => 0x43db200343d4848043c2fb0343b8204c436627984357527d4347ad1e433fa33f4329027d4308932642e714fc42cbbcb8427e2d324277a4cd4222f01b41eec1fc41e6a02c41cb326c419ad8b24190951a4183d824417ae7e741699faa41588a4440f9245d40bd4a35409484b740765b4d403e372b40302e03403004733ffc3e0b3fe1dd833fe11e263fdb14c03fc8d40e3fb34b0e3faa646c3f8de93d3f5fe1ad3f58fd7c3f5502d03efbbcfe3eadf8b13e8925ea3e5e03e83e51fe3b3e2a98cc3e29efb63e209aba3de456ad3dccbcab3dc9cee23dc8296e3da547b63d71fd593d6993383d67a2063d5058033d1cf5f03d10b9f73d0e5bb43cfa499c3ce05b1a
  | 7, 9 => 0x4bf9df2a4bf56a3a4be6b0d44ba3ecca4b8993364b3060ba4b2460544aee95694ae809a44ada04574a7200284a56d0d44a4d8f334a4cd7ba4a4cbebc4a4adf6b4a07ce474a06e69a49db876449d9a00e49d837ae49d5d9df49c16cfa495ef3c7494f1930494c36a54938d5194925581148a1a3a4486b9cc54804f0f947ddeb8b478a6e5d47754b4c474743bc47449f5b473b00e6473a6d92471241884710f498470bb1be46ed0a6546b17d454697f60b468b2a3e46333b8c45f648fd45d63c9845bd00e645b552054597060b45595f6845207a84451ceaa8451abab5450843f445075e8144c6720f44b0da5c44637b7c444e1891441fad5c43ff470e43de9dd3
  | 7, 10 => 0x54a144df54617bf95438ec195431b23f53f6003c53e0c15553cac93153aebe0253ac3065539bb88d535740b2534cfb7a533d603a53272c7c53118f6b530dd69552f219fd52e515da52dd190c52c9606652996d6752984181527c935652751fef5271f78f525ccee852504350523c8439520b52db51cea8ce51c02e4f5185f6b5517faf12510f768650e1299250a81ba6509f8ca3509f321e5051ca7b504b97f0501bb58b5008758d4ffb3acc4fd9dbad4fc4320d4f968dac4f722f204f3f04dc4f2c016a4ecd1a174eabf50f4e68e09d4e2e2ce84e10be834df6d1214defa2b84dc1872e4da41fa04d5aaba94d1a8c1c4d0e53624cba213e4c63c6984c248299
  | 7, 11 => 0x5ad7cc6a5a9cf1fb5a7d937a5a757c235a7232805a6bdfcf5a4109985a3eef845a2b544f5a1b567d59e2499a59d8d2e559d88ff459d36fc3598bc638597be0c15967112159544cc1595448ac5943b1655917dafc5902ba6d58cb7be458c1f7c758bd7e3858a65512589122cd583bc621582e833e580aba2258039e4a57d2034457c0dd4e578e7901578a7e97575efb43574a3c0756d3c25556d20c50569515865674fc5a566340ee566287ea565e118d564cbbda5649f12455f8209255c913fe559b09525593c9de557db263557159c5556d8a06556413d4555f10de55531aa25546d9e8553eb09b5539a68b5522f61054f2320954f1735f54d197f454c16f6c
  | 7, 12 => 0x619b7061616dfee3615975f46157d155615159d7610788a560d99d8460a2f9d2609f46c9603da032603207d2601407685fdec53c5fc72a5c5fb50bae5fb4db715fae7b465f8fed345f871ba75f83829a5f71e0a65f6c6cfc5ef7b5895eef7e535ebc28465eb798db5e88f3ec5e50dfc75e4d75b85e1f89135e053f7f5e02893d5df835fb5de69a595de6174d5dd95d565db7a25f5d9e8de65d470a605d42352f5d1815015d05a0265d017f515cdf1b195cdcbfba5c5715f65c5656585c47f1045c4539315c44da695c418d2c5c3394dc5c19144e5bd2e1685b791fcb5b7034a45b69bf095b50b99c5b4c7f215b212d615b209b945b18ede05b0dcb595b0c25c3
  | 7, 13 => 0x68cdc73668c7754f68badc8d68b9841c689e793d688c5c72686021f668025c1d67f07ea667e8562f67d1992867c6495167b86005677670876772a0c8676ae4a96742a7d3672c096467287a976722ad00670425a966bfacda66ae5133668c78806680be2a66731261662cbc1365f754f065da3c01659c6b69657bce9e65706683652e3c4d650bc90d650bbeb564ef0a7e64b073fb64ab0964649f79ed6493563e64326e256407a75663d45e74639e889663884483636a64c2634d2d516329c080631c7274630a53c662edcf8a62d8cb5d62b2a65e62a89ff762a8664962415fa3623567bb62286ba76227c28361dbafb561d9161e61cabada61c7627361c034f4
  | 7, 14 => 0x701f7d856fc2e2136fa312836fa224ac6f4e22d06f2eb18f6f0092436ef970426ee55b736edf7c9c6ecf3bf56e85fdac6e77cd116e7696f56e6743b66e6656486e36a03e6e27620a6e09f0ed6df1abd96dddc0956dd8d51e6d9da80c6d19a2926d113c856cd1684b6cc1611d6c97a56b6c95b5226c6b07056c5e9d666c55ce416c31df5a6bb6e4266ba20d2a6b8022566b6d22af6b58ddda6b5844706b3586e96b3017626b21c4956af980306ad125e16ab0f7fc6a9e29816a9257286a88787d6a6659a76a38ec4f6a2b6ed66a161b4269f45ddb69cae70769bc6b2669904ec9698f8f7769859b2d696e78c46962dc0469548d246932738d6908484768def785
  | 7, 15 => 0x75e68e4475b5d74f7579e8487535c06e74e27ce574d9759b74c704d474c4e5b174bbff38744b53e1744a6a4274194846740d7d1d73fc796073ebaa1473e5a4f873b943f073b88d6a73b1119373a86ee773a5ae54739d6ef2739214897370a74373372e1873286417732582b772d87a3472d4aa7572ab5f4f72a2136b727e079d725a230c724243a3723e63ed7212d0e571f73c7071e224f471d3a02871cfa26f71c71b6c71c043b871afb55271ae7a3171a3cd357178e17c7152b6dd7114903f70fbe21470e8ab9670e3dc6970dfa9d870d7838870d14bca70d0c12570cf873f70cd5ae470cbec1270be61217095482a708c3952706fc19e7032d0ab7026e8ed
  | 7, 16 => 0x7c47d2bf7c3f68397c0175567bf367057bed880c7bd6da417ba5ac467b8f5f297b8f407a7b41f0cd7b2108ee7af3b7bb7aba2e2f7ab727927a9eb29b7a7d2f647a516dd87a2e71d37a2c025e7a1e93ab79eb7a8b79c9870379b5a23179a6d1f9797f9eb77971736579700e8a7968f2b278ec302a78ebe05e78e9f11878d82ff178d0df7878a90f76788cb79c7887c6357887bc037881ab0478734632786dfc597862d6897860e639785978f07858dcaa782ad91b77e54d0f77e18fb277d2564377c666a777b45ddb77b0dc8e77496a0977323623772d50a87720022276e3013076c48da676abcfae76a40503768d3e1e7669dadc7660a031765f42f57625fb8f
  | 7, 17 => 0x83a07057839a615d8396e0a58381d86c836330ba833e6a86832cb6db8309165482f711c782e10d7782c9e5be82b6236a82771924825e62e7821eccbf820256fd81d2dc9a816845138130b34b8119fa02810886ac80f5fc9980e8d70280b8fb0080b8c97c80a29051806fd19380674d8980576af3804848488033629c8032d812803070bd802347c38001c55c7f95748d7f89bf0c7f84dd7b7f7cb5047f42d0247f18940b7eb870de7eb5102b7ea789977e9acbe47e62c7897e3a6b087e296a9b7e151cff7deb91e97dd1f9c17dc5ab7f7db5a8e77daf15047da35fb77d7ff2037d541a817d4a419d7d0f3df37cf70da37cd5890c7ca340437ca027e27c85f129
  | 7, 18 => 0x8b04dcb88af2be0a8ae95bdf8adbd77e8ab9e18c8a8542e58a7a9db88a5e23ca8a24a1408a1656d289d3b01d89cf608589ae061d8998ffc9896336f8895dfe56894daa97891a677e88d4431e88d0391188b6d63c88b2418c88a9970288a7607c88a614e588915dcc888801688856635b883ae8648833f551881a7216880549f087faff6987d866c987d6a706879112a48738119c873771588724adb58705671286ff2ee886ed36cc86e2600286e12306864345b3863b1f63861a5c81860c2be6860b69598609f05b85e8258b85881e458574e55285579f158550cccd8518cbad8515b8cd84c8f40284b001d88420218b841371a883f3c8c783e1369083b63187
  | 7, 19 => 0x9400e2b093e35c0593d183e69350940a93508c4c934f2dc49338f4909328fb649323bdfe9309219d92db9ffa92c0135a9289fbce9270e19092646ea392522b21923924e79218c5af920b519791ecb7d991b18ab191248d7d911fadd99112e789908ca32690211671900c553f8ff0a8ab8fdbeb5d8fcef9d98fcbc1e68f9f0b0e8f2f8aec8f175eb78ef4cb3d8ead3fb68e6302838e3ea3f78de98ab48dd05b6d8dc7cf018d97721b8d7aed198d7869e68d6773708d375b0e8cd297818cce6aa18cc5481c8cb5433f8c839dfd8c4333ad8c3afb688c120b358c11d2d78bfad3b78bea21d78ba1dbf28b9401a48b81e2f68b7e8f3a8b6866ad8b303b6f8b21bf8e
  | 7, 20 => 0x9bc73dcd9ba41e079b52b2589b31a5309b2c44b59b1923549ae8c2cb9ad4709f9ab8455a9ab180269a67f3379a47073599c82af199c3190699baf76b998f71a7998e521e9933b1f79904c94f98f5ebb898c6cc9598a20661989a6e7d98938a989851bf229836ef2697fd24de97e9fd5897e44fd397d8f9d597bda31597ab2dc997a7d927977a1601974a5a3997482fc99736985897273b6996d72ef996d56fee96d0132196b01998967edfc89677bd2a965c958996554fc5964c72dd9603bfef95c62ad995b7bd7c959ee85895761a7f954a07bc94e8795694e699e49493f2d89492ddb2948f07bb947e4915947cc7b2941f45fe9414a4879410b3b7940b2572
  | 7, 21 => 0xa1e58078a165b6a6a15def42a14b3eada14856ffa101dc92a0e2096ca0ca5129a0a58af5a0969f4da093d74aa0855b69a0840dbca072054ba06bbb55a03a73baa0353164a028cb9c9fa7e7c89f9d3cf39f8f3b369f846c869f7eb5b99f6a39ac9f374e299f2debc79f1dfa679f0c24059ee8d97a9ed42a8b9ec637229ebfaeb29eb146729e99c5e79e99574a9e7b41be9e4ff7719e33d4ec9e08b2919df4f9a79debb0569deb9d439da25e409d9fc82e9d70dda59d3f16bb9d3e30579d36a0be9cebfdea9cd5fbe69ca75a479c8a16059c87a5cf9c865d569c73ed129c6d66999c4962af9c44bee19c3eb9079c3918189c1c7bfa9c14133a9bf815c69be58aa5
  | 7, 22 => 0xa82101fba81c9373a80ed22aa7d98ba8a7ca4bdba7ba5f54a7b5d4dca7ab6c5ca7a89a1ba78ca11ea76199bca7352dc1a73369e3a731d322a72b3a68a7040e49a6fc1e87a6892a12a6768364a66aaf8fa64331dfa640a41ca63fddc9a6375980a6213dcda60e8feca5f87e3ba5ef34eaa5ef21d7a5cc6a95a5c26085a598a28ea53f8738a50738fda4fbd245a4f4b66da4eef371a48b9291a4759156a4586718a4562444a454c8a8a4490adba4484375a402c7d9a3f6f2dea39e769ca36723eba36095aea35f82eea33be304a317fe4ba2fae475a2cb23f2a2a0d34ba29fd1a3a2872fe3a27497a3a270082aa263db6ca25b5101a23a6990a214873fa1ecf902
  | 7, 23 => 0xb146c193b11da415b11cca9ab10ed706b10ea30eb0dd6cd1b0c810ccb081d339b0311491afacb969af7e5c2daf4edf1caf0a1d0eaeb1faadaea402e0ae7a07f8ae43e66cae37ebe9ae1d15d4ae08364cadf72673ade8f265adc5e519adb1d04aad5c62cbad4fc582ad41d281ad400959ad1aed5face2f47bacc105b5ac621261ac0d8531ac0baff4abe61769abc85e73abc37832ab7bab3aab641a42ab377bdcab1d5ce9aaf860f8aaeb2637aaab18bdaa98a15aaa6baa8baa26f43caa2190c3a9fbe94ea9f6000fa99b873ca9952a4ea97834fda9744f92a96053d1a95411f4a906a394a8dc245ca8d0e661a8ae77c7a86cbd78a85cb27fa84a90f6a84135a5
  | 7, 24 => 0xb91f90c3b9043256b8db4ad6b8c03314b8b4c543b8750d6ab85f3f6eb85e0dceb827d0a8b7df6721b7d57de9b79ae05fb749d50ab7491c53b72f4b60b71a89dbb710c514b7043cc0b6c4937ab6b63327b6b17062b6953129b67d5165b6616a07b646b5eab645a547b63f02efb5f8321ab5e1844eb5df9bc7b59cf503b5902909b58b1f69b57ac8adb5784485b558e9c0b530cb42b52bb7ccb4d28f2cb49aea04b48e9bc2b46067c3b44a929fb43e203fb426fbacb40748eeb403b48eb3c5b397b3c24a54b31eddebb2e24281b2c9e06ab2ba2b05b274a0a9b22e5d43b1cb87d8b1b2d09ab19cb481b196ba77b18017d5b177d426b15bb1a1b15ac357b158ad0f
  | 7, 25 => 0xc1bb5311c18e2004c172ca31c1438dfbc1323a2bc127140dc124aa0ac10c93d2c0a94172c0741789c071786dc05bdf03c0324461c0290e88bfccba17bfc27170bf851e63bf841f7dbf6dea7dbef99761bea46b23be54e56bbe3b504ebde508e2bdd673c9bdb59ca2bd619f85bd5c98c4bd16353ebd009a0bbcf03cf9bcd904bbbccd3d8ebcc92f26bca4c4f0bc9e6e98bc995de5bc922056bc6121e3bc4e1733bc419361bc3e1591bc1d99c2bbecc5edbbdf3a84bbdea910bbdbb2cabbac5b9dbb9f5d81bb6f7b9cbb5f66ffbb49c479bb21f33dbb067030bb047345baa42b16ba52ef30ba506113ba47a138ba2c20fdb9cec865b992f782b9839c69b95f3635
  | 7, 26 => 0xc92a98a1c91d7bb5c9106c26c8f1bb3bc8eb9f55c8e2cba9c8a301e3c89d7b8fc88246c8c81b3745c8122111c7e4a317c7dbd7ccc7c57366c7b9162ac791c312c770075fc72f9761c722d832c703eb0ec6d9a3e1c6c77440c69e7be3c691b632c66178cbc6568818c61d4f36c613f6dfc5f87b2fc5f55708c5b4b258c55c4746c553eeacc532c1fdc52e7816c52d6e65c524134fc50fba8ac502330bc4b27af7c4a1f4b1c490bf44c489c356c4815fa5c47d52b3c42cf740c3e22da4c3dd2681c3d9ec0bc3975ae4c35cbd48c35a0575c358794fc3497a95c3312688c32eddc8c2beca1dc2b09315c2adab67c281ebabc248b362c232b877c22fa591c1c7035e
  | 7, 27 => 0xd1c77aa0d1b1b30ed1816841d130e37ad1195ad0d118c1f7d10ff778d10eeb0ed0b92cb0d06fa9abd022fb8cd008a737cff10b82cfdf5c60cfc339dbcfa93ad4cf93d6a0cf8adf10cf73c5f6cf4f28d9cf2c5a36cf2aecf3cf229743ceea398ccea66958cea39575ce7e9b12ce4ad0efce20d3cace04a984cdfbffc3cdfb58eecdd984fdcd43454dcd2db2dbccff252ecce6e03eccc52a17ccbf29a0ccb5ff8bcc9443d8cc67d89bcc64b4c2cc295d5fcbaf8a27cbaa415bcb9f0c58cb9adf78cb901850cb6cf6becb3a78bdcb349801caa8f2f0ca513b29ca363ac9ca30e3fcc9f8ee7ac9f3d846c98e71fcc960b773c95d344bc95bda4ec94318e6c93efbc0
  | 7, 28 => 0xd93d87e6d93b6937d9137c0cd8e5b329d8df48fdd8d69c0bd8af2972d829e7e2d80abb2ad808765ed7f5b952d7e5e446d7c6be6fd7ad4458d793416cd788e6c6d78489b0d755da3cd734ab98d71e836ad719f753d702496bd6ff97fad6f0c0b8d6e2b88bd6c022f5d6bd1561d6631d43d64c4e03d64187a9d5d51448d5a17583d58f2765d56908f6d5443201d5279ebcd520a39dd4f0f799d4dfb9a3d4d37adcd4ada4aed44ab61bd41a74ead41890d1d40806fed3f580b8d3b30ebbd3af021dd39eec29d394c8cad36d52f2d35f5289d35d4250d34828d0d338bdb8d31bfa10d315b556d2fc88f4d2e347b4d2c7c583d2b65212d27ba60dd23889ebd1efac84
  | 7, 29 => 0xe2a3a791e2974d4be27b5cc0e268fe58e25c2e0ae239ef13e232f697e1f1d1f9e1e47322e1d915bae1c8509de1c1513be19798c9e16bb0c1e148189fe1476a84e1410c7ae1103658e0c81200e08fae43e074de69dffb16f0dfb8b3d0df99d6a4df67008bdf38302cdf138139df130c3cdf102543def54073dea78504de9849e3de62cc22de5925cfde559161de4dbcd2de3e5923de04361cddef4c47dd92abf9dd13b8c0dd09945fdcc2d6ebdc9a6785dc56894adc21e8aedc15be7adc0b8b92dbea5838dbbb29aedba270bddb8037d1db7c6105db0231fbdae38110dac5e750daafeb3cd9e0ee8ed9bfdfe5d98f9349d984ba31d982c8fbd95b6233d94d87e5
  | 7, 30 => 0xeba52384eb279efbeadc87a5ead47602eacca4d1eab44034eaa78c21ea9d89d4ea94d34aea90c059ea8b3a97ea8149cdea3d9d77ea2af1eee9fa5532e9eb0a87e9e08265e9cbd531e9c4d5cfe9c3c2e1e9840b59e93d90ece91e6a92e9060583e8d6aa93e8c7fbc5e8bab8e2e8b2556ce8b1e8cae8785f5ee79d5b38e78ddb80e76ac327e73f8b32e72b167be71705cde6d3c175e6c3bcd6e6aaed47e693cc7ee61f9a0ae5d30d51e5caaa57e57096d1e55176fce54da510e542f83be50cd6afe4c211b0e480f5c6e473728ee46d6be2e40ed606e3e359c6e3966cede3247725e3156161e30df211e30896e7e30422c3e2fe9cfee2e75c7ce2c9b3a7e2bc7938
  | 7, 31 => 0xf38f40d4f37a052ef376bbfaf3733036f367d1f7f35500ecf353ee98f303c3f4f2ee8aa7f2d02965f2bdc7aff2b84a2bf267e559f261a728f217ee22f1eae380f1e406f9f1411580f1260796f1195156f0e61da6f0c8e2a3f0c49457f0be3d76f0994ad9f04f8df4efedc7a9ef95be8def3a12a5ef37a9a1ef2e9b0feef07f60eeeb003aeeea8eb8eea663e9eea09446ee8c5e67ee4c34a6ee28865dee1a46c4ee12c54dedf34286edd691e5edcc6361ed8d83bded6b1e44ed3f1fa7ed2a5a4aed06602fecf56cb8ecd24b26ecd22522eccf22c6ec8da021ec859b25ec83f7cfec65e546ec61014eec5ed828ec519efdec2a28acec20b13cebd8a273ebcbbe03
  | 7, 32 => 0xfa2bdd19fa11d0d1f9ee6814f9e0add1f9d6502ef9963cc4f98630cef96b7c3af9552142f939996df9365f1bf91f3fb8f8dbc959f8d9e37ef8bd7003f8b97696f8abf666f800b801f7ca2db7f7813a1af766dc68f6f0fbb0f6b5bc52f6a3faf1f6a26468f6991ffcf68924aaf66671a5f6653863f64ff4fdf64d0fc0f6450e0bf642186cf62f3c0af628a10df61649e1f60f6f16f5ed84a4f5dbf51af5b7100ff5a9aa58f573e595f5373f08f52d8ebbf4d2a75af4ca2b9bf4b7e81ff4b5a4c8f4b303e2f49e1220f497a006f488d54ef4852ed3f46ab02bf46969daf42bf795f42435d0f40b6ebff4081177f3bb6f76f3b09a9bf3adf1bff3a8a818f396896a
  | 7, 33 => 0xffb3113affabd484ff2692e9ff123350ff0402b5fed6b074fec8294ffe9d1e61fe88f2a9fe82066dfe69f639fe509454fe282b53fe1454f1fdc30601fda7d8a7fd6adb27fd676c26fd1964d0fd192ba6fcbd4b15fcae0856fc9f4a2efc68f957fc3eb1b8fc3af37afc02cecffbfba3a5fbf76859fbef7386fbb36deffbafb367fba57992fb8746a9fb77b89bfb6b568bfb5a9245fb50f6a5fb504875fb2e4632faa91da6fa6a2533fa654c8bfa5f5a14fa5d4e62fa554296fa3bf073
  | 8, 0 => 0x133606d912fd05a512d88d17128177ed126f593f11f546a611c9fc59117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719108a8de8106602d21000623e0f970d4b0f88aeee0f1c517e0ed133ec0eccb7400eb2ba8a0e62c7b30e532e160de1f81f0cda57470cd4669f0cc838990c9500f20c041eab0b5e54bb0b203b970b15b6280af1fed60a9f6c030a5133e10a4a180909efeca509d69a71097037230907828d08719fb807f0d02407a3890607852a5a075d3abb07540f0806940e55052b8f990499b2c10451cc9a0426a5410406a80e03e572760355f0450346c6ec0327c54501dd076b01b8a8df00f26ece002f4827
  | 8, 1 => 0x2aa9504829f7564d29db6eef29ac83962900b4f728f2496d28a5bcb427d93e0026b609292698e2d32547379b24f1d90e24c639ab24c4815c248349f2244d7067241a19e723ea46f4220a9a9b2205790021f40ce0214b2741212bd53220bd10b4204508b51f601c511ede1f2a1eb180c41e21c84f1da3c2791d42c60e1c7f660e1c1160c61c02e4e51b9b06e31b54b30e1b2571441a4426601a3039c419e4b47719b15e6819728323196926bf18ed5c0818b98c2017c2485d17c02815179ba5681742223f17416487172371541703b38d169f5cd9161ad833155b070714f312d414c25be7147be17a144456111439cce4141f8fdd140ddc3213ec0a3313b478a2
  | 8, 2 => 0x4488eff64433319843cc419643cb072843a4cbbe4359614841cd32dd41a234a6419ad8b2417604ab414c6349411da5b740f62fdf40300473400e48c03ff1a89f3f1911403f14e4603e22f7d83e0800243da3a9703da141243d41059b3d0bb5b13cc117773ca49d893c5cd0913b8c25f93a9cdd1a3a4a87f93a4179283889bf723860df7e380b1a5e37fc88ca375c328c36fa74a836aa15773627b04f36209e1535a9aa7934bd92e333ac494933740dd1333c7658333adb57327c9e7a3263f9b8315f0dca30a9414830797d6f3069bd2d30187380300c253e2fc81c1b2f55b7b22ea7d59d2dbb214e2d7c3bfb2d6782ad2d2b64b72cd93b1d2c8995d12b537948
  | 8, 3 => 0x5b1760205a910ab55a5fb9955a24f22f58bcfd2358871ddb571071d556cff38d564cc3ef563d6c9d5619d07f55b00d5b555e780a5516b86d55119db154bb116253fb90b35391b86c538ed0be533d435d532569085310cae852b23514526f455b51bfab7251a2f1b55169512f51529dc4510cb0e150c1bb7d506e3a1a5046c4424f85907a4f4e6d214f1c75a54f01e97c4d2f3c8a4cfebf194cae6cf64c8d80f44c50a0f34b40c3574b0d46544a1cb69d4a0c99e049e5240849dfd619490e14d748be36e948a30f48482cc71147e5621747aec13b479295b94749554c472d13a3470ecdb246e757da46d9577146ce9687465f78f8455fb1d0452bb7f644aae862
  | 8, 4 => 0x71e3fb2171ca993c70e422b070821968706ffaba70227bd66f1f7e7a6f014b916ebd78496ea16f056db5f55b6d97aec66d6ed5cb6d686cfc6ce0bd3b6c96dad26c8cdfa26bf2d3266bd02c766b3d020a6afb3f026a20792e6a0e5a8069904ec9690b0d3968a7e3c6685bd80f684cac4267e36ec2679e3ab867360e8c6722ad006716b47367108e52664b1a33664a2e4d6608c413655e0be164d6e24c64bb1a686438425e63e020e463ce023662a89ff7621b7fc5620d6f8d619f6a45615096cd61318505611f665760f5b64260c081b760a45f326091d25860364b425f6ce3e65e4e7aea5e471a635e0ed8325db7a25f5d45da195d3edab75bf8a09c5b8a9b54
  | 8, 5 => 0x8cac4f718ca877188c5ba5cf8c53b6888c27a7848b1d15ca8ac1d3288969c3558911bc2488a3b6dc8899f1fd88880168881c49d687a84624878389bf877f470c8726336286bb2776868acfaf8646d6de85db428985b3ccb185a3bc0f857f37778513d73f84fccbd184d0ab2d84362643841693fa836cb1a6836a9b7e82fc9636824f20f6816911028130b34b809d616c8077f71980067e947fbb0c1d7f2d59fd7dd7bdf57dcefbd27db3707d7db0481d7c3a52057c1b05047b901b097b4367897a7938dc7a51c3047a076bf279ff8fe9794a64cd78e4f5a27858dcaa7774f1d576abcfae7673e45e76374ac775a3370774e1c74f73e927a172f58c2c7278be20
  | 8, 6 => 0x9ee8568d9df24a1a9deb9d439d3b975e9cee05e09c26fc249c0a3ca09c08a19f9bea8a5f9bca85189ba44aeb9b4c7f429b0e75849b0132a19a8d182a9a7af97c99f9d8c399d4553f991cda3d98e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b897941ecf9790a9e0967edfc8966e67f0964fc4fc960bbbd995f9626495a7016595546bd09542aab194ea215094acc9529492ddb29452b81d94213f9093080b4c92bd460992a93537928a05769244de8392427637923c76759150519690dec3a29094369190761323903af60b902d5b0c8faa1b9f8f9730f68f66a91b8f0950aa8f0252678ea1b5b78e3118c78dbf9f568d4f66ca8cb80d3c
  | 8, 7 => 0xb940c30cb8b93da7b89a7f6cb806c79fb800f691b7acf0edb7794bf6b6e02c80b682980eb5f8321ab535655eb5111350b41a71fab40e899fb3aa32ebb399a266b35ff266b275c1e6b1f1f8aeb158ad0fb14a7c74b0e39820b0b06ff8aff87daeafabcd08af8e44b8aef48215aeaf7316ae35ed45adf62d26adf473f8adb8d1c0ad1f9a1cac584a90ac272790abb1a6e8ab8e1314ab7128a0aaea7c7eaabb0592a9536d8da8fc3611a8aceb64a888922ba86f1acca8211e54a7de7870a7787976a70cc526a651e87ea64e8b36a5ef21d7a5dd0329a5c07eeda57263d1a54e664ba549f6c7a45e67e1a42a80b8a3ac4ce7a32c9765a304b735a04f7c21a039bc45
  | 8, 8 => 0xd271ba71d1c77aa0d175aa0ed11892ced111535ad0bc3a17d0ab1f49cf931936cf7791e2cf54f589cee4c42bce16f6e3cdef810bcddc3d11cd79adfbcd52d7cdcc2059facb78c448cb694c08cb41d630cacb121cca965058c9d81675c98e47ffc972257ac9123a57c90dcec6c8f91191c8de18bcc88323f1c7fd48dcc7abb727c66c1ee5c638f60bc613a061c5ca4838c5af49adc58557c3c5547d17c52d073fc4cca2acc3827a75c3753fb4c242cba7c18ac36bc169a7a0c088584ac02126d4c016ba9bbfd6d0e9bfa320febf942fc8bebd2cbbbe2c3e52bd541193bd4fdec7bd4946fdbb5f66ffbab4727aba7a062eba2b822dba11faf3b9fc0058b9c192a0
  | 8, 9 => 0xe83eea99e76e1fb8e72b167be7125d9fe6eaac2be6a45857e68136c5e6527f1ce64eaf5de5856fa9e5685c65e5563db7e50d18f3e4ee680be45de151e44b50b2e4386609e3cc9162e3a3bb46e27df1c3e27a972be1f09bdde183f5d5e157c57de0b0bd65e042b81de010dfbadfcb65f5df5c7d15df1c1212df0b1436deae0fc1de9c7c68de2570bcddb2f137dd44ebefdc851221dc5b1b28dc06615adbff73e2db7c6105db3264eddabcacbbdab6ff36da70651bda39b1c2da1ba67fda067d68da025fd3d982c8fbd963f390d7cf11d9d7c1c93cd753c3f4d696775cd68458aed6494dafd53a39dcd4d37adcd4d1d63dd3ba0645d3ac0cbad35f5289d358ca24
  | 8, 10 => 0xff33d146feaa4057fdf4a2a0fd76da79fd1304b1fc4e4806fc2019cdfbcfa734fbadfa39fb7f4ed8fb3c38d9fab21684f8efc2edf8d1a3fdf8037aa5f7fa7a3ef7af6be0f63e7977f4da989ff46969daf3e15271f303c3f4f2bcd50cf26d989ff24622c7f2218e7ff2084b3af1dccc71f198da04f071128bf029aa86efb5a3deee9b0dd6ee9a4055ee18b783ecf9a39fecc677f9ec9f0221ec663512ec4ae460ec01c0ebebed4b1aebeba476ebc5bbfbeb8687baeb7d2b56eb6b0ca8eb5f51f7eb5881baeb500845eb406b8feac36ef1eaac3b0bea7e1bbfea5d0618e9e3dfc4e9b88a37e8f3ed30e8a9e5dbe892c0b4
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308dc21e8aed43a869fc708d5a6c68acfd0c43bc065c02871debc1d1430b03b1c5fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec95df820a74e31041e46d9577144efaef6448b58423ef2c9303d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a4a882602d9351442050080020902071810018031406301000000000c20c4156081415008000010003100710810584140200000608084060000000200400820d1020720110481038124022083440824804415608131500b2a209020320127441500c540120b006282480241160810390080000012021019045820412402208b00b102804410685420500882c210207201105582050d4022090aa018a8031d10540315007382082c40a01105582044d402e018a0b08280241600c5029004826a9a840a011055820505404
  | 1 => 0xc4b0062824802000000001840000000a20110180180314123016a0346a9028040006940314c04000000000003364d820412402209020301c8040010454204c0800000000508300041058813028eb284081c8040001816204c08820302c40a010004120412302001020b082605c03140a0490040062a2a20980800000080a20300082a21026051931544205008000020864901800002000620600000000000000050016314c040020a8062980800c5130403028c9aaa2102804dd105442050080020902869810000000000003
  | 2 => 0x201c4079c2050d01900800000140710180000010022038ea90a018a8020000000200418000d22a40981001803140a301000824089a6040010481314c08000002005101b14c4058814020008240a0a6080056081414c10000002402101c5158204c54028e292a018a8020020515104c08002080c0518080000344042030f2b04098a8040006841008c07b26202c62a01315842040e402001026a08260589600c50290058a6a28840a010000000806203ce1028a98a804000001001880c000010240101f5109500c5401
  | 3 => 0x82020146021e56081435008004a88003181364d80588140242b0062814802000000602880c3a6c02c40a0100041028123010002a2080c60419204540390080000000010830004131412301001320b082604000000603880c000020840901a1548500c5401000828a9026040031416104c07b06282c40a010008135441302c2b084081c8040006881038c08006c82c20980800c51040a3010000002014406811040e04900bb24082c86a0146481058c54020e8b00b1028040006881048c0bb26a28840a010000000000005
  | 4 => 0x280a6a0a6091931416215007aa84a8062a00801842040e302000826a902604000008521080c00208aa409810181a2040e402e21020b18a804000000000001d020301c09201000413148530103034408248040010416314c07b0629020320116458058814022e9b00b1028040001540314c060aac10262a01001804140e30400000821824065c0688103900b3840a1a072017610d05881402000826a808602000009101080f806280c05200f6484058854010000042900400000000000840c002001c09181714d551081402
  | 5 => 0x10001040e048c09b26c10203201700c5058854010000005004406000008001880c826aa8840a0100180314023010012a2080c6041e2040e04900b384098a072010004120505302ce102628248040026415018c0bb24082c62a010014405881302000b00b1026051d6108103900bb2409a803201475440588140200000820124060010481018c0bb06290262201704c405881402001aa0200460281460c503900a880d28a40a01204c4058c540200102828826091c3141620500a32c018a05200800000080e203
  | 6 => 0x3462824602000000031441c000502c62980800005010520400292a018a6020031544204c08000000403100800000590520400000028084020000040018808008c882051808000001002201000000001020600000c513080800000000308180148500c5301000320b18a6020000041048804000002a031010004141481304000826a1026051c36416205008002098a051808008105406302e29a8a21028040020441038c08002090226181205943141240284b00628148020000000008401ba2c02c40a016258031406401
  | 7 => 0x6281c408000000000002c00a482c62980800001044c2020032a409886040042406028c04006c902091810005905881302001a80b102604002040e048c080000288409010019431412302000000a00c4020031402018c04000018a02900800000588120200000000142060010515314c04000002c62900800d82041230200000209024040041481314c0800000006488180194204063020000002014402000000000000400000004008180000204062040010a01024602000014c41481000a4a90629808000000812201
  | 8 => 0x30a6080c60400464d5204c08000018a20900800d92040e302000000b08240400064d4018c0800869a840981000811041230200232a21026040045540314c04000010007103001853508130200000a018a40e0000000000008004080c091810000035402201000004080c4040031441048c04000020a209020010d05881302001aaa2102604000000003840c000008005101800850080a301001aa0b102604000000001841c00000040510080006038123020018a4080c6040000041038808006a28840981000d535081302
  | 9 => 0x2b04098a6040000000000024008c10a051808000000081107000000001c20c0000041010804006202c62981000c50588530100000001022060021016214c04006c82c409808000043441202000346a908602000000030440c000018a01100800002040e204000000100c4080056081434c08000000c091010000015081202001880b1026040031406028c04006c82c40981000000000910300328628046020021484008c04004080c07181000000000410300000628804040031481310c080040a1a071810000000806202
  | 10 => 0x608144060061481018c08000018203102000000080e204000820301c60400000d50108040084a80629808000041481204001320b18a6040050481310c080000082051008000602812301003008280c6080000041048808006290a20980800000000000a003284081c604000008110481000ca18a4098080000058c120200212628146020051544204c08008c902031810018931406301001326a00c6040000095018808000010282902000000180a20100000a018a4020021540314c04000001c03101001183140e302
  | 11 => 0x18a0b10260400000810108040062a122098080002058c5301002820b18a6020000000000030004098a091810000000085103001026a00c6040036545204c08004a804031810009530406302000000b1024080031402048c0400000aa011008000041402204000000000420e0060149314c04000000020081800990180e302000320b18a6040000081314810000000002881800004140e204000004a81c408000009510480400000824090200181314c4302000004088240400464c5008c04004c82c869810014145085301
  | 12 => 0x22a0b1026040046541314c0400c098a031808000035081204002322081c60400560c5424c0400c498a09180800d9210023010032842824602000008110080c00000822690100000414c1204002306a88260400000c51048080020a884098200002018123020000020a0a40800000c5008810008480403180800020180e302001b22081c604003140a048c04000022a20901000813140e302000008a8824020036441048c0800a62808298200085058c53010018a6a10260400000060088040062804051808000035041202
  | 13 => 0x29aa020a60800254c5104c0400a002c8298200041524c530100000208804060046548314c04000100c051808000041440202000322a01c6040036481018c08008c902829810000201812301002320b1026040046481018c04000000005082801852040e3020018a8480460200000c1038810008c2926298080180454c5301000000000420a0000006048804006c8a80518080000354412020028a0b1026040061481048c08008c10a01180801192040e302003126281460200000c520081800000826290080119058c5302
  | 14 => 0x301c40400001150108040040a2a629810000000006109000006a9024080000016214804000012a09103801813140a301000002080c4020030406048c08000008007101000001304020200000848824020036544204c0800c29020318080181314123010010aa418a6020000080010804008a98a40980800190590d3020000020024404000000021040c000012803100801894140a301000040702460400000c504880400848040518080000058412010022a0b18a60200000540088080040a1a20981000850180a301
  | 15 => 0x2080c4040031540414c100040a1a03181000002144120100034a29026040026441048c04006c102031810008500806301002120b18a6020000094104804004082c62981000813144130200302429086020020505038c08004281409180801193040630200232a29026040046416214c04008282c409810000202812301000346a9026040062501028c04000021a201010018931402301002828a18a604000014d414810000000c071020011535481302001820301c604000000a0488040040a2862981000853140a301
  | 16 => 0x429084020000081038808000000003081000002100220100000000822060063501038c08008080c0718100000105012010018a620046040036016204c0800001a2201018000000000004000000018a2060031485008c04008c98a05180800810590d30200232a498a6020000041414808000009a20101000000000e107001022a01c60400650c1018c08006081c091810011921402301002304a882602000001642480400ca98a40980801193508130200000000142000041402028c04004c882051808000021404201
  | 17 => 0x822080000000008410000020a071010000035481202000000000c2020000000414410000001c09101000004240a20100000010244040000101038808000020a0510080000424022010000060824404000009501881000001a803102000000000610400000628044040000115310810000000407101000004248120100000428044020000000204410000018a849008000000012101000008280c4080000081434808000000062882000001500e202000008a10a4020000000010404000018a031008000020412202
  | 18 => 0xa418a40200000c531081000001aa42100800000000e10400000a498a402000010d304808000020a6290200000450c5202000000002420e0000115314808000022a40900800004548520100000a098a40200000c5214804000020a8090100000504c420200000000802040000115304808000018a40900800003040620200000808144020000081018804000028a4090100000204c4202000008680440400000c54048040000182071010000020505202000008a90240400000164348080000202031010000051081204
  | 19 => 0x6810240600001052048040000282629010000043406202000000000a2020000105214804000020a0110080000000801010000082a024020000141210804000010a05100800004340e202000000b18a4040000105008808000010205100800000004c102000004282440200000c50188080000000608820000020412201000000b102402000000010440800001920510180000204c5202000008298a40400001013048080000120011018000035081202000000020220e00000c5310808000028a40900800003140a201
  | 20 => 0x40988408000004101881000002828690100000424852010000040804406000014141481000000002088080000404c520200000a29824040000101204804000028242900800001500e2040000042902402000000041041c0000202429008000050509201000000018820c0000000028404000021203100800003140e202000004280c40200000c504880800001a80310100000000021010000062004404000000031440800000a805100800004040620100000001882040000115314804000028a8490080000314c1202
  | 21 => 0x20a202000000004840800000006208200000000811020000000108202000000000840800000004288080000000811010000000202204000000042440400000008288100000000c11020000000202202000000043440800000000708100000000c5101000002081c40800000c50188100000102051018000051481204000004081c40600000c900880c00001880110200000414c1202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3c0606017058150501004c12008110400503c0e0340c02c0a0000902007018050000400c0200400
  | 4, 1 => 0x6819
  | 5, 0 => 0xd835080340cc320c4300942f0b82d0b02b0a8290642809c160982509023088210801f0781d0701b
  | 5, 1 => 0xb02b1284912047118451102d10c420e82e104400fc3e0003d0f03b0e8390b81d0b0380b8250dc16
  | 5, 2 => 0xd81d0f45c16c1b168341643d0bc580d8300805715855150531483c1445013c4e0944d1304b0e42c
  | 5, 3 => 0xf4251b86d0f46c1ac1f1a820080151a46817067198650245d190631882004c610486017c5e17400
  | 5, 4 => 0x1d45f06c250947e0e47d1ec7c0d87b1e8791e0000d077180511745d094761d4741cc721c4181c06f
  | 5, 5 => 0x2388d0d05a230360c0250c81b0803922c3e06c410cc8a2248821c8619c851248420c82204801d47f
  | 5, 6 => 0x2809f278002749c0e89b268260b09921098070971706c258952503d24c920d891024202401d23c01
  | 5, 7 => 0x2c0262bc002b8aa2b43d188362b0ab2a8a90f8a829c250b8a60b0a5094a4148a30f4272884e28418
  | 5, 8 => 0x2fc7d2f89f214bd0a05a2f0582ec252e8162e4852e0b7000222d83c280b51d42b2d0b32306a2c8b1
  | 5, 9 => 0x32818020603242f0f4192e0c814c9231c1631882180c51d0000d8753103630cc20d0c11d4c00ac36
  | 5, 10 => 0xcc32c392bc27024b2
  | 6, 0 => 0x374dc36cd308026368d9360d7208d618052354d4080d30983c058d2344d0080cf208ce0e48c0f0cd
  | 6, 1 => 0x138ed09c580f8ec3ac580e4ea3a4cf0f4e839ce6394603905a38c58380d3388dc38439380df37871
  | 6, 2 => 0x20900180393fcfe3f4fc3ec963e859098f93e0f7174f60ac393d4823d0f3180ed3c8f10e4f03bcee
  | 6, 3 => 0x44c75059124451043d0e3350d4308242c8242909270e14210541c820e506149050e46a4110340901
  | 6, 4 => 0x4883c3683420827249213b419480dc47c394791d180bf4411c0c91b4691946117459153911434c8c
  | 6, 5 => 0x3d4922092c1d5024acdc0e52a0f0f009d294a0c649c280e42f3c0273992649468491233bc5a45882
  | 6, 6 => 0x4ed3a09c1c09d390e4824b03c4e137459360e4394d5344cc200e5324c5160e5304bc5d36d2e1d52d
  | 6, 7 => 0x5182b515204f1440f1432082036c394c8820acbf3fd425052e0ac62500394a86c4fd3e3bd3d4f01b
  | 6, 8 => 0x50c920594b52860524d643c3e1802b168bf06c345206051cf60e420168ce1603c2fcdc48935460cd
  | 6, 9 => 0x308270e55539932550580e50a080c63702b0815309c580f5522709b544aa541120e54f5394d5306a
  | 6, 10 => 0x58cfe589171cd61408ed5812457c325795d3414d5715b0f8261395a3801b564200e5582a8c255d56
  | 6, 11 => 0x5b43d5b0f0208f020827341115ad6a5a4165a10559d2514d6659554370820c8283bc3e5908245912
  | 6, 12 => 0x5e5205e177180f55d8e6371425d52e3ec823bd541d5745b0325cd535c97107170180825bd4a3716e
  | 6, 13 => 0xb062565833b53f4601c4f4d26098146d67161804297f524604d93e5097e5f525080274297c5ed7a
  | 6, 14 => 0x4116d6243944cbf2688c3d8583bc534f1840f81c0bcef5f12d0d1880d50e0f587619854c8416101b
  | 6, 15 => 0x644206413206d8f1485a638605049c5598d1a18c62c27628391a943081594f42709d32318394c13d
  | 6, 16 => 0x70d65b19720839628415483c231962091365594208395e96a3cd93334d3518396490f1552620882
  | 6, 17 => 0x58d9b66999408821601f0f027104bf3983e07198441594b8164418c09d123d112508df080f035839
  | 6, 18 => 0x34da00d02709c8239820058fe511985119f09c600e56f4619e09d170acf214cdc6745a6299c09d87
  | 6, 19 => 0x319a65114509d43358be0ac3909da51d5a44384134c3c384390e5a34c5a209c582093c3a13268532
  | 6, 20 => 0x6a9462a99c0ada90f0ef385a80e4cd34cdb4b82b4550669c62080274fcef40112639241bd4709d20
  | 6, 21 => 0x1a8ed071b2188d86c4354453f0f10a33db06bdae09c826b48234cb0169ac309ab0f4e51a1133bcdc
  | 6, 22 => 0x6d8ed0e43d160f60e50e3bd370bc686a45220924180aa6a420270826d4326d06e550c244db336882
  | 6, 23 => 0x174c25bd4234c27081975b42767c3c0f4202086a6e039398e01808c4f0e9494a0160ef6dc60644c2
  | 6, 24 => 0xe5bf319be6910f3a46009d700c9bd0f0f80e43d438cb0f9bc36cd85f1bb208ef1d5ba371116e49c
  | 6, 25 => 0x3bdb436d234582d3fd75495616e510444e63a4d3508d306ca065dc116092700274142c5d4ef50cef
  | 6, 26 => 0x57d25110e72ecf05d1502816c6856642827070200e42c418eb208580f9430f032708aa0806848820
  | 6, 27 => 0x20839510ef0f5c90b06028dc81801f0f0582fdc7429c6400580e50607039209c57102b3982770c3c
  | 6, 28 => 0x149d25c927745d03381673c5a738ef4293c160ef37d3c3603d64156735cc209cb490d3308820e5ca
  | 6, 29 => 0x529d6374f2630f0754ef208823351e7515674c2044d17080580e4da518823a4e9480e7660ef5d8db
  | 6, 30 => 0x4e820781b177d6c0993b54caf779dd06c397715d76dda081d90b4ff0d4cf3c1815c9d84a5d73bd3b
  | 6, 31 => 0x344ef794d9080e7468e65b0820a0e0394d04290a371e05c8a064439604827915206de3789e15643c
  | 6, 32 => 0xb02958de90ad42408827a13e1682f429e2394584614379d0a09c62755e606d1748942358474fcd9
  | 6, 33 => 0x42cc64286a399ec3ad074a0f06d0e8209eb161ea070f64dc39364bf208d11b8f9510ef1d4ef33434
  | 6, 34 => 0x7c9f1429f0071431812809d1c6a1be39c537bd37458753ad4f411a0510202489c400ef7b8e87b523
  | 6, 35 => 0x72c20461134fd517d5004cd28371ec06d9c3bcd10812a565ec54d370f82b7950a6e4327d1f35781b
  | 6, 36 => 0x75cf6651240715959ddb3bc39529f6209ef3bcf00f57a0f8341345d49427474d33692c2312409c62
  | 6, 37 => 0x1a567435f76082f0e43d449244492c2fc9c77d89281463bc2b1a97a368397553f3181c309337b13c
  | 6, 38 => 0x7ec2b0e5b14a1286d86e0b1424950a4dcd64dd2e5357320953500200adfa7e51333c605a1397e182
  | 6, 39 => 0x50944804d1801363a50f7fcce33c8236d475c9307f92d5d46950c5a0e5674290a7f5917f01b2090a
  | 6, 40 => 0x80dc06cef5cceb8214248a0716113400de2fc6e2a8531682b81a05418a0810ef80e02340823b4e6
  | 6, 41 => 0x6b82b06c820e473370390b20c3bccd82d1239c3955d6f82a091496860509505ee3659c3bcef1106f
  | 6, 42 => 0x839d4370821b8f04450a8343e0d01c174e6659235f0ef4752449039230697b913358ed440681cd10
  | 6, 43 => 0x3be150e5d7852134901c2a9b35ce124c41c48131162115712480d590ca10538ef429cb0f14a83c58
  | 6, 44 => 0xe52469d2e8658a2083e459563fd9149c20249ec5d5a63be187545885c3c37dcb52a12496164b526
  | 6, 45 => 0x5927371d4711b060a1443c272085886cdd868df26cd975439504785b052400200806c058390e54a
  | 6, 46 => 0xdc
  | 7, 0 => 0x814643c828a0ef89d0a3a42c89a253d427572240e6233962287e218814387d433c16d4761e8761c
  | 7, 1 => 0x8c039082338c9688c63043e1f0822f8822e87e1e4c82737a228b4200822c0813c5322b8a8758a4e9
  | 7, 2 => 0x8a63b4ee27081703d5318ea394f0e608238788208a90a8dc8250ce9418203c0398da14366358d21c
  | 7, 3 => 0x919aa8c143916440e63090e3287a424dc964764125a408fe3e8d50a8f63c0e4822fc398ecef5cc20
  | 7, 4 => 0x3783943dff0e5319324b42a4a5162a3d54347632309448d9c43be2d082497fd7a4c0208fa4825a47
  | 7, 5 => 0x8de55951319265325a5243d4491820876513b5aa89c96480605193c9424f878200824e4f8ed934ef
  | 7, 6 => 0x5bcf53be3e96d20364e0968ef912599603995c393c0390e61f88dc45194e30827958e5381a8365df
  | 7, 7 => 0x180ef851448a8399325f0b14442a5c948279525e09c274494653132258399762d93649971468965c
  | 7, 8 => 0x3bc1b3bd0f09d465be3898a3a4150f9424e725e53665206e613d61420a5587c27980de8c1318ece0
  | 7, 9 => 0x9a6399a10699e1439a149994309d05080e54c66506e643a460258394dc20972632090f970390e420
  | 7, 10 => 0x876395122b7113187a5d8ee39258200823a0f8209ac828e51d8e1e51815c6250f8e905208969aa33
  | 7, 11 => 0x80200e5df988f0900e08ca2d3b66f080e59ba4b9b4394b5630e57350ce688a3e8826c0e4de9705d
  | 7, 12 => 0x8aced87cdc8f0e69b4399ad308d1c69723a4b63d8ee604ee709163a3d65d43c20481125196397105
  | 7, 13 => 0x92e218f82777e3036512980bf209554c8399ce449bd529ca1e9c43977d129b2299b5731d552395da
  | 7, 14 => 0x77d0a208202fc1b4f0d90fa7608020519d30e42088566789df98a4b9a93c414e04ca399d6749365c
  | 7, 15 => 0x850d908214481df9b27540820882779c4e54082077d209ba686add78c90f90520474ff981c66aa6e
  | 7, 16 => 0x95d3720a4f3d65550e2309d6306d0a36039381aa0826d3c10508112912544161c09e2009d3120820
  | 7, 17 => 0x938279e439796143bd0a97e1e0f6775a1310b26d09cf58763a890ef44a2d7290698082080ef9e0f0
  | 7, 18 => 0x6c54388ced975050e64f90e7b3be5c209123a61f77c200e654878ed94c396a27a920276a2148d420
  | 7, 19 => 0x8a839976600e6300e5523bc3958c60180399b0396a8208e90f851689f4dc789632082037a7c54a5b
  | 7, 20 => 0x47621924274dc209e67f081028e563081ab208273b4e67fdc98fde287e5c8aa7e8a96f9708288563
  | 7, 21 => 0x4fa246263509c20080f02093c0e5ff5be1450c82409d70e4208dce544a34382149c6805109639264
  | 7, 22 => 0x44a1f768e6895da0f4efa08399e83e3993b7883e8cc5d3d63a4c5689e4de5b4a09c8bf6261da0530
  | 7, 23 => 0x90e2d0e50585027a0839a1620719440e6400e4204762090ce939020080821803e8b82088082a1283
  | 7, 24 => 0xa22623c1f60e6450802c0e4968d4393d4dc4de62a1cdc0e4f08d6837101ba190d1d63e1810a3c11d
  | 7, 25 => 0x3c12006e1e105e2912439902787a424156d3d50a09dc6058d976a149723c882884283506c8295cf5
  | 7, 26 => 0x1690fa0a3e3608225a393b5469f28a3bcf5a26493be1e87a5c081444366d6aa820802075e5b6a944
  | 7, 27 => 0x548204ecf00e49608096080270e4f53be258acd9970398d8d93661e894ef43daa4f0f088226a2cf0
  | 7, 28 => 0xe496a3146718e56ace95bd0f96ce025820518f593d4450e3441944510e68e56a872524bd1d2590f
  | 7, 29 => 0x51a370e6240e68a8e4394190a44a8e4f1440810a4358797096879463b6417f1127190f8ea8d2595c
  | 7, 30 => 0xe537921430e4ed79614449638de4f510270e427182378d4270810244a62a2a3406c27a3cce87e55
  | 7, 31 => 0x8a8829702097a1494e60875434763a390dc09e730e6270fa503b4e695260998e65165c415d792506
  | 7, 32 => 0xa30ed4f0f0258e6556724be857265d9ea369da308b690905e2a30e60e4ef8c88242a853bd504b690
  | 7, 33 => 0x3988251a825b65750cef0e56d7969109c398b54550e3c0e4d197ced8a94e77e67082468b45d09c39
  | 7, 34 => 0x4b625428ed25820308ef9ba2e080ef895df9742048020a2e4c8a94309e3a42a2b905e206d3748239
  | 7, 35 => 0xa20ed434f08851d719ca25a883a5204b5128f16d97e14a158ea4e8d4c65339620a49df9428534475
  | 7, 36 => 0x8c1c687a6d9d075080278ea32372528c10a4156f5165176e64548ef3d439930395b546819d389e2b
  | 7, 37 => 0x106628893c5c22677dd70588294946339b177e1f09cd17893106d3251a3c878394c67c0e5df988ef
  | 7, 38 => 0x480e20e4bf6c4ef20a2943d1d8f9024ca408c2210801b09d1d9e4279f2069752f0f5469517398260
  | 7, 39 => 0x2fcde975060e50a5a0e53be602597388c3e6a9ff0f8390812d55496796214c16f58d379802716a2a
  | 7, 40 => 0x9d8206a0bfa5a483bced92cef2092d77d463829598a29418398f90a20a946aa4058ce644a664745d
  | 7, 41 => 0x37a143be2546e43419128c297510d95c244670204153e082236a8ce4183925a3798e2a4c23c0e420
  | 7, 42 => 0x8a8c2259df414e085027970e0975709e8d9879063bcd909cf518168a06799a26f3b6130e6304751b
  | 7, 43 => 0x9c8225827795e23094455439789e2a615f9322d94d5d880279d9664c90f948e6a594450cef8861d
  | 7, 44 => 0x789024ca7750c3d4f8273d679182754763009cdc8803995a8b25a219d13c3c1d7938968a61e3654e
  | 7, 45 => 0x572533d6680e4274d21e8e839209898f8ed09e99518756a94450ddf3c1058aa1b2fe5c4153709d63
  | 7, 46 => 0x82448d8e44742087a385cdff09d6d0e42043e3c364f5a20759a0ce8e8390e6889291d788d348214
  | 7, 47 => 0x415468726d43e5d30a254f1a88f82043c3987d4409e3a0826d09c272589681a5c0e49608020a6912
  | 7, 48 => 0xe66b0b10d87a398b66f8ce9c4ee4625a06a6d4641a389914c9b4d94c89643e3a3bc27554ce399e2
  | 7, 49 => 0x9e63243d129065e8a860a5e26208e66aa255723b208de5103d8e9468d9449763e939c6a28960b289
  | 7, 50 => 0x82259b67537a45920de3a69d8e8c290e338d931972212596643e141822a935df339c68b4ef25955
  | 7, 51 => 0x481940e6399a0ce8c22f8729f98232510e697a38380828bc204c4554c68ca0e3e8ec398513109e9e
  | 7, 52 => 0x8f8e02082739a5c0810a94620a8248948209159c475c64bcef8d6535985a9b8275a02008289980e4
  | 7, 53 => 0x5565850c20474ef481123c0d8971877196f208d13c2569d10f59a5c4803958e2a4b65b8de4c9263a
  | 7, 54 => 0xa09065169920a2d46cef87a5794a2a42860972600e68d851870f8f59364c20a413716d875e60e4f5
  | 7, 55 => 0x8865746de2080e5381448e52051a4ca56607182798a6d91c390e58043c39081326242077cdc8b65b
  | 7, 56 => 0x718208e4de0e475a123b96082a225c382873bd4e381df511e290626209879a96608225481438f8e4
  | 7, 57 => 0x33946416499b54471a6044aa1970419803978946448e68cc962082044963081438854696082788e6
  | 7, 58 => 0x6493e09e30434398f6600e639208ed8fce6a1d050823b4150d3951d9a8203b66f9e5c9970ef4bc3d
  | 7, 59 => 0x364ed3a4e699a772093c9d4de9bd52980969cd305543990e2209ce68ca6c366458de8996dae50d20
  | 7, 60 => 0x82406aa2d61e2e77c2008220209733bde578a3f5c0d850d1d5182777c7581a8d58e40259870e439
  | 7, 61 => 0x2824f91e3da8e6f4b6494c21495cf506ce509c204b67540a8d4bce0080d90f6a24b4f0475439c482
  | 7, 62 => 0x8f163364209a02046e1e78a848785a788f009de25e0398a4f071a250822b174bf0e62a3b5aa36264
  | 7, 63 => 0x81df0e63409d45258964dea5a902009dc43922077d053c23993226415df4743997da83d43951132
  | 7, 64 => 0xa2c279f1e2080bf4de2a0e4272083d980f0975469382020a254a2143bcdc5110f92860945430b1df
  | 7, 65 => 0x4dea687a2153a145be9c1d563a2662570604f22a4142789a3636096364d8a0cf52592d4756342a46
  | 7, 66 => 0xe6488de6a50cefa2e5d7fce63948209d0a929437fea78d4c241a3462439282034742790e424ca60
  | 7, 67 => 0x23a7f282511063450f3662e429df3bc2099255
  | 8, 0 => 0xaa62a25aadabeae082abab61dab2ab25a8e0810a4ca83aaa998c28e4de2aaa6a885096180209a839
  | 8, 1 => 0xa0e3b850828761da22140e6b1ab2aeaae99876b1080208ea1d3beb097020aa839a3a3b4ca6aab68e
  | 8, 2 => 0xa3a8e8fa83ad039850e6a2039a226d8a0e68feada66b39aab008112ac66a8c2288ee6aa6628082b2
  | 8, 3 => 0x8faaf8eeb185020adaa909eaea1a99ab0969b68e9728e20a258ec9625a8e9b512ad2aead6b38768e
  | 8, 4 => 0xade1d4c912abe998ea3baa2b68eeb339ab325aada1aa9adeaeac6ac0e6af09e8e8965cac299182b3
  | 8, 5 => 0x8eeb6aaaababaa825a14876b2ac6a9a3820ad230852a80e63b20a3ba1ab3aa69908214aaa1485214
  | 8, 6 => 0xa2299a202025a14a3a888eea88a0969aa99ac2aeadaa989496ac6148c0208763b8a0e5a3a8609e28
  | 8, 7 => 0xac2b2ad5128a11287439a0e140e6b3ac420aa0e609e149721daae8eab214ab6afab68eaa2a9a0eb3
  | 8, 8 => 0xac61dac02025a1da6688874e9aaa3baaab0ac2b43bea9aaa8e8a2aaaaea944aa98a839ac512aaeab
  | 8, 9 => 0x874208ece5a0eaf852b7a0eaaaa283a1ab4852a925aa9a1ab7abc209a8e6a3a8e9aaa80823b9a882
  | 8, 10 => 0xab2b40e6b7ab614ac420ad896aba28abc8239a83a1ab118020ad2b22582020932ab23e9aaad9b68e
  | 8, 11 => 0x87427080efaae8e8eeaa8ee3b09c20abeb7a0eae39aa90e420aa68e44820aaab2a3a2a25896adeb7
  | 8, 12 => 0x97299ab820a22b38c214ace1425a3baac828eeb0852b2850bfabe149a839ab8203a65cab2998ee8e
  | 8, 13 => 0x8feb542a1dadab639ab38c23e39688082b64de868c0209b6b1a1a14ac2b0a1aad8523f0e496ab283
  | 8, 14 => 0x9e14aa21d0e439adc2787688adab1aaaab87614876b4ac0efaa6a9a6686ad62aaa6adab2a9aa6ab
  | 8, 15 => 0x8ee14ad2b0182adade14ad23a876830e6a8082b70e439aae8e25a88aa6303bead39a6aac26a87427
  | 8, 16 => 0x9a827ac4e64de3babeaba3912adaae8a21485230a1a3f8ee8e082b18763a09c96a221408214adc39
  | 8, 17 => 0x85039a39123bc82ac2b709e25aceb2a20603a63b09ea9ab2b03beab09e8e8a060428968ea99896b7
  | 8, 18 => 0xa0c278ee3b398e625a8e258208525cabab439420ab896adeb7a3a8e082b4aae3b0e6b4082b497288
  | 8, 19 => 0xaa13709eb3aa2b3aba14a20e9082afaa69939a6a0e439abeafada3b852b4a6699aa6ae972868eeae
  | 8, 20 => 0x8fe28abc208c2aaaca1dab6b7aca86258e6aa6b32fc20ab2af852b3aca2844aa908020ab214972ac
  | 8, 21 => 0x44aa8876140e628ad09687420a0eaaac420aa6b58eeac9a8ef448960821d8ec20ade1d
  | 9, 0 => 0x39912398e6398e6850e6448e64491244a14398e639820398e644a14850e608112399120811244912
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 5 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 6 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 7 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 8 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 9 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 10 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 11 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 12 => checkCutEntry dom_27 roots_27 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 20 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 20 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 99 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 99 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 351 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 351 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 381 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 381 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 110 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 110 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 15 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (18380878069797865523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129179__k11_aux

theorem PEqualNP.Outside.V_meta_129179__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18380878069797865523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18380878069797865523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129179__k11_aux.upper, PEqualNP.Outside.V_meta_129179__k11_aux.lower⟩
