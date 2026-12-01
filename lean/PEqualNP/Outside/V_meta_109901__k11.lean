import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109901__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcccc0000cc00000000000000ffffffffcccc0000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffcccc0000ee00000000000000ffffffffcccc0000ee00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a00000fa000000f0000000fffffffff0a00000fa000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffccc0000fc000000f0000000fffffffffccc0000fc000000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcec0000fe000000f0000000fffffffffcec0000fe000000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (26, 58), (26, 90), (32, 96), (34, 98), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (64, 96), (66, 82), (66, 98), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120)]
def r1sG : List Nat := [18, 26, 26, 32, 34, 40, 42, 42, 48, 50, 50, 56, 56, 64, 66, 66, 72, 74, 74, 80, 80, 88, 88]
def r2sG : List Nat := [82, 58, 90, 96, 98, 104, 58, 106, 112, 58, 114, 58, 120, 96, 82, 98, 104, 90, 106, 82, 112, 90, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544689111648, 81476238073938]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5820cea5
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280004040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000140014001400140014001400140014020200000202000002020000020200005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0f8386c6d7003ff19c639800303ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3d2fa3aeced7ab7ff59c6b9952723fff5bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 57), (56, 58), (56, 120), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121)]
def r1sG : List Nat := [18, 19, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 56, 56, 56, 64, 65, 66, 66, 67, 67, 72, 73, 74, 74, 75, 75, 80, 80, 81, 81, 88, 88, 89, 89]
def r2sG : List Nat := [82, 83, 57, 58, 90, 59, 91, 96, 97, 98, 99, 104, 57, 105, 58, 106, 59, 107, 112, 57, 113, 58, 114, 59, 115, 57, 58, 120, 96, 97, 82, 98, 83, 99, 104, 105, 90, 106, 91, 107, 82, 112, 83, 113, 90, 120, 91, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [45462685635168, 82683140595794, 97973442338898, 98042482155577, 61690112201274, 81544707520864, 73886781290848]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 5
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbb366a0c895830fc7ac623c43a117fb728ca7545
  | 6, 0 => 0xd717d1f4d2ab8fe4cd1a0691a8c1c4c792263c097663a0f6599af9dd569c0c2d41e4e9c03536a42f20203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f0000000f0000000f000000c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000e000e000e000e000e000e000e000e00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0f000f000f000f003030303030303030303030303030303f000f000f000f000f000f000f000f00e0e00000e0e00000e0e00000e0e0000f0f0f0f000000000f000f0000000000f0f00000f0f00000f0000000f000000
  | 0, 2 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0000f0f00000f0f00000f0f00000f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef000f00000000000f000f0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x45a82051a4250291012814873140a4188205
  | 6, 0, 0 => 0x2841ac25620d6198188b09640620d662818835c420620e01281883384a061ac25781883095c0620da1281883595806
  | 7, 0, 0 => 0x83584a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000e00007c000001e0007bcccb219b356600000fffff80ff000ffc007fc0f80003f07c00f3c1e3c67bfffff0000000
  | 0, 1 => 0xfffff000007f0f03f1fc0783fffffe03f87cff0c3e1c3984f0fc0e03f87ccc0001f8007f00000e03f800ff000e00007c
  | 0, 2 => 0xffffffffffff19b356600fff003ff80ccfbe1fbf77f00000e03f800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0500ea9507c555145e1407bcccb239b3566aaaebfffffacff514ffd507fd0f806abf07c55f3c5e3c67bfffff956afd3
  | 0, 1 => 0x5551400000530f03f1540783ffffffffffffaa0c3a1c3984f0fc0eabf87cdd5147f9507faaaebfffffacff514ffd507f
  | 0, 2 => 0x6a9502cfffffbdfbff700aeb002af80ddfbe7fbf77fa0ac0eabf82c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x92d30b51
  | 6, 0 => 0xb25c85777dacd9be60d528e8595bf14b00801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (21, 29), (21, 85), (24, 28), (25, 29), (25, 57), (32, 96), (33, 97), (36, 100), (37, 101), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 57), (56, 60), (56, 120), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (84, 85), (84, 92), (84, 116), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 21, 24, 25, 25, 32, 33, 36, 37, 40, 41, 41, 44, 44, 45, 45, 48, 49, 49, 52, 52, 53, 53, 56, 56, 56, 64, 65, 68, 69, 69, 72, 73, 76, 76, 77, 77, 80, 81, 81, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [28, 29, 28, 29, 85, 28, 29, 57, 96, 97, 100, 101, 104, 57, 105, 60, 108, 61, 109, 112, 57, 113, 60, 116, 61, 117, 57, 60, 120, 96, 97, 100, 85, 101, 104, 105, 92, 108, 93, 109, 112, 85, 113, 85, 92, 116, 92, 120, 93, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [98085579284537]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffc03ff001ff800fcf03f0701fc38c38f383c78c1fc1b2d0cd9ab6bffffe0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa96bbfffffe03ff511ffaa0fff43f0755fc3bd7af38bc78c7fc3b2d1cd9ab6bfffff2ad5f10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (18, 82), (20, 28), (22, 30), (22, 86), (24, 28), (26, 30), (26, 58), (26, 90), (32, 96), (34, 98), (36, 100), (38, 102), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (64, 96), (66, 82), (66, 98), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 22, 24, 26, 26, 26, 32, 34, 36, 38, 40, 42, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 64, 66, 66, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [28, 30, 82, 28, 30, 86, 28, 30, 58, 90, 96, 98, 100, 102, 104, 58, 106, 60, 108, 62, 110, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 96, 82, 98, 100, 86, 102, 104, 90, 106, 92, 108, 94, 110, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [81544689111648, 61805994056762, 85994608812114, 28786181300282]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3ff12003
  | 6, 0 => 0xfb022fceef1d8f74d37497c977c76deb74fd95824900c2cb31348069
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888955540001555400015554000155540002a802a802a802a802a802a802a802a8055555555000000005555555500000000aa000000aa000000aa000000aa00000141414141414141414141414141414142222000022220000222200002222000055555555555555550000000000000000
  | 0, 1 => 0x5500550055005500550055005500550000aaaa0000aaaa0000aaaa0000aaaa4444444444444444444444444444444400000002aaaaaaa800000002aaaaaaa80000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4627c064527b064652a066527906463270684652764652106
  | 7, 0, 0 => 0x4652706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcdb0cd9abb6ff0007fe003fce0fe0701fc3c3000007ffffc00e0000700003c01cf1c0f1e303b000000cc003b4fffff80000000
  | 0, 1 => 0x1f01f8fe03c3c00fff801ffc03ff324f3265449fffff800003ff000007fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25cdb1cd9abb6ff5497fea83ffe8fe0755fc3db92ab6fffffd00e8540754a83db5cf1c2f1e30fb254491cc883b6fffffcab57e24
  | 0, 1 => 0x1701f8aa03c2400ab680157c00da324e32654496d549000002ff00000354a81db
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 5 => 1
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x638ee182
  | 6, 0 => 0xf1c05751c9dcc0d1989b570114e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (14, 30), (15, 31), (18, 82), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 28), (25, 29), (25, 57), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 58), (56, 60), (56, 120), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 112), (81, 83), (81, 85), (81, 113), (84, 85), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 56, 64, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 84, 84, 84, 84, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [28, 29, 30, 31, 82, 83, 28, 29, 85, 30, 86, 31, 87, 28, 29, 57, 30, 58, 90, 31, 59, 91, 96, 97, 98, 99, 100, 101, 102, 103, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 58, 60, 120, 96, 97, 82, 98, 83, 99, 100, 85, 101, 86, 102, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 112, 83, 85, 113, 85, 86, 92, 116, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x3ffffffffffffffffffffffffff
def pool6G : List Nat := [92742172089429, 87063738798688, 61810289220665, 87098432184405, 61690112201274, 29924448297017, 98093216439381, 97973442338898, 29890004672570, 78302344125522, 76094394481248, 81544707520864, 30026906755154, 61690030153785, 87098432315986, 98051140244025, 77198200617312, 85994625655122, 87063740496224, 73886781290848]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 170
  | 7 => 1486
  | 8 => 900
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xee3a4dcfc526f798b3adb976582ebe3d42ac08d7
  | 6, 0 => 0x4cc88b5f4cbe16c74a722e714a11cd2849ef422d480418d047bf107e452e3c1843fb3d234320af3f4305c2944268dc2541e345214032a0023f34e5bf3ecbe3993d6d9c853d6c03733d3eb9ae3b690aea3b2d41d03a6b58ee38e01f0b3701c37132836c81322fb6c430ead0852feb021e2e69cbf72df728ae2b6109312afe22fe2a7177792906487f280315b124d79c6423aac0902273418220e0b26120c68e731e7267fe1baf07a91b77dd1e1a9ad2151a3c22a31a256704195996b6192c96da17f6bf5a17d72e37164637a3125e73851231826e0eac400a0e80d39c0c12bc6e0b6be2ea09a59db908842f7207ea117406f496e506589d0803eb20ac01b1e652
  | 6, 1 => 0xc11ed75abfe663bdbfd490a2be1ad835bd5faf15bd58f4f8b96108cfb8eec056b8aec7cab8a7fa51b7b98f21b2e9cdd0b1c02771b03e0186afd1ab94a8fc8a53a79a13fba5954f23a52cc1aba24ce6e59e6590489dec5c3a9be9def69bcc4e0f9b9f7c389a94ac4e97d6569897476e2e95d35e0f95ce396d93f5f8a593950a31936c056a92de9319909a0fcc8e2e7a098cdb9e198b4de29d890e09fe885e3c498763092e86573c92839b92ee7f29bbc97cdd94a77a75647d797fe9ee789afcba756cf263742dc2697009635a6bbe70c5677234e0642cdafe5e5b84b95a9784d559a3cff5594311d456500f7654320ca653ace19a529e7f4c51291b5e4e673fe4
  | 6, 2 => 0xfe49c92bfdd5a8a1f82de661f5d78a13f5a5500bf52de24af35551d1f0de5299ef68e7b0eea976f8ec6da65cea4c6719e839ab62e7ac0757e704dad0e451d096e2f4c0f1e08d4bfcdf4548b4df1f1ac5ddb95492dbd89dc3dba9baecd9a7cbd6d8746a21d7c5639fd24783b5d10ed3a8cec74ef5cea03bfdc9439cb4c89b2f05c7e005e5c7adde4ac75b8147c6bd5fafc68e7cd8c405e489c3285121c1dc8805c18e893ec179a1d2
  | 7, 0 => 0x9e8b8d709ab03ee098f4acd08ff05a508b4d95c08b20ca8089a90f10894db8b0891d3ec087b508f0877c8980858b50d0854b3340802870e07dca6b807c502a807afb533077389c2076cf04a0755a699072f7f9a0703f3cf06eb86ba06e6a5af06cb4f9005f64e7405b0d54a0593684105566afd049c212e045ad59204149159040352d803f8ce1903d7999b03ab2eb5034829b80313334202ff5ee202f837d302f6ee5302ed7fe902d6b59702c3a51a02c0323a02af43b60298add0025be685023d17c10209e45301d9bbc601c1d4af01c0a2e701adefc00173efe301701e9d016eee09015a83ea0151c799010c7b6f0104198300ee7a9a005c8f530033ea5b
  | 7, 1 => 0x16f4d72516af9674166030cc165ad6cc163d581915e7beba15c96317158ea45c1488b2a11471dec9145506421443a93314019ef313db80c413cca60e13b0aa6913a69426137d159a13675ed81335302c130fd46b13029028124f981e122b43041217d218120d0f3e11af082f119c0cd8113ef7131129b4bb10d0e74110711859101631ce0fc744db0fc21ad20fa5401f0f8507840f2360c70eda3acc0e977a600e6fa2b50e6ee7500e657e930e3a65150e150fb00d3044cc0d1cb5990cb1462a0c451f2e0c33e2950bda75390bb16cc90b802fe30b57091d0b4e86960b4507a70b37ca880a91bd830a7485a10a67eaaf0a5779500a35e04f0a15f3e709f56c9e
  | 7, 2 => 0x20ae5540208cfc252086e9f0205f05c3205b4efb20312733200418631fca32a51fb56d7a1f951b0b1f83d1e61f5c86281efb0e661e6a2cb51e4bb9171e40eba91e26eaf61d34a59c1cf51ab41cbc460c1caf01861cadccc41c71e4881c67affa1c402d061c2ddfdb1c1edb651c1b4f211c135e181c072f171bd7173a1bcad3701bb37d8c1b5a390f1b56186d1b4ae3291b1e071b1b1bdf051ae869901ad32a771a8af6b41a82b8fc1a3925dd19f6988819f11f4919a4fbc219a3b79719011df918e4ea4e1885cd541874ded0185e48ea185335d217f3691517b81d9317ac946717a6ddae179f56e01776e90c175e0d31175808f01749637517319cfa17219a4d
  | 7, 3 => 0x2b57f9062b4175362b40d7532b3be98d2aff62512ae907422abb391d2aacedf72a71b0ff2a6230c02a5c92ff2a23f4e029ffda8d29e34875296c0c4f29018c1128f4c9af28e7344628c82b4228c747de28a985ec28a5e6ce2899f5ac2891e9e22879f2b5278b7ca5278056112763609f274327e3272ca48626c083d6267a268c2604191425c134f6259602d1258993a2255e07d7254128a7252dcab1251c576524c6e28524b2ba8124a7126b249ed59223daaaca23aa1506234d7525233f98fe233bb58922ee679722de9fba22bed46022b4a6cf22776461226e5fe4222105b121f97daf21af3d442192358f2174f911216f5119212fed4420d44a1520c11e66
  | 7, 4 => 0x36b1bf2b36ae2358365c1b033652973f36269e4a3621d650362166ce3582d567352a871634c0a98034b1ebf23489fd6b347ab70e3441319e3416267d33a2557d33a0c5fd3382ae1f334882123315346132f3eeb732d8423c32d37e4c32bdc41632b82aad328181fc327dfa05327d376f320abe7131e4767f31db9e16311bb38730f8a76830cb4cad30c187483096061d3029bc5c2fde5ea72f929ca02f54374e2f4f3ae72f3605002ee22eff2ea2529b2e36f3962e30869a2e2d98992e1b004c2e08965c2dcef4e22da842c72d8fa4172d84f1f12d7e1fcd2d2404f52cf997152cd3970b2cc663a72cbc75032c5edd722c46766c2bb254ba2b895bc02b87e973
  | 7, 5 => 0x42308009421a610e41ee1c4e41dca50e4160afa84128b85840e77b5b4080d437407c882140777f624073459e406732c9405a00c3404389863f66c3a93f61959f3f2e5e1d3f0ca2f23f0028873ed3e4373ea0d5ee3e64f3fa3e5784fc3e466f023e43a00d3e0eeced3dfc73db3df1af803dbcd7213d6d90453d45f12b3d306db33d2edc593d0b30453cf23fa03cabcc2d3c8b15413c763adf3c0b48e53bdd40a63b8dcaae3b4f2ebc3af7f12a3ae77a163acedbae3a6769953a24e7783a12801f39d4aad9399419c3395d73d2393dcc74390150a33878e26b386169bc382b94ce380bdca037ed4d1737d726b937754f5e373c43c53734ec3337246ae436e058d8
  | 7, 6 => 0x4d9dd3c94d9b1f0e4d974eeb4d6c88044d5727714d4045134d11f1314ce1574a4cdeec904cb0d6d94cafc42b4ca055284c5cf5284c44d5cc4c37c6724c1cf3cc4bf7bf074bec6c984be9b81f4b96cca04b8ca2ce4b4d97c54b1f58a54afb74aa4af7ca634a80849f4a77870c4a1e2fb049ddea4d49dd75b749c2e741494dc8ea491384b748e36a4a4891a86948471d16480d3d374800f8fb47ea749447b536f447a038ad472c79c2472b46ac46ab16ab466de167464014534611317c45cf858c4598f8e7455f45b645553f8844c5664a44a53e48446036eb4434ab20434e2aa4432582244320f68d42bf322f428bfec1427afdc5426d23c9425cbab84234e402
  | 7, 7 => 0x59d13eaa59b0721d5998ce0d59418e1e582e95fb57ef206b57df5c5557b3b768572a3662571f670657105f8757070c4f56d92d1d56d2f67356b3e7e0569d4a9c56887ab055eca32755cf124055a240695596417f556ef3b3554ca5bc5540c7ae54ff352254c5c3a154adaf955497707f54907275547bea585476faa35462dc165410e65d540329cf53f2f23453e2c52953ba0d8353b74a9a5342b96e533f520a5336fdd7530a146a527fbf775205269551faa84251d91ac9518db77e517d032a512a4ed85127d968510e3f3a5091884c507963dd4fd0fd9e4f85a9594f52bb704f475a144ed5f4fa4e3532564e04f6154decb0a84deb8f024dcfdff64dce6082
  | 7, 8 => 0x62edcbef62e9a1cf62e8ab4962e8142262b8b0a9627501436236c44d622700646205ebd86200f11861f799d661f330ba61c4ca0961b207b261534d43610e0eaf6107235260c2b5c860ac542c607aee0f606b45c56036b9166026668c601628c45fbd65735f0410315f02e4255ed58aa55ea905645e83809f5e7a70745e70166b5e2af37d5e21f32a5e0501665dfd2e695dfc7ba45dbf7c615db06e0b5d9bce225d85382e5d5c93365d557ca95d448e255d2df83f5d2ad4825d2a089a5d095db55cc5affb5c6f7e7f5c6f06355c5971995c26b2935be9bf4c5be1c1aa5bc1c96e5ae63bb05a9addfb5a659f515a5679105a4f1bf45a3f1ea55a25d20559d31240
  | 7, 9 => 0x6ec677196ea37a076e93a4626e7d88a06e6c0d696e3b7b5f6e295eb96dd475796d97da976d7311ac6d4f5a716d3009026cfe579d6cf2dada6cf2899a6cec92016c1d2efc6b828e3b6b7f01cc6b4ae2e26b47c2456b12ba756af397156adf05166acca3e36ac05b686ab70fe66a9685666a7750716a5d6d8d6a5568536a40c5b76a09992e69d17f0b69944ca76931d89668f996fa68da98a768d99ab168c8a28a68afb5526897b12f68493ead683716da67ae4f0f67626fc1675cdf696747949567429e4466c92d0466545b9665f834e665a3f96a653b971b6522b22b64e7d4c564bba932647780eb6451957a6403b65763d7187c637cb3906368653463424cdf
  | 7, 10 => 0x78a92ffc785591a8783dceec7818316777f3687c77f2e21577be71ec77b05fd2776d562d775bb9297747599876f2570576b425d4768628ac76497d337635c75675eb62dc75b65fd375a999bc758df98c7570a549753cd87c74ffc07c74d11cd374ca009b747e9d50743ee0ce7431324573f21ba573dba24373760925736600f4735aef7773528da17347d38f72f1848772bd88f7727c2282725d1312725cb80172395a8871f0a60171bb6861715faa2e715f0c54713c407e7131f8f070f9077f70f0696570ec57cc70b1481870abd6ca709007b3708c04e0706e710570607915705a60a2703d20ac702138a77014b70e6fc74e8e6f61bd9c6f0d31046ed9ebf3
  | 7, 11 => 0x82649a208255a15a8215a08081e2ca1681d3c32f81c1eef5816145a2815e45788159c9f0813bbc6e80b06233809a223980761e00803e2e71801ede117f9565377f570ff07f4cf4837f4a576b7f0d5c5f7ebd748f7eb189157eaf71887df65ff57de9c7417dd0fff87dadb6747d86201f7d7f39fa7d71db577d475ee27d2b15527d0d2faf7d0061bb7cd4847c7c5a822b7c4cb60f7c24a0287c06d0a07c049b887bf5e21c7bdf4c367bce67de7bb24fc07b92d5907b7c66037b6994847b4e07a07b2246947b205a2c7ad042277ac958e87a9af9cf7a43d35479fba61679f31e18799058d5796f7775795538f87923b56e78dfec1578c5b32378bfb35978adaf3c
  | 7, 12 => 0x8d321c798d31ab898ce6217b8cbb457b8cafb00e8c492e8e8c0fcc978be6761c8b7186288b41456d8b313f378b1197d98ac96ee18aa6c8a88a9f34e18a4cadd08a3541e589f3052f898c180c894eb3d1892ffc6e88dc4f8288ca132688b09445886a1e11884a06e78822531b880cee86880948ff87ef607b87c5dd0987bd0df287bc1b07878ee184875cc5a7875bae168754db4c872c744a8715f0ed86b926c88698f625865fa3068645f255861c2e0f85fcbcd385d9911b85d7c70785ad787d858946428550838c852758b684e4168c848f9194847892e484554d6183fe0d7283b3d10983af0ef9836042e583420aeb8327345183134f6282e6b648829df336
  | 7, 13 => 0x9a1ae87b99d39a8b99c3a88c999572f6993a6305991a769d98ef21e698d7655998d1428798a7d2229886f9ef987ee2109841accc979d3146979656a296ec295d96c9855e96c8486895f68762957ed42b95738f3a956579cb949cb6d394750ca294640375946084ed93aa900792f47ab592cbdb9a92a543ce926ace639267466c9248a4349247986191eef7d391e919b991c827d091c014fc91945fd9917a4b4e913362cd912e8947912ca47d9113a2ba9110daea90c20f4b907799548f4736618f156fc48f0e14ce8ef38f198eea1bbb8ee289038ed7b53c8ec1da9f8eb24bdd8e8f31768e7adc4b8e6ecb168e2367cb8e112fb38d4523778d44168d8d32f147
  | 7, 14 => 0xa44f2b4aa44775c2a443ff5ca401d783a3d3bf86a378b4b9a357bc29a32828f2a2d4b0bba2c9a55ca2af6169a2754b28a26cdf26a26ac3ada23c6f93a1d88848a1d567b1a1c4a359a1bba7cca0c6f477a0c698b2a0801229a02cd5ed9ffc2c029ff826e09fb7ebb69f7e5b969f73db939ef5ef599ef5815a9ed032089eb668fa9e88e1079e5494c79e2701e89e18a1319e176ecb9e0b91d79df4e16f9dede79d9dbd96649d8b78239d56dcac9d1992669cf785229cdb8c079cbc98229ca0039b9c8253ef9c5450049bab27c59b7d68289b7673659b0ebf049b0985389af5a81a9ab5ef7f9a9c48d39a94ac4e9a90102d9a552cae9a53094c9a4351489a383f6a
  | 7, 15 => 0xaf30a67baec80526ae999dc1ae500f21ae322b3fae1cc239adf88a58adc0bf04ad977fb2ad5e4d20ad06c62facc838f7acabc3d2aca577b9ac9d4b7eac65e7a8ac5bd2c7ac124d99abb50135aba17a17ab915a7fab443c5aab392a54aafffa6caae116caaa9420a4aa5056b2aa1d5a1caa0b4670aa06d6bfa9f31830a9e134e3a9db4af4a98b533fa96e0869a96babe1a95088d8a92d2baba92d13a9a8dbced6a8b2df49a8a6c1d8a830697da82e5aaba783613da74ba7daa6f4aca9a6d67604a699e0a7a681b707a66ecf14a6572f44a6572dcea640357ba638dc61a62644baa58ed908a51066fda4dddfcfa4d55030a4d3afe8a497090fa49337c9a450281b
  | 7, 16 => 0xb966b376b94cd0e8b9375b9fb8d73c9cb89a4bd5b874fc83b84bc6d0b846c6edb845b87ab8327a40b7f8275db7f81430b7dea3f0b7d86cd2b7ae08a2b78e6097b777c4cfb754e947b72c1aa2b6d3c395b6c11026b67b7475b63c00ebb5c9bb84b5a4d64fb5a174f8b57b861fb56e394bb55bb435b5582c3eb530286ab4e46663b48743cdb4098ec8b3ec02b1b3dd09e5b3dc40a1b3370593b32718a8b2f71c90b2df2d80b29ae7e9b2855cf6b2754e97b26f6bf1b230aa92b22ba021b2115aa0b2050e1db203ce36b1c24a7fb17be717b13fee63b11c225ab0b93c27b09778cab096b845afddf874afa095e0af9c5338af95b2a8af78afc3af750a15af5c0aa0
  | 7, 17 => 0xc59b4121c56ea71bc56630fac55a2346c5464492c537b917c5330afec53154c8c52ebadcc4ffd09cc43be9b6c4198dc8c3e25d53c3aba13ac356a77fc31dbbbfc2f55353c2c60f4ac2c02331c285137dc26b814cc22dd38ec22a08b0c1e6d52bc1e4520dc1dcdf04c19d24fac18604b2c16f202fc0f75b16c05b6139c057779fc047c27ec033dd35bfcc71d9bf96f89dbf6b2baebf3df1fabf33a383bf2e94b3bf16cc31be642babbe4758f3be3fb74cbe006b84bdb05b7abda6d551bd7d5e91bd0af0f5bc53f60abc346a2ebc21c0afbc0d8811bbc864ccbb34bab4bb3418a8bace1b3bbac6341ebaae640cba567d41ba286b0cba2541ddb9b17a84b9821a74
  | 7, 18 => 0xd1b12bfdd1a4b4c8d16bcd99d144a0a0d130158dd10ed3a8d0f9b3c2d09a947fd066fb3cd02cc86ad02833bad024ef3bcfeefdebcfcce651cfb91ec9cf363497cf06dcc6cf007eb0cefcf6b9ce860bb7ce4da72fce2d735ace143b7dcdefde81cded8847cde4a846cdd53e1bcdd1fc9ccdcaa175cdb84aa7cd3d5fe9cd37f8cbcd274301ccf20270ccf1fc32cc9ce5a2cc88d239cc5c9d4fcc478247cbb81a26cb64243acb214f4fcac3a190ca3f92b3c9f7080bc9bb3a42c94813a0c945605bc91b24fdc8bc9a67c89041a3c86f33eac861f688c7d6f5bac7adb006c79e39aac77d6521c6e1bd74c6db6c58c6b2796bc68e7cd8c67ed741c61e73d1c5c6048c
  | 7, 19 => 0xdd41dc4add1950dedd18b4c9dcc2863adc7605b3dc730046dc4734e7dc2eb288dc198727dbf01d07dbef145fdbdf2e83dbbbd8b2dbb49797dba99926db8b9fa6db57c61adb503990dae8fa02dac952a4dac56bb6daa84752da706628da39738fd9ec8cf9d9c35ebfd969bdaed944bbf7d8f92d75d80d0d3dd803b2e6d7f2c462d7dc2e7cd79fc674d74b9fccd739dc77d7244ef1d71d3c72d6f70c71d682427ad64c5e49d633f60ad61ca357d600bbaed600ba5dd46a1c4fd43ee6d4d42cda16d4149cced40d082cd3e51f19d3e17c61d3cffe8dd39c51fed3984e2ad395ba5ad33e7a6bd32f5b0bd28a48fcd275bea4d240b5b8d2218c4dd202a09cd1d9f268
  | 7, 20 => 0xe7f9ecdfe7d97a98e7c77049e776c717e75a83ace744fa7de734feb3e6e20541e6af0601e69c1567e668c321e65905a8e5d3c32de592816be563cd62e500e72fe4d7559fe4b3fc33e485ba91e4802607e44e0aebe44dda14e43e99c8e3e840e8e3d9d697e3c85480e3aa4360e358905ce3006fe2e2ecde1be2a5312be29b2344e25b2778e2443485e2279065e20e9720e1ab3b5ce1843e2ce1776341e13de105e10476d7e0f8803fe0e9f8b1e08e32fbe062fcdbe03e6615e03222aae02ea024e0277a65e01c9ac7df7e4a35df7551bddf6be908df0dc7fedeea97d0dea88205de92ec96de50faa1dde397fcddbed13bdda7b50cdda632d3dd749ccbdd455094
  | 7, 21 => 0xf4dc7dbaf4cad83af4b52652f4a67251f4959a9af494a606f48dc47df486033af46e1d1ff43e8f12f3a93316f38b7a51f3667e36f33ec79ef3077764f2f19ae5f2f00546f2967310f2840f3ff2536c16f2437fedf2366f09f1efce62f1cff767f1a46b17f1625c11f14e7f90f0ca90eaf0b3f493f0999919f0980234f02a01e2f008d9a9efeb3a30eef4927aeeceda20eeab2706ee9f484bee858cb8ee587d50ee573222edb1d2a7edaa811feda63b9ded853575ed828e9eed4a3ecaed0991efecb0f16cec8630b2ec327af5ec1a5c24ec0c0acfebc656c8eba62559eba35667eb7388ebea5ac554ea4dbb54e9d2a346e9a35f3de95de944e8a85c02e84610d4
  | 7, 22 => 0xfdd433f4fd9c6aa0fd8d0b63fd44abd8fd3cf676fd3b8b21fd1521c2fd0886c5fd022995fcee666cfce5af36fcd3c5d1fcc3d6bdfc792c06fc702532fc6ebbb2fc6db308fc6ba056fc67ec09fc5978d2fc29c4fafbc6e395fb9fd784fb763187fb4c1dc1fb48fb2efb449628fb1b8d44fb0291e7fad055b8facd144efaab7d3ffaa06856fa72eb9afa6d2ca9fa0434e2f9bce6f2f9b12052f9477ba4f8aa079bf87f3635f874c9fbf86e9ce7f8633169f860be5ef85763bff855826cf84907b6f82af933f7f60feef7bcc0f1f7aedcd5f78595cbf76ec7a4f7470b40f6be1b59f6b2d1c5f635287ef617cac1f5d07cd1f5a78aebf57e62f9f4feff73f4dc82a0
  | 7, 23 => 0xfffeb9c9ff797c13ff7515ceff3a73d5ff26c921ff15095efee102d9fedb5971fed01455fec11671feae58c2fe483483fdd85e3dfdd56a8e
  | 8, 0 => 0x13b9b29913b0aa691398ef5013741cbf1344524f13172ba712afea6012859ef0127e0843120d0f3e12034bf411aa665d11a74fbc1134d98b10fb98ac10cf47f71088948f100673930fd78a7a0f5129f60dcb36fc0dc84fe20dadfa5a0d7d6c860c5d09e50c3965cf0bfe0a830b907baf0b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a1983df09b19a3509362f25090539cd07d6e69c07a4118e072f7f9a0703f3cf06b831c806a7e25c06313f630542e9eb0437229603c5ab72039fa6b50335e21d030b9f2e02c61e3b029f3d03021425eb0207384501dbcf0801701e9d01203cb5011ae94c0028e6e6
  | 8, 1 => 0x277001772629e4ba2603f20d25b8ea7e258b0893251245d025050bbd24c6e28524adcced24582c8423d66c0123d4433c23c8f7f1239cfdf322643afd22628db6224ab55921fceae321b11340211ed87820e76f1520d53b2f20d44a1520c162cc209f67772073dbac20413c611f6c42e51f598dcd1f233dd11ebe6d631e7a9e281dc4a91f1d6cc1251d29cf891cf51ab41bfa5e071bcad3701b7a5e6c1b5611741afe2ed51ac0a6871a8e34071a8a871e1a69146e19d9378519cec22119adf713194af0fa191da05119056fde18d249fc188644d0182316f117e236e6179e9253168f19c116410bfc15c9f8f41526407d14e4c6381499daaf13e03d4013d5d671
  | 8, 2 => 0x366502913621d65035d682b2352c5bc1351f28e73517af45342ef2dd3415ef49340a2dc333fa8a6f3380ffa7337f06c1335439d7331bd8e232624d2e326090e2321af5983209bee431f62cad31e4c1ee31caa44b31a90883316461b03157935130f8a76830ef0df930dfb2f830be6335306723462fa0f73f2f929ca02efa42272ee480802ecb0af82ecb07db2e8161812e1d54c32de250752dc2dfc42d8fa4172d85324f2d5db3a82c54b4db2c07c3d52be60a062b7606152b6edaf12b61d0852b1fd4852b18875c2adb030f2a92cbe42a4383fa2a23fcd82a134ad929cf964b299e18fb292cd5a028e43b1e28d3e30728d33cda28c93b4a28c111d327b71d74
  | 8, 3 => 0x48262bfc47b97a1f47aeab8247aa8650479eb2bf4747e7a84729fcca46a00c7e467d24f3465f8381462e36a1460f7327454ab35b451c491b44cc331244a1f9124464ac9d4328eb01431145a442b3a25d4273a13c426ce2424210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40bb7374404bf1993fa2db913f565a033f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583d421e443ceb48163bef7fd43b860e3b3b772aa23b6409d33ae77a163acd677c3ac240543ab903833958a0f3394fb8b4392c4c5d3918c5e238b598033878e26b38334b8d379bce513799a41a37839df33758d8c13740a3f836c21e2336b8da2f
  | 8, 4 => 0x5a659f515a4f1bf45a3189ca5998ce0d58d9d41758afec955843cc1457d4acff5759a0dd5709eed656cab36256bc14ea566fec935648323b55d71e3d55802c59555817c9551c322b551bf51d54faa4b654e7127f54e22ead5497707f544945c953af9a6d536d36bc52f4ce4052d9dbb352d7e4e852c74340529774c25288adbf528823fa528778155259d3f651e8ca4851b693ab5024b8534fd860234fb656414f3dc68f4f23b3f54f18773d4ef8d9b44ee79c974ed5f4fa4d654bd94d5b0f1f4d54562f4d4d1ae64d1f0d0a4c197ce34beff0934bc1e32f4b7de2204ad6c4c94a80849f49f9435049e3d24e4982a83a48ecdfec48c49ed048812873485d3356
  | 8, 5 => 0x6845dcd767faecc967c3833566b03c9966a83bea66a00faf668492776633c4bb66337e2b661c891c65cf86ba65ac0cb865a9e55465a3f96a6589e6d0657e3cb163c0dad36388f31c62e4a824629d57ab6256236e623d59bb61c4ca0961aab76f619d587e6182ff09615fcb7161437d3a60de9ed76068b1075ffebdc45fe8db155f9c88fb5ed814615ec4e5225e9179445e7a70745e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d7a95f95d2be6265d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c6d87de5c2fe5c95c09abb45be9bf4c5bc117205b9c324c5b104e755ad63cb15ab1743c5aa50f235a85d80d
  | 8, 6 => 0x78bbf1df789c2ad678684b4e7824a817781bbe887761408c775fe21d771805597703944876f5200b7665f6b47656ba3b763fb6b175ae762f75a3384475799391756a51b37546e97a7506df3b744b2fc67433b9e773f2d57473effae773d65445739aba4d737e3fee736600f472f0848b716e180b7168e670712eded371246430709f29e0709007b37014b70e6ffb47d66fefbffa6f08a1796efb5b9c6e9f6f316e99fac66def1a866ddf9bf86ddf391b6db13d6a6d7021b16ce1db266ccba2d86c9dac1a6c7230226c3fb0cc6c2af9786c21c35c6c0355d96bc50eb06ba28d866b6945db6aad1ab56a9ca6ba6a08f33d69a020e96990f2506905f1de68cac957
  | 8, 7 => 0x8a31c075891d8b738916220789002969887fc3178836d17687d44ae6878f7c00873abcfc873a781286b0ee8f869920c38679d8ee863e8dca85618e778529b7e684a4eb0984554d618379858d8335bccb82912c5381a96b4a81a0fddb81825f168166b81280f8674380bf2f2980a4cea980761e00805cdfa18059a2527fe33ba27fc58d287f4e6f717ee8f9c37eb1fcf27e439ce07e3282a17e29b6107dbe67387cc8d37b7c5b23ec7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a5260d57a4dbe1a7a4a86af79eed83c79eac4a479925e63799058d5
  | 8, 8 => 0x9d5b548d9d4346a79c702a6a9c5450049b2729919abe4f199a6fb1559a6434249a412a469a1ae87b99f3538199eba47299e605dd99d191d899563c299953801d98a02c339856c76d97c1956c976cea5a973ed5bb971b78fa96bfd52d969dce7695f617029575775e948b2054943c37c09430861d93ef512a93808039936e5d7d92e0a5cc92b76c1d92586433924c0e4492251e76916cbbed913ca0a890f3b9b090a7af9c9089b001904481bd9016997d8fd5b8278f7e85b78f0439188d8d8c8c8d7050208d217f1f8cf9d90f8cf5db518cbb457b8ca08ee28bfe1f158bf9ac1f8b44b64e8b313f378b1197d98af104c38abc432d8a80765f8a59084f8a4cadd0
  | 8, 9 => 0xb2eae545b2b08fa7b2aee19fb2716118b270e6dfb1c7f7b8b1b9b89cb1969067b1835a13afe6373aafb0ccd5af29480eaf01c3a4aec42586ae9e95c5ae42d19aadeac070adb40031ad512624ac88f15aac857047ac0707d9abb93d63aba938e9aba72f48ab8343f3ab5143c1ab155983aaab0016aa913bfaaa8f5ebaaa83b7faa9167427a8adeb37a87d0737a81a4110a7b45779a7451c10a7325707a7149313a69ea38aa6132c8fa5979a20a54897d8a4dddfcfa4c18116a44f8f04a3d3bf86a3bc95ada2dc573ea2856c09a22ad984a1f93924a1b7ccb9a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849f7083209e7fde839d99e6009d74f308
  | 8, 10 => 0xc74fc98cc749d4ecc6ff1725c6ac745fc665ab70c5abd254c56e85b2c520b378c4fea445c4c3a943c397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc2054b3fc1e4520dc1c7c6d9c0b1d38bc01f313fbf6ba5fcbea0b357be91cc00be9151c1be3cff8dbdadf2e6bd0b56b6bcfc50b1bceb6dddbcb08eaabca76cc7bc61b383bc1bf5eebbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba5dd02cb9a9397fb9821a74b91eec95b917cd8fb91526ddb8a6039ab89cf869b7f3667ab777c4cfb7687b7fb6e81122b6d8d75bb55cf615b54ee1f2b4e46663b4ca53c9b3a73663b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770
  | 8, 11 => 0xd9997548d980a4dad962ace9d92f797bd909a4cbd8bf007fd76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d5d1d8d7d5a17579d56e1b5dd56a2110d54d50f2d513ef94d4e71ac7d4a1fb70d4950c5cd46d5c29d4289873d4029aa7d3e96be5d395ba5ad35e22d2d3261dd9d303e22ad2f20251d2e7ae7fd220727dd1f2a976d1d1994cd1bae1c4d170931fd134612bcfe6e6c3cf7e006acee4c0d7ce88a557ce077de0cdfdc547cdd866edcd94c6eecd75390ecd6a2309cd3d5fe9cd1adb1fcb9ed109cb64243acb0bf4d2cb078035caada87dcaa8a944ca6f605dca247a61c9ebfcccc9a9074bc93813c2c8ddcc02c887f139c871ab81c8056c20
  | 8, 12 => 0xeb6e52dfeb693e5beb629153eada512aea5ac554ea1cb7a9e9b49d18e9b0e5b2e98d012ee955a311e90c618ae7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6ede709e6c9add1e6b6c017e646e807e60659a2e6004226e5b3348ae548998ee5443967e5439b84e4ee52bee4c69a9de43e99c8e3e7eb29e3db6be9e3c899bae39c45fae3006fe2e2699555e1b418c1e152439de11b01c6e0ad28e6e0839152e02ff8c6e0197569dffc3c88dff6d8e6dfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd999779dd2676c2dcae7700dc730046dc6d9039db9cc1d4db22e5a3db1011a3da67937eda3bba91
  | 8, 13 => 0xfea82cddfe27bbcafe1aa226fe02d276fde618fefdae81a5fd23babefcfd74c7fc566e63fc53be82fc278b8cfbdf11d5fbd7cab9fbb7c077fb6d6566faea3f8cfa3b72c5fa15893bfa0434e2f9305a69f889789af855826cf8213c27f7e6f7f4f7705476f6ba45b7f65a6128f617cac1f5e2e823f5d284e5f5a78aebf54c801ef52ca743f50052a3f4ea3e47f4e5aef1f4a87c20f49d0e79f412b20ef3a764faf2d80fa1f2355aabf16dda4df1585dc2f1551f9cf0fa02bdf0ed0e96f0ca0198f0c94cbff09436cef062e301efbf048eef463ff4eef0d408ee573222ee48f08aee43f5cfed529dd5ed4cb68cec49cb77ec02065cebd29a6deb9a0147eb9773f1
  | 8, 14 => 0xff59cf87ff42f187ff26a433feda9194
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faaa179779a11191f490a7af9c904481bd8cbb457b85e9baae823aeeab7be7163e6aa6156163e0daa35c4f4d0e4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xeeee0000eeee0000eeee0000eeee0000fcfc0000fcfc0000f0f00000f0f00000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffff00000000ffffffff00000000ff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eeee0000ecec0000eeee0000ecec0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000fcfcccccfcfcccccf0f00000f0f00000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffffffffff00ff00000000000000000000ffffff00ffffff00ffffff00ffffffcccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 3 => 0xffffffffccccccccffffffffccccccccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfceeeeeeeee0e0e0e0eeeeeeeee0e0e0e0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f00000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa03030303030303030f0f0f0f0f0f0f0fffff0000ffff0000ff000000ff000000
  | 0, 4 => 0xffffffffffffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff000000ff000000ff000000ff00ff0000ff00ffff00ff0000ff00fff0f0f000f0f0f000f0f0f000f0f0f00033333333333333333333333333333333ffee0000ffee0000ffee0000ffee0000ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 5 => 0xeeeeeeeeececececeeeeeeeeececececf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e000000000ffffffff00000000fffffffffcfc0000fcfc0000fcfc0000fcfc0000eeeecccceeeecccceeeecccceeeeccccffff0000cccc0000ffff0000cccc000033330000333300003333000033330000ffff0000fcfc0000ffff0000fcfc0000
  | 0, 6 => 0x55555555555555555555555555555555ff00ff00f000f000ff00ff00f000f0000000000000000000ffffffffffffffffff00cc00ff00cc00ff00cc00ff00cc00aaaa8888aaaa8888aaaa8888aaaa8888cccccccccccc0000cccccccccccc0000cccccc00cccccc00cccccc00cccccc00ffcc0000ffcc0000ff000000ff000000
  | 0, 7 => 0xeeeeeeeeeeeeeeee0000000000000000ff00aa00ff00aa00ff00aa00ff00aa00fcfcccccf0f00000fcfcccccf0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ff00ff00ff00ff00ff000000ff000000eeeeaaaaececa0a0eeeeaaaaececa0a0fffffffffcfcfcfcf0f0f0f0f0f0f0f0ffff0000ffff00000000ffff0000ffff
  | 0, 8 => 0xffff0000ffff00000000000000000000000000000000ffffffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00ffee0000ffee0000ff000000ff000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff000000000000000000000000ffffffff00000000eeeeeeee00000000
  | 0, 9 => 0xeeeeee00eeeeee00eeeeee00eeeeee00fffffffffcfcfcfc00000000000000003333ffff3333ffff3333ffff3333ffff00000000ffffffffffffffff00000000ffcc0000ffcc0000ffcc0000ffcc0000cc00cc00cc00cc00cc00cc00cc00cc00ffffffff00000000ffff000000000000ffffffffff000000ff000000ff000000
  | 0, 10 => 0xcccccccccccccccc0000000000000000eeeeeeee00000000eeeeeeee00000000ffffffffeeeeeeee0000000000000000eeeeeeeeeeee0000eeeeeeeeeeee00000000ffff0000ffff0000ffff0000ffffcccc3333cccc3333cccc3333cccc3333aaaaaaaaaaaa0000aaaaaaaaaaaa00000000ffffffff00000000ffffffff0000
  | 0, 11 => 0xfcfcfcfcfcfcfcfc0000000000000000ffffffffffff0000ffffffff00000000eeee0000eeee0000aaaa0000aaaa0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaececececececececeeeeeeeeeeeeeeeeffff00000000ffffffff00000000ffff1111ffff1111ffff1111ffff1111ffff
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ff00ee00ff00ee00ff00ee00ff00ee00aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff0000ff00ff00ff00ffeeeeeeeeeeeeeeeeeeeeeeee00000000cccccccccccccccc3333333333333333fefefefef0f0f0f0fefefefef0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 13 => 0xffffffff0000000000000000ffffffffffff0000ffff0000ffff000000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ccccffffccccffffccccffffccccffff00ffff0000ffff0000ffff0000ffff00cccccccc33333333cccccccc33333333ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000
  | 0, 14 => 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa0000ffff0000ffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffff00000000ff000000000000001111111111111111111111111111111100ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff
  | 0, 15 => 0xcccccccc00000000cccccccc0000000022222222222222222222222222222222ffff00ffffff00ffffff00ffffff00ffff00f000ff00f000ff00f000ff00f000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffff00ff00ff00ff00ff00ff00f0f0fffff0f0fffff0f0fffff0f0ffff00ff000000ff000000ff000000ff0000
  | 1, 0 => 0xaaaaffffaaaaffffaaaaffffaaaaffffffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffffffffff00000000ffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00cccc8888cccc8888cccc8888cccc8888ffffffffffffffffff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 1 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccffffeeeeffffeeeeffffeeeeffffeeeeffccffccffccffccff00ff00ff00ff00ffffffffccccccccccccccccccccccccffffffff00000000ffffffff0000ffffccccccccccccccccffffffffffffffff
  | 1, 2 => 0xffffffffffff0000ffffffffffff0000f0f0f0f0f0f0f0f0f000f000f000f000cccccccccccccccccc00cc00cc00cc00aaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffff0000ffff0000ffff0000cccccccccccc0000cccc0000cccc000033333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 3 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0fcfcfcfc00000000fcfcfcfc00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f555505550555055505550555055505550ff00ffffff00ffffff00ffffff00ffff11115555111155551111555511115555ccccccccccccccccccccccccffffffff
  | 1, 4 => 0xffffffffffffffff000000000000fffffffffffff0f0f0f00000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaffff0000cccc0000cccc0000cccc0000ff00cc00ff00cc00ff000000ff000000ccffccffccffccff00ff00ff00ff00ffffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000
  | 1, 5 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffffff00ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000f0f0f0f0f0f0f0f0f0000000f0000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 1, 6 => 0xfffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc0000ffff0000ffffffffffffffffffffff00ff0fff00ff0fff00ff0fff00ff0ff000f000f000f000ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff000000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff
  | 1, 7 => 0xffffffff00000000ffffff0000000000ffccffccffccffccffccffccffccffcc00000000ffffffffffffffffffffffff55550000555500005555000055550000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffff0000f0f00000ffff0000f0f00000eeeeeeeeeeeeeeeeee00ee00ee00ee0000ff0fff00ff0fff00ff0fff00ff0fff
  | 1, 8 => 0x30303030f0f0f0f030303030f0f0f0f55554444555544445555444455554444cccccccccccccccccccc0000cccc0000fc00fc00fc00fc00fc00fc00fc00fc00eeeeffffeeeeffffeeeeffffeeeeffffffffccccffffccccffffccccffffccccff00ff00ff00ff00ff00cc00ff00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 1, 9 => 0xff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff00000033333030333330303333303033333030fffffffff0f0f0f0fcfcfcfcf0f0f0f0
  | 1, 10 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffff00ffff0000ffff0000ffff0000000000000000000000ff00ff00ff00ffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff00ffccff00ffccff00ffccff00ffccaaaaaaaaaaaaaaaaaa00aa00aa00aa005555555550505050555555555050505022220000222200002222000022220000
  | 1, 11 => 0x1155115511551155115511551155115555555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaa00000000ffffffff0000fffffffffffffcfc0000f0f00000fcfc0000f0f000000000ffff0000ffff0000000000000000cccccccccccccccccc000000cc000000
  | 1, 12 => 0xffeeffeeffeeffeeff00ff00ff00ff0000550055005500555555555555555555eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaa0000aaaa0000aa000000aa000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeee
  | 1, 13 => 0xff00ff00ff00ffffff00ff00ff00ffffffccffccffccffcc0000000000000000111133331111333311113333111133330f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffff
  | 1, 14 => 0xffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffcccccccccccccccccccccccccc000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00ffffffff0000ffffffffffff0000ffff00ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000
  | 1, 15 => 0x555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa000000000000ffff0000ffff0000ffff00000000ff00ff00ff00ff00ff00ff00ff000000ffff0000ff000000ffff00000000ffff000000000000ffff00000000cccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffff
  | 2, 0 => 0xff00ff00ff00ff00ff00ffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000ffeeffeeffeeffeeeeeeeeeeeeeeeeee00003333000033330000333300003333ccccffffccccffffccccccccccccccccffffffffffffffffccccccccccccccccaaaaaaaaaaaa0000aaaa0000aaaa0000
  | 2, 1 => 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aaccccffffccccccccccccffffccccccccffff0000ffff0000cccc0000cccc0000fffffffff0f0f0f0fafafafaf0f0f0f0ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000eeeecccceeeeccccaaaa0000aaaa0000ffffffffffccffccff00ff00ff00ff00
  | 2, 2 => 0xfffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee0f0f00000f0f00000f0f00000f0f0000ff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f00000000000ffff0000ffff0000ffff0000
  | 2, 3 => 0xcc000000cc000000cc000000cc000000eeaa0000eeaa0000eeaa0000eeaa000000000000cccccccc00000000ccccccccffccccccffccccccffccccccffcccccc00000000000000003333333333333333eeeeeeeeeeeeeeeeeeee0000eeee0000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 4 => 0xffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a0ffffffff0000ffff0000ffff0000ffffffaaffaaaaaaaaaaaaaaaaaaaaaaaaaafefe0000fefe0000fefe0000fefe0000fffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 5 => 0xff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccfffffffff0f00000f0f00000f0f000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc0000ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 2, 6 => 0xffffffffcccccccc0000000000000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 2, 7 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00ffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 8 => 0xffff00ffffff0000ffff00ffffff00001111111155555555111111115555555533333333333333333333000033330000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff00000055555555555500005555555555550000aaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555
  | 2, 9 => 0xffffff00ffff0000ffffff00ffff0000ffaaffaaffaaffaafaaafaaafaaafaaaffffffff00ff00ff00ff00ff00ff00fff0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffaa0000ffaa0000ffaa0000ffaa00003333333333333333330033003300330033332222333322223333222233332222
  | 2, 10 => 0xff00ff00ff00ffffffffffffffffffffffffffffffaaaa0000000000000000eeaacc00eeaacc00eeaacc00eeaacc00ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa0000aaaaaaaa00aa00aaaaaaaaaa00aa00aa0000000000000000ffff0000ffff0000
  | 2, 11 => 0xffffffffccccccccfcfcfcfcccccccccffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000f0f00000f0f00000f0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 2, 12 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00000000000000ffff000000000000ffffffff0000ffff0000ffaa0000ffaa0000f0f00000f0f0f0f0f0f00000f0f0f0f0
  | 2, 13 => 0xeee0eee0eee0eee0eee0eee0eee0eee0ffffffffcccccccceeeeeeeecccccccc0033003300330033003300330033003300000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaaff000000ff000000ff00ff00ff00ff00f0f00000f0f00000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 2, 14 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ffffff00ffffff00ff00ff00ff00ff00fefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0
  | 2, 15 => 0x11110000111100001111000011110000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000333333330000000033333333ffffccccccccccccffffccccccccccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ff
  | 3, 0 => 0xff00ff00ff00ff00ffaaff00ffaaff00aaaa0000aaaa0000ffffffffccccccccffffffff00000000ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000eeeeccccaaaa0000eeeeccccaaaa0000
  | 3, 1 => 0xff00ff33ff00ff33ff00ff33ff00ff33003300330033003300ff00ff00ff00ffffffffff00000000ffaaffaa00000000ffff0000f0f00000f0f00000f0f00000ff00000000000000ff00000000000000ffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff
  | 3, 2 => 0xffffffffaaaa0000aaaa0000aaaa000055555555555555555555555500000000cccc0000cccc0000cc000000cc000000aaaa0000aaaaaaaaaaaa0000aaaaaaaaccccccccffffffffccccccccffffffffffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 3 => 0xff000000ff000000000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0000000f0000000ffccccccffccccccff000000ff000000ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00
  | 3, 4 => 0xffffffffffffff00ffffffffffffff0033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000ff000000f0000000ff000000f0000000ffffff00ffffff00ffff0000ffff0000cccc0000cccc0000ccccccccccccccccfff00000fff00000fff00000fff00000
  | 3, 5 => 0xffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00ccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 3, 6 => 0x33333333333333333333333303030303030303030303030303030303f0f0f0f0f0f00000f0f00000f0f00000eeeee0e0eeeee0e0eeeee0e0eeeee0e0ff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff
  | 3, 7 => 0xffffffffffaaffaaff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f000f000ffff0000ff000000ff000000ff000000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000ff33ff00ff33ff00ff33ff00ff33ffaa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000
  | 3, 8 => 0xffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ffffccccffff0000ffffccccffff000000ff55ff00ff55ff00ff55ff00ff55fff0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0
  | 3, 9 => 0xffffffffcccc0000cccc0000cccc0000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa0000000000000000ddddccccddddccccddddccccddddccccff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff
  | 3, 10 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb55555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffff0000ffff0000aaaa0000aaaa0000ffeeffeeffeeffeeffeeffeeffeeffee55555500555555005555550055555500ff00cc00ff000000ff00cc00ff000000ffffffff00000000cccccccc00000000
  | 3, 11 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f333333333333333330000000000000000aaaaaaaaaaaaaaaaaa000000aa000000ffffffffffffffff0000ffff0000fffffeaafeaafeaafeaafeaafeaafeaafeaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000eeee0000aaaa0000eeee0000aaaa0000
  | 3, 12 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff000000000f0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafaffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 3, 13 => 0x33333333000000003333333300000000f0f0f0f0f0f0f0f0fffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaffffffffaaaaaaaaffffffff000f000f000f000f000f000f000f000fffccffccff00ff00ffccffccff00ff00fffff0f0fffff0f0fffff0f0fffff0f000000000555555550000000055555555
  | 3, 14 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00ff00ff00ff0000000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffccccffffcccccccccccccccccccc
  | 3, 15 => 0xffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000ffffccccffffcccc0000000000000000
  | 4, 0 => 0xffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe
  | 4, 1 => 0xfffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaff00ff00aa00aa00ff00ff00aa00aa00ffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000ffffffffff00ff00ffffffff00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 4, 2 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc0000000000550055005500550055005500550055fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaa
  | 4, 3 => 0xffffffffffffffffffccffccffccffccaaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc00005555000055550000555500005555fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00
  | 4, 4 => 0xffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00
  | 4, 5 => 0xff00ff00000000000000000000000000fffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 6 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000
  | 4, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40200a01c00501003024070014040200601c005010030180500140400c02004005
  | 6, 0, 0 => 0x11090020340c0018000100308c15030006000040201b01c22001800010210082003400600004044080180500180007c040201b01c00600004044080781d00180001008070070340060000400c1b06815001800010110200506400600004060020340c05d80001002054140580060000400c1505013001800010030480d0300b600004044020400c00180003c0e0080d0300b6
  | 6, 0, 1 => 0x40c01b0340c001800010110082f0980060000f0201b0340c02d800010110b820034006000040440302405001800010030080d0500b60000806c150502d0018000100300807088006000040202c0082b0018000102a0201b014006000040200201c2900180001028020020140060000400c020340c09d8000101b01c0d09800600004094020340c02d80007c0400c0201c006
  | 6, 0, 2 => 0x40203c0543300180001003008050340b6000040201b054330018000103b0080d0300b600004044080083a0018000d40400c0201c0d600004044080e405001800010080080d0303860000f00c020340c02d8000100306c150dc0060000404436078050018000d4040201b01c0d6000040d00205433001800010030483203000600003008150502d0018000100300831050006
  | 6, 0, 3 => 0x46010030080d031800010110200a01400600004044450080d031800010030083205000600004044080242b00180001044008050340060000400c02054330018000103400815050006000040080d0301602d80004408008431084160000400c0d0301302d800010030481503000600011020021000d0fd8000103e008070340060001f044080f40c0018000d404044080082f6
  | 6, 0, 4 => 0xf020120340c02d800010030080d1440b6000080080d03050001800010030084f034006000030080d0302d02d8000d40404408024056000350100306c1503180001011020020144e60000400c1b0304d00180013011020020340c60000412c1b1280c001800010080f015050006000040202c008070018001240806c1503000600004120020340c11d8000101102405098006
  | 6, 0, 5 => 0x806c070342d001800010030080700057600004060020345b0018000d404044080085a600059020020340c0018000100806c0d160006000490ec020340c11d8000100806c0700057600011020021580d155800010030085403400600004020020bc53001800010110200901c0060000400c1b054140018000100201c0d0580060000400c07034130018000100800852030006
  | 6, 0, 6 => 0x406c150502600180001011020600145f600004110020340c001800044080082f0b40060000406c150301600180000c0201c0d0b40060005e00c020340c10580001003008321440060000400c020345d001800010030080d0300b60000400c1b01415001800010110d8020bc006000040ec1b0540c001800010030080d160006000040c00203414001800010181700d030006
  | 6, 0, 7 => 0x49020670340c11d80001066008070340060000412c02128140018000100806c2b054006000350100806c15051800010030083119400600004044020340c1918000100306c0d0300b6000110200218c0d1058000100806c14134006000040d00201c0d00180001003008320300b600004044080080c18980001003008151440060101102061034000fdc00010080240514c006
  | 6, 0, 8 => 0x40206d01c0d00180001003008070340060000400c060340c00180001008008071b0006000040080d0306b001800010030082b05400600035010030081505180004408024050b40060000400c020540c02d800010080f007034006000040201b01c0d001800044080086a0300060000400c020504d00180000c1b0540c0b400600069060020340c1a18000100306c31030006
  | 6, 0, 9 => 0x40440802472001800010030080c0880b60004900c020340c11d800044020340c1c4006000041c0020340c0018000100308c310300060006e00c020340c1058000100306c3203000600011020020340c1bd8000101117020034006000490201b0340c11d800010340f015030006000040d01b0540c001800010030780201c0060006e0201b0340c105800010030080d0dc0b6
  | 6, 0, 10 => 0x4044030082f00180001003008070540060000400c2c0080500180001075020020340c6000040201b05474001800010030f015030006000040201b01c1500180001003008151940060000400c1b01c0d00180000c730080d030476
  | 7, 0, 0 => 0x404403008221f80070001100c0d030130b4007000040440210c0c0980070000404408008150cc007000041f4020340c1e0007000040447c0081503000700004044080087b034007000040447a0080d03000700004020790341414c007000040441b0340c1e000700004020180080503400700011020770340c0b400700004020021d80d14c0070000404408078021c80070001102002014150b4007000040440818405034007
  | 7, 0, 1 => 0x4020020ac0d14c007000880d4040440800805700004044081e40d21c00700004218030080d03000700035010080080d050537000850440800815030417000110080d030160b400700004044840080d20c00700004044082080c04c00700004044080080503455700004044810340c04c68700004020020340c14c0b7000040440503413098007000040440203480098007000040441b0540c0980070001f044080087f050007
  | 7, 0, 2 => 0x42300800807034007000040448b0780203000700004044810080d16c00700004044080b80503400700004044020302209800700004044080088a03000700004020180340c04c00700089044080080d0300070004601011020020340c70001102015030130b400700035010110200203487700004044080c40c04c007000080086c030530b400700004020020142214c007000040440e0340c04c007000040440800832050007
  | 7, 0, 3 => 0x1102002034940b40070000424c080089203000700004044080080c2440070000423c080080d1d0477000111240806c0d03000700004020022080c14c00700004044080080d24000700004044081e40d0dc00700004204020340c14c68700004008050342614c007000040440819c050340070000423c030080d0304770001102002050220b40070008e010030080d03000700004020022340c14c007000030080d030530b4007
  | 7, 0, 4 => 0x423c0800815030477000110080d050260b400700004044080080d26c0070000800815030530b400700004044250080d03000700004268790340c14c00700004020020c40c14c00700004044080080d2640070000404408008980300070009703c080080d14400700004044082580503400700004044811700d0300070001102002034510b4007000040200c0881314c00700004038020340c14c007000040440300895030007
  | 7, 0, 5 => 0x4294080080703400700004044020540c1e00070000404408008a403000700004044a30080d03000700004044020340c288007000040440806c3708800700004044080080d284a07000040209f0340c14c0070003501011020230340c70000400c1b034150300070001f044082780203000700035010110209d0340c7000040340c04c2614c007000350109a0080d03053700004044082700d0300070000424c0806c0d030007
  | 7, 0, 6 => 0x40440806c0c13400700085044080080d0dc417000042b0030080503400700011124030080d030007000ab044aa0080d050007000040441b0343709800700004044810080d16c68700004044080086c050007000040447c0080d0dc00700004020020340c14c00700004044032a40d03000700097010030080c08800700004044082a00d03000700004044080080d030a7700004044081800d030a67000350101102002068157
  | 7, 0, 7 => 0x42c8020340c14c007000040440806c0d1c8007000110200d0dc130b400700004020021b00c2c400700004044340080503400700004044020340c2c000700004020960340c14c0070000402002034af14c007000110d8020340c000417000350101100c1b0340c70000404408008370a40070000404403008ae030007000040449a06c0d03000700011124080080d1d000700004020670340c14c00700004044080080d2b4007
  | 7, 0, 8 => 0xb5010030080d03000700035010110200503413700035010110200203480700035010110201b0540c70000423c080080d0300b700004044b40080d0300070000400c020340c10447700035010112cc020340c700004044080082b00057700035010110200210c0c700004044080700c088007000080080d21c530b400700004044080084310800700085044082740d0304170000424c030080d030007000111240800815030007
  | 7, 0, 9 => 0x1f04408008050b4007000042e80800815030007000040441c0340c0980070000404408008b90340070000424c080081503000700004044081e40c08800700004044020340c2e0007000040444b0084a03000700004044080080d030b7700004044022d80c098007000040443e06c0d030007000042b0020340c0580070000404408078600140070001100c730080d030007000040440300837088007000042b0030340c04c007
  | 7, 0, 10 => 0x4044030080c134007000040448b06c0d03000700035010110200203022700004044be1280c04c0070000423c080080d0dc477000040440800842088007000bd21411020020340c700004020790140d14c007000040440806c0d2f000700004044081800d0305f7000040440201426000577000080080d0dc530b4007000040449a0086c0300070001f01011020022ec00700004044340340c04c00700004044080080d16c007
  | 7, 0, 11 => 0x85044080084303041700004044020344209800700004044c10080d03000700004020030080d0300b70000402002034c014c0070000404402034371e0007000bf044080080d030007000040447a06c0d03000700011020021d80d0b400700004020090340c14c00700097124080080d03000700004044080480c08800700004044790340c0980070000404466008050340070000404408008950dc007000350100800805034537
  | 7, 0, 12 => 0x4044120340c0980070001f044081fc0c04c007000350101100c020540c700004044080680d04c00700011020020ac0d0b4007000042f8021280c14c007000040449a0081503000700004308080080703400700035044080080d0502d70009703c080080d0300b7000040d0020340c14c00700011020020340c0b40b700004044020543709800700004044030080d1c800700035010110080d030267000040201b01407034007
  | 7, 0, 13 => 0x85044080080c08841700004044080084f034007000040440819cc5030007000040441b03022098007000040440806c8a03000700004044080f0050340070000412c0806c0d0300070000404408008151c80070000400c020340c00047700004044080083308800700004044080c80c04c007000040447c0080c08800700035010080340c04c53700004044be310020300070001102002014220b40070000404408008c31b0007
  | 7, 0, 14 => 0x4044080340c31c007000110200c088130b400700035010110201b03437700011038020340c0b40070001f020021fc0c14c007000040443e008150300070000404408008ae0dc00700004044020343309800700004020020680d14c00700011124080080d0dc00700004044022ec0d09800700011020022080c0b400700011204020340c0b46870001100805034260b400700004044030080d2f000700004044080080d318007
  | 7, 0, 15 => 0x8060020340c0b40070000400c02014070340070003525c0400c020340c70000403c0806c1503000700004044840082003400700004330080080d0300070000404402030290980070000404408008152f000700004044cb0340c09800700004020020c80c14c00700004020ca0080d03047700004044080080c32400700011020020c40c0b400700085044020340c09841700004044083200d0300070009703c0e0080d030007
  | 7, 1, 0 => 0xab044aa0080503400700004044080080d34400700097010030480d030007000040443b0080d0300070000404408008293400070001f04408008051580070000404408008051b000700004044020887e09800700004044020340c33c007000110340c04c260b400700004044082740d05000700004044ce0080d03000700004020020346514c00700004268020341414c00700004044080340c3340070000424c080080d0dc007
  | 7, 1, 1 => 0x9703c080080d03000700004044081b40503400700004044020340c354687000040203c0340c14c00700004044030080d35000700004044030088a0300070000404403008050340070000424c082740d030007000040443b19c0d0300070000423c080080c0884770000434c020340c14c007000080080c088530b4007000040447a0081503000700004044080080d1440b70000402002034d214c007000040449a0080d21c007
  | 7, 1, 2 => 0x404403008d8030007000040440801c0d04c007000350101100c020343770000423c020340c098477000040440306c0d050007000040449a0080d0dc007000040440835c0206800700004044081b00c04c0070000404402030221e0007000020340c098530b400700011020670340c0b4007000040440800837134007000040440806c0d2b400700035010110200201457700004358080080d03000700035010110201c0340c7
  | 7, 1, 3 => 0x4044080080d37c00700004044080080d37800700004044080080d37400700035010110200203442700004044080080d37000700004044020340c058007000040440800843050007000040440e0080d14400700011020020340c36c0070003501011020790340c700004044022540c09800700004044083680d03000700011020960340c0b40070000400c020340c000d97000040440800815350007000ab044aa0340c04c007
  | 7, 1, 4 => 0x404403008e5034007000e4044080080d38c007000ab2a8020340c14c007000040200201c0d14c0070003501011020120340c700004020021b00c14c00700011204690080d03068700004044030780201400700004044080081526400700004020180080d38800700004020020347e14c0070000404408034e104c007000043083400815030007000350101102002054377000e00440800856034007000040440806c15050007
  | 7, 1, 5 => 0x4044080340c3ac00700004044080080d2500070003504408008050342d700004044020340c3a800700004044030080d2b4007000081a4180080d030007000040448b0080d0dc00700004044e90080d03000700004020020347414c00700035010110201b0302270000404408008e80300070000400c020340c14c00700004044e70080d03000700004044080080d398007000040440806c0d16c00700011124080080c088007
  | 7, 1, 6 => 0x350101106c0d0302670001102002034c00b400700004044022b80c09800700004020020540c14c007000040447a0080d0dc00700004044810080d030ee700035010110200203433700011020090340c0b400700035010111f0020340c70000424c080080c08800700004044080080d3b400700011124020340c09800700004044080340c3b0007000ac00c020340c0b40070003501011020022ec0d70000402002034e114c007
  | 7, 1, 7 => 0x40440806cc5030007000113cc020340c0b40070000424c020340c09800700011020690080d030007000040440300815050007000112f8021280c0b4007000f2010030080d03000700035010110200203029700004044020340c3c40070000404408008152b40070001f01011020021c800700011020020340c3c0007000040440800854034007000110d0020340c0b400700004044ef0080d03000700085044080080d108417
  | 7, 1, 8 => 0x11020692580d030007000040449a0080c088007000f8020020340c3dc00700004044080348704c00700004044030080d16c00700004044020dc2209800700004044080088a0dc00700004044080080d3d800700004044810080d030a070000400c1b0340c0004770003501011020020887e700035044080340c04c2d70000404408008f5030007000040447a2740d030007000040200d0501314c00700004044080340c3d0007
  | 7, 1, 9 => 0x11020020c80c0b400700004044020304d09800700004044080081516c00700035020020340c14c2d70000404408008221c800700004044082748a030007000040440808c0503400700004044082740503400700004044031700d0300070000404408008f903000700011020020680d0b400700004268020140d14c007000081e40d030530b400700004308080f015030007000043080806c15030007000350101100c02030227
  | 7, 1, 10 => 0x424c080080d400007000040440203472098007000040443b06c0d030007000040443e0080c08800700004044081701503000700004044080080d3fc00700004044080080d3f800700004020020340c3f40070001102002034650b400700004020020348714c0070003501011020022540c700004044fc0080d030007000083ec020340c0b4007000f2020020340c3e800700097010030080d0500070009703c0800832030007
  | 7, 1, 11 => 0x404408008bc08800700035010110081503026700004044020340c41c0070000404408418020340070000404408008c51d000700004044080080d4140070000404408009040340070000404408008070005770001102002034d20b40070000404403008c503000700004020020540c40c007000040440e0080d0300b700035010110080d030787000042680d0301314c00700004020024080c14c007000040440806d01030577
  | 7, 1, 12 => 0x4044020350f098007000040447a0080c08800700004044080090e0300070000430803008150300070000400c020350d03000700004044080080d16000700004044080681504c0070009703c0806c0d030007000110203c0340c0b40070001f010110200201400700004044084300d0300070000442c080080d030007000040440306c05034007000040450a0080d03000700004044080080d42400700004045080080d030007
  | 7, 1, 13 => 0x3501011020024500d7000000100806c1505000600004044030340c44c00700004045120080d03000700004045110080d0300070003504449020020340c700004044081e40d05000700004020230340c14c00700004328030080d030477000040209d0340c14c00700004044360081503000700004084080080d03000700004440080080d030007000040440806c050540070000400c020540c0004770000404402034bc098007
  | 7, 1, 14 => 0x11020020347e0b40070005e044080080d03041700004044080083214400700004044080080d17400700004044080091903000700004044080080d46000700011020020144003400700004020020681514c00700004204180080d0306870003501011020022b80c700004044082740d2b400700004044080080d0300b70000445c080080d030007000040441b0340c058007000ab044020340c45800700004044080080c454007
  | 7, 1, 15 => 0x40440806c1408800700004044080088d0300070001100c020340c0b40070000400c1b0340c14c007000040080d030161e0007000110200201c0d0b400700004044080540c44c0070003501093020020340c700011020021b00c0b400700004044080091a034007000040443b0080d1d00070000404408008d4088007000040200300807034007000040201b1b00c14c007000040440810c0c04c007000040440300901030577
  | 7, 2, 0 => 0x40447c0080d050007000040447c008ae030007000040200210c0c14c00700004044030080505400701011020021580d0003f8000040440e0080d0300070001102002034e10b400700004044080080c46c5770000404402034d409800700004044022280c09800700004044810080d030687000040443b0081503000700004044020140d0980070001102002034740b40070003501011020020dc2270009703c030080d030007
  | 7, 2, 1 => 0x85044080080d05041700004044812580d03068700035010110080d0dc26700011020690080d3480070000404408008050005f70009703c0800815030007000040441b034140980070000400c020340c0000b700011020020540c0b400700004044081840d03000700004020050341314c00700004020020348014c007000040201b0540c14c007000040449a1e40d030007000040451c0084a03000700004044031dc0d030007
  | 7, 2, 2 => 0x404408008c50dc0070008524c080080d030417001200101102002014007000040451c0091f030007000040440827c0d030007000110206906c0d03000700004044080091e03400700004044080080d030557000040443e0700d0300070003501011268020340c70000404408008140a400700011020020142d4740070003501011020020304d700000010030081505000600004020180080d0300070000404408078020ac007
  | 7, 2, 3 => 0x4044030080d49000700004044360080d0dc00700004044020540c058007000040441e00805098007000970103b0080d03000700004020020340c48c00700004020182580d03000700004044080080d48800700004021210080503400700004044080080d2843f70000400c020343700047700004044030540c04c00700004020020302214c0070003501011020020347270000400c021b00c14c007000110200d050130b4007
  | 7, 2, 4 => 0x350101102002034bc7000080080d050530b400700004044030080d1440070008f124080080d030477000040080d0302614c00700035010110f8020340c7000e404408008560340070000430808008150dc00700097010030080503400700129010110200201400700004044030081408800700004044080080d4a00070001149c080080d03000700011021260340c0b40070000404408008ad0880070012501011020020bc007
  | 7, 2, 5 => 0x11020024b80c0b4007000042b0030083103000700011020024b40c0b40070001102002034870b4007000040440800895050007000040201b0348714c00700004044084b00d03000700004044b20080d03000700004044080340c4ac007000040452a0200201400700004044080343744c007000350101122c020340c70000400c020540c14c00700004044080080d2bc0070000423c080080d0504770000404402034ad098007
  | 7, 2, 6 => 0x4044020541409800700004044080085b088007000044cc080080d03000700097010020340c05800700004045320080d0300070000404408009310300070000404408009010dc5770000404402034141e000700035010111e8020340c7000040443b0080d0dc007000111a4030080d03000700004044080700503400700004044020353009800700004268020340c4bc00700097010030340c04c007000040440800815144007
  | 7, 2, 7 => 0x400c2c0080d03000700011020690081503000700004044080080d4e800700004044081700c08800700004044080093903000700004044081e4050340070009703c080080d0dc00700004044084e00d030007000040201b0343714c007000040201b034150500070000404408008050013770001f010110201b0140070001102002035360b400700004045350080d03000700011020020340c4d04170000404408008320300b7
  | 7, 2, 8 => 0x4044360080d20000700004020021b08714c0070009a0080d030530b4007000350101102002034d47000042b0030080d03000700035010110080c08826700004044080080d5000070003501011020022280c700004044080340c4fc00700004044080340c4f80070005e010030080d0300070003501011020020140d700004044020340c4f400700004044020345b09800700004020020340c4f0007000114ec080080d030417
  | 7, 2, 9 => 0x400c020348714c0070000404402034370580070000404408008ae050007000040440806c0d0300b70000423c0806c1503000700004044080480503400700004044030343704c007000040445c0340c09800700011124080080d05000700011020230340c0b4007000110209d0340c0b400700004044081dc0d0dc0070008e0d40400c020340c700004044080080d504007000040440806c76034007000040440801413000577
  | 7, 2, 10 => 0x40201c0340c14c00700144044080080d03000700004020021b03714c00700143044aa0080d03000700004044360080c08800700004044f30080d03000700004044080080d50800700093124080080d030007000040440806c050880070000400c0203022000477000040440e00832030007000040440806c2b0340070001102002068150b4007000850447a0080d03041700035010110201b03414700004044340080d030007
  | 7, 2, 11 => 0x40441b0140d098007000040447c0080d35000700004044080080d5180070000400c020343714c0070000400c02034150500070001100c1b0340c0b4007000040447c008050340070001f0101100c0201400700004044023140c09800700004044080083119400700004020020548714c00700004044080080c51400700004020020145300057700004044810080d34868700004044080543704c0070000424c080080d050007
  | 7, 2, 12 => 0x4020020344214c007000110200210c0c0b400700004044080302244c007000040200306c1503000700004020180080d348007000040440e06c0d0300070000404408008050a400700004044080080c52400700004020790340c14c00700085044080088a03041700004044080080c520007000850440800805034417000040440806c820300070000451c080080d030007000040448106c0d03068700035010110201e008057
  | 7, 2, 13 => 0x350101102002034ad700004020fb0080d030007000040201806c0d03000700004044082ec0d04c0070001f010110207703000700004044480080d0300070001102005034130b400700004020020543714c0070001102002034800b4007000110201b0540c0b400700004528080081503000700004044030087603400700004044660080d030007000040440806c3103000700035010080080d03053700004308020540c098007
  | 7, 2, 14 => 0x4044810080d030177000030080d0302d3dc00700004044030080508800700011020690080d0dc00700085044080340c04c41700004044030082b034007000040440d03113098007000350101100c02034147000040201b01c0d03000700004020120340c14c00700004044085300d030007000040449a0080d050007000110214b0080d03041700004044030080d0300b7000040443b0080c088007000040440800814134007
  | 7, 2, 15 => 0x8e01150020020340c70000423c080080503447700004020022ec0d14c00700035010110200205414700004044080887e04c0070000800805034530b40070000453c030080d0300070000404408008150300b700004044024040c0985770000404408538020340070009703c080080c08800700004044020340c5340070001102002030220b400700004044080340c064007000040201b0302214c00700004044080302904c007
  | 7, 3, 0 => 0x4044080095503400700004020020302914c0070003501011020020345b700004044030302204c0070009703c020340c09800700085020020340c14c417000110080d030260b40070000406c0d0302614c00700004044025500c54c00700004044080080d54800700004044030088203000700004044020355109800700004020020343314c007000041f0020340c14c00700004044080780206800700004044080082b054007
  | 7, 3, 1 => 0x400c025640d03000700004020020887e14c00700004044085600d030007000080340c04c530b400700004060030080d030007000040448100815030687000040440201415098007000040448b0080d0500070015701011204020340c70001100c020540c0b40070009303c080080d03000700085044080080d2b441700004044030083103000700004044020302205800700004044020140d1e000700004044080080d031567
  | 7, 3, 2 => 0x11021600340c0b40070000404402034dd09800700004044082540c04c007000040447a0080d050007000040440857c0203000700004578080080d03000700004044080180d030007000040440e008150300070000400c0201c0d03000700004044080080d57400700035010110205c0340c700004044085700d030007001250440856c0d0300070000423c080340c04c47700004044770340c09800700004044080080d568007
  | 7, 3, 3 => 0x11124080080503400700004044080085108800700004044080086303400700004044030080d030007000040441503013098007000110201b034370b4007000040086c0302614c0070000424c7a0080d030007000040440d030131e0007000040201800815030007000ab044aa0080d030007000040440800807034007000042b0030080d1940070001f04408008560300070000400c020302214c00700004044080086c030007
  | 7, 3, 4 => 0x35010110d8020340c7000040440205022098007000ab044690080d030007000042b00306c0d03000700004044080088a0500070000404408008ae3500070009700c020340c0b40070000412c080080d05000700004590020340c14c007000040440319c0d03000700035010110201b0140d700035010030080d03047700004045630080d0300070000400c020340c58800700004584080080d0300070003501011020023140c7
  | 7, 3, 5 => 0x40440859c0d030007000040a80806c0d03000700004044340f00d03000700004044080096603400700004044080080d0dc0b7000040443406c0d03000700011020690080c0880070000424c080088a030007000040a0080080d0300070000424c0800805034007000040080d0307814c00700035010c2020020540c700004044020345109800700035010110200203565700004044032580d03000700004020022540c14c007
  | 7, 3, 6 => 0x1100c02034370b40070000424c080340c04c0070000424c250080d030007000040456a0080d030007000111a4020340c09800700011020020142d000577000110201c0340c0b400700035010110200d0311370000404408258150300070003501011021690340c700004044080780201c00700004044080096803400700011124080340c04c00700004044be06c4a03000700004008150302614c007000040440819c15030007
  | 7, 3, 7 => 0x35044080080d0302d70001102002034420b4007000350100806c0d03053700004020022b80c14c00700004044080dc2204c007000040440e0080d0dc007000350101100c020140d70001f0440806c7f0300070000430808008150cc007000040440806c1a03400700049020020340c14c007000040449a0080503400700011020790340c0b400700004044080780238400700004044810080d0dc68700035010110ec020340c7
  | 7, 3, 8 => 0x11020120340c0b400700004044080080d21c00700004020180080d0dc00700097010030080d14400700004020020356b14c00700004044080240201400700004044030080d3000070001f01011020021d80070001102002054370b400700088010110200201400700000010030080d0300b6000040440806c320300070003525c0f020020340c70000404408008310dc00700004044030240d030007000040200221c2214c007
  | 7, 3, 9 => 0x350101100c0d030137000040440808c310300070000424c080080d2b4007000040449a0340c04c007000040080d21c2614c0070000404408009020300070001f01011020020ac00700004044021280c5b400700004044080304d04c0070003501011020770340c7000042b00300815030007000040440d0dc13098007000111b8080080d0304170003501011020020141570009703c080480d03000700011020020340c5b0007
  | 7, 3, 10 => 0x35010080086c030537000111f0020340c0b400700171044080080d03000700011020022ec0d0b400700004044080347204c00700004044020340c5c000700004044340081503000700004020791b00c14c00700004044080096f03400700004044080096e03000700035010110080d0301670000423c08008c503047700004044080081530000700004020020dc2214c007000110201b030220b4007000040443e00805034007
  | 7, 3, 11 => 0x4044080080c0880b7000040447a0080503400700035010030080d0305370001102002030290b400700004268020340c14c00700004020020304d14c0070001f044030087f03000700004044030081a034007000040080d0dc2614c00700004044085c8020340070001106c0d030260b40070003501011020150301370001f01011008050980070000400c790340c14c00700011124080080d0304770001102002034330b4007
  | 7, 3, 12 => 0x4060020340c00068700004020020347214c00700004044021d80d0980070000404408034bc04c00700004020790540c14c00700011020020887e0b40070000424c080080d03047700004044080081d03400700004044080082b08800700004044030083203000700004044082740d030007000045cc030080d03000700035010110200205022700004044080087b228007000040447a0088a030007000040443e0340c04c007
  | 7, 3, 13 => 0x40440800805228007000ab044aa06c0d03000700004044020ac0d098007000040440806c070340070001100c02030220b400700004044024640c0980070000423c3b0080d03047700004044030080d34800700035010110080d050267000040440806c6c03000700035010080081503053700004044020340c0980b700004044360780d030007000040448b0340c04c00700004044030080d194007000350101102002034517
  | 7, 3, 14 => 0x8f020020340c0b44770000402002034bc14c0070000404408008c5050007000040440e0080c088007000ab010180080d03000700004044030f00d03000700035044081a4020340c7000040200230c0d14c00700004044080081519400700004020020357514c0070001112408008c503000700004044810080c088687000040f8020340c14c00700004044020142209800700004021740340c14c007000040447a0340c04c007
  | 7, 3, 15 => 0x4044080f0150300070000400c020340c1e000700004044080240d0dc00700004044b30080d03000700004020180080c08800700004044022080c09800700011020022540c0b4007000042b0030080d0dc00700004044360080d050007000040440806c0d3840070000422c020340c14c007000040440800815348007000041b80806c0d0300070000400c02034140004770000400c020340c5e000700011020020340c5dd767
  | 7, 4, 0 => 0x4020020357a14c00700004020790348714c007000042b00308c0d03000700004044be0084a0dc007000040447a0080d2b40070001100815030260b400700004044020c40c09800700004044030080d56800700004044340080d0dc007000110080d030780b4007000040440c08813098007000041e8020340c14c00700004308080081505000700004044080e40d03000700004044082280c04c007000040440800979030007
  | 7, 4, 1 => 0x404408008055f0007000111243b0080d03000700004044030080703400700035010080080d21c53700125044082780d030007000045ec110200201400700004044030086c03000700004044080341444c00700035010110200d0dc13700097010030080d0300b700004044030080d1f800700011020021000d0300070000400c020340c3dc00700004044080b00201400700004044080240503000700004060020340c098007
  | 7, 4, 2 => 0x4044020340c09800700004044082580c088007000041b8030080d03000700004044080088a2b400700004020790343714c00700004044080098003400700004044030080d1d000700004044080080d5fc00700004044020340c5f97d70000404408009010505770000402002034d414c007000040443b0080d050007000040080c0882614c007000040440819c0c08800700004020022280c14c00700004020020140d14c007
  | 7, 4, 3 => 0x404408008320dc00700004045830080d03000700004044670340c0980070009703c080080d05000700035010080080d0dc537000350440806c0d0302d700182044080080d03000700011020022b80c0b4007000040201b0341414c0070003507c0404408008057000042f8180080d030007000ab044aa0081503000700004044030080d3840070000404408008070540070001f044080087f0dc00700004045810080d030007
  | 7, 4, 4 => 0x4044030341404c0070000400c020340c0018a70003501011020021d80d70000404408034ad04c00700004044081dc0d05000700189044080080d03000700093020020340c0b400700004044960340c098007001880101161c020340c700004044080080d618007000040440806c0d21c0070018501011020020140070000404408008151d00070000404408008720005770000404408009840343f7000040440300815030007
  | 7, 4, 5 => 0x42b0030080c08800700004044020340c63800700035010110200201422700011634080080d03000700004020a80340c14c007000040440835c020140070003501011020020ac0d700004021210080d03000700011020690089503000700004044080708203000700004044086300d03000700004044080f40d030007000040440203414058007001430458b0080d03000700011020020dc220b4007000040201e0080514c007
  | 7, 4, 6 => 0x35044030080d0302d70000400c020341414c00700004044080086c21c00700011268020340c0b40070001f0101102002068007000042681b0340c14c00700011020020304d0b40070000404408008c008800700097010030080d0300070000402002034ad14c007000040440817005034007000110080d0dc260b400700004268030080d03000700004044080541404c00700004044080480d0300b700004020021b01414c007
  | 7, 4, 7 => 0x40ec020340c000477000040440806c1a05400700035010110200c08813700011648080080d0300070003501011038020340c700004044080080d6440070001102002034720b400700004044080080d64000700004044030080d21c00700004044090340c09800700004044080345b04c007000040458f0080d0300070003501011020022080c700035010110080503426700004044080280d03000700004044340080c088007
  | 7, 4, 8 => 0x4044080081521c007000110f8020340c0b4007000040443600805034007000040201800995030007000ab044aa0080d0dc0070003501008060020340c7000040440e0480d0300070000400c020140d00047700004044080086c0dc0070003504408008150302d70001102002035940b400700004020020541414c007000000100806c070340060003501011020020c40c7000110200264c0c4740070000404402034c0098007
  | 7, 4, 9 => 0x41e40d0302614c007000040205c0340c14c00700004044080080d65c007000040440806c4303000700004044080080d6580070000451c020340c09800700004044083140c04c0070001122c020340c0b400700004044081e40d03000700035010080080c0885370001102002034bc0b400700004268021b00c14c00700004020020345b14c00700011020690080d05000700004020790302214c00700035010110340c04c267
  | 7, 4, 10 => 0x40459a0080d03000700035010020340c0985370003501011020670340c700004664080080d030007000111e8020340c0b4007000040080d030160004770001f044021fc0c09800700004044080140d44c007000040440308c0d03000700004044020680d09800700004045980080d030007000040440800865088007000040202c0080d05000700004044032740d0300070003501011020020340c70000400c0d03013000477
  | 7, 4, 11 => 0x40440203465098007000040440827415030007000040200230c6c14c007000040454c0340c09800700004044080080d0304e70000001003008070340060003501011020960340c700004268020540c14c007000040443b0080503400700004044086700d03000700004308080540c04c007000040201866c0d03000700004044030081a05400700004044020c80c0980070000404408008d208800700004044ce00805034007
  | 7, 4, 12 => 0x4044ca0080d0319f7000110080c088260b4007000040d8020340c14c00700011020022280c0b40070009703c0800805034007000b50108f020020340c70000404402034d209800700011020020140d0b4007000040201b0140d14c0070001f010110200201c00700004044080090103137700004044020340c67800700004044080099d03000700004044080f00c08800700004020023140c14c007000040440808c15030007
  | 7, 4, 13 => 0x40440306c1503000700004044810089503068700035044080080d0dc2d700004688030080d03000700004044080080c0a4007000040440300843030007000110201b034140b40070003501011020026840c700085044080080d03041700004044084040c04c57700004044081700d284007000040443c0340c098007000040443b0340c04c00700004680080081503000700004044080080d0302770001102002034d40b4007
  | 7, 4, 14 => 0x4045a50080d03000700004020020146c14c007000ab044aa0080c0880070000404408008070880070003501011020090340c700004044020340c69000700004044ca0080d03068700097010030083203000700035010ac00c020340c700004045a30080d0300070009703c080340c04c007000040200d0311314c00700004044020140d05800700129010110200206800700004044030140d04c00700004044030080d200007
  | 7, 4, 15 => 0x4044020347e098007000040440800874088007001a7010030080d03000700035010110d0020340c700004044080080d0500b700004044030080c08800700004268020348714c007000110201e008050b400700004044080080c69800700004044080141504c00700004020024040c14c577000040440800815200007000040ec020340c14c007000040201800895030007000111e8aa0080d030007000350101102002034c07
  | 7, 5, 0 => 0x4045ac0080d0300070008801011020026ac0c70000423c080080d03047700004210180080d030007000111e8690080d0300070000424c080080d0300b7000080080d030530b4007000040440201c0d098007000040440d0301305800700004044080080d6a800700004044021b00c0980070000400c020140d14c00700035010112f8021280c700004044e70080503400700004044080080d6a400700004044086a00d030007
  | 7, 5, 1 => 0x4020770340c14c00700004044810080d05068700004044020340c6b800700004044082740d0dc00700004020020141514c00700004045ad0340c0980070001100c02034140b40070000423c0819c0d03047700004268020343714c007000040440203474098007000040206c0301314c0070001102002034ad0b400700004045640080d030007000970100306c0d030007000040442a0200201400700011020021fc0c5f0007
  | 7, 5, 2 => 0x40440825895030007000110206900805034007000112a8020340c6c000700004044340080d0cc007000040080d0301614c00700004020030081505000700004044020540c09800700004044080502204c0070003507c11020021fc0c7000040440e0080d0500070003501011020020680d70000400c0d0301314c00700004044020340c1e000700035010081e40d03053700004020020340c6bc0070000404402034e1098007
  | 7, 5, 3 => 0x4044080483203000700004044080080c6dc007000040440d050130980070003501011020020346570000404408008056d800700004020150301314c0070000424c086d40d030007000040440806c050005770000404408009b403400700004045b30080d03000700097020020340c6c800700004020180080d05000700004020020340c6c44770003501011020020c80c70001102002054140b4007000040440800831050007
  | 7, 5, 4 => 0x4044080080d031b870001103c080080d0300b7000040440806c150dc007000111240819c0d03000700004044080088708800700035010110203c0340c700004020020345114c007000110205c0340c0b40070000404408008430dc00700011124080080d03000700011020690340c04c00700035044080080c0882d700004020020502214c007000350101102002034d2700011020020345b0b4007000040440306c0d0dc007
  | 7, 5, 5 => 0x81a4020340c14c00700004044020348709800700004044300080d03000700004045bf0080d03000700097010030081503000700004045be0080d03000700004045bd0080d030007001bc044020340c6ec0070000424c080080d03000700035044020340c0982d700004044020340c6e800700004020021b015030007000040443b008c5030007000040080d0502614c00700004044080080d5ac0070001102002035b90b4007
  | 7, 5, 6 => 0x4021c50340c14c007000110d8020340c0b4007000040443e008820300070000404408009c4030007000040440806cbb03400700004045c30080d030007000110201b0140d0b400700004044081e46c030007000030080d0302d00047700004044030080500057700004708030080d03000700011020730080d03000700011020023140c0b400700004044030700d03000700004044020340c70400700004044037000d030007
  | 7, 5, 7 => 0x40840800805034007000040440808c0c08800700011020020340c720007000850440806c0d03041700004044082740c088007000c2020020540c0b4007000352ac112a8020340c700004044080701503000700035010110200201c0d700004044031e40d0300070003501011020021b00c700004268020302214c007001c701011020020340c700004044080340c7180070003501011020020347e7000040200d21c1314c007
  | 7, 5, 8 => 0x4044081e415030007000110200d031130b4007000040440806c221f8007000040200d0dc1314c00700004044080080d285cb70000404408008050340b70001f010110200504c0070003501011020020347470000404403008150dc0070000404408009ca034007000350101100c020340c700004044030080d108007000040449a0080d030007000040440806c0c0a4007000000100306c1503000600004045c90080d030007
  | 7, 5, 9 => 0x11020024040c0b457700004045d10080d030007000110ec020340c0b40070003501011020020540c70000404408008151080070001f04408009d003000700004044080240d05000700004044230340c09800700004044030480d030007000040449d0340c098007000042b0030080d0500070000404408009cf030007000350101102002034e1700011738020340c73400700004044080080d1c8007000350101102002035cc7
  | 7, 5, 10 => 0x4044080080d75c00700004044080481503000700004044080080d5d40070000f020020340c58800700004044be0084a05000700004044085d00d03000700004044080080d75800700004044087540d0300070000400c020340c75000700004044081d80d04c00700004044340080d05000700004045d30082003400700004044080080d748007000000101102009014006000040440306c0c088007000040440206815098007
  | 7, 5, 11 => 0x4044030080d77400700004020020340c770d9700035010110200d0501370000806c0d030530b4007000040448100805034687000040440800895348007000040440876c0203400700004044080340c04c0b70001f010080080514c0070000404408008291f800700125010110201e0140070000404408008c30340070000404403008bb034007001da76411020020340c70001100c020140d0b40070000404408009d8034007
  | 7, 5, 12 => 0x4044030080c0a4007000040440877c0d030007000040440806c9503000700004020024380c14c00700085044030080d03041700097010030080d0dc00700004044080142204c00700035010115a8020340c7000040440800880088007000040440e00805034007000040440800805001de700004044080ac0d04c0070000423c0806c0d03047700004044030080d0cc007
  | 8, 0, 0 => 0x7c04044080080503000801011020aa0080d03000801011020020142003400825c04044080080d0500082ac11020020340c0b400801011020020340c001cb801011780080080d03000801011020020340c40c00807c04044080080d0dc008010112040800815030008010110200264c0d030008010080080d21c0c14c008000040447a0080d03000701011020020340c5dc008044080080d1280c0b40080101103c080080d0dc008
  | 8, 0, 1 => 0x1008784020340c14c0080108f044080080d03000800035010110200203437701011020020343708800801011020021d80d030008044080080d030260b4008000040440806c0d05000701011020021580d03000801011020020340c6ec00801011020690080d0300084a40404408008150300080101100c020340c00047800004044020302209800700004044080088a030007000040440800805034007010c2044030080d030008
  | 8, 0, 2 => 0x1011020020140d0003f8044be020020340c0b400838004044080080d03000800004044080780201400701011020020140c088008010110201e0080d0500080101102002035e303000801011210080080503400801011788080080d0300080108f0440819c0d030008044080080d0302d00057801011020020540c000478010080080d030533e800839011020020340c0b4008010c2044080081503000801011020020350d030008
  | 8, 0, 3 => 0x1011020020340c79400800004044080080d2b400721404044080080d1080080d404044080080d0540c8010110201b0340c14c00801011210080340c04c0080101103c080080c08800801011020030080d03000801011204080080d0dc00800004020020340c14c007011e4044080080d03000801011008050340c09800801011020090080d03000822004044080080d0300082ac11020aa0080d03000801011020020340c6c4008
  | 8, 0, 4 => 0x1011021e70080d03000801011020020340c77000807c04044020340c09800801084020020340c14c0080000404408008150500070d404044080080d050008010110201b0347f03000801011020020340c0000b80101103c020340c098008010110201b0340c0b400801011020020340c000ee807c04044080080c08800801011020020340c79800800004044030080d0500070d48501011020020340c825c1103c080080d030008
  | 8, 0, 5 => 0x101100c020340c14c00801011204020340c00068801011020020340c7ac00800035010110200203022701011020020343700047800004044080080d16c007010a5044080080c08800801011020021b00c14c008010c2044080080d0dc008010117a8080080d03000849404044030080d03000801011020020340c000a087a411020020340c0b400801011020020340c000418010081e4020340c14c00801011020020340c7a0008
  | 8, 0, 6 => 0x1011020022840c08800801011210080080d28400801011020020540c14c00850c04044080080d03000801011020020340c7bc0087b804044080080d03000800035010110080d0302670101100c020340c0b4008010110080d0302209800801011020022280d030008010117b4080080d3000080101102002035ec030008010a5044020340c09800801011021870080d03000825c040440800805034008494040440800815030008
  | 8, 0, 7 => 0xd40404408008050340c8010110080d2840c0980080d40476411020020340c800004044360080d03000701011210081700d030008000040440806c0503400701011204080080c0880080000400c020340c00047701011020020540c0b400825c04044080340c04c0080000404408008c5030007010ac044080083103000801011020020340c5f800801011020aa06c0d0300082ac04044810080d0300080101100c020347f030008
  | 8, 0, 8 => 0x1011020020340c5f000800004044080340c44c007011f1044080080d030008010ac044080080d03000801011020026100d03000817804044080080d03000825c04020020340c14c0080117b044080080d0300080109a020020340c14c00804408784020340c0b400801011204020340c0980080108f0440806c0d03000801011020027c00d030008010110202c0080d030008010110201e00805034008000043080800815030007
  | 8, 0, 9 => 0x49404044080080d0dc0080d41f01011020020340c8010112f8810080d030008010110200203022000478010112a8030080d03000876804044080080d030008000040440800901030577000040443b0080d030007010c2044080080c08800801011020020348714c0080d4040440f020020340c801011470080080d03000801011780030080d030008011f2044080080d03000801011020020340c0019f82383501011020020340c8
  | 8, 0, 10 => 0x1011020020343714c00801011020aa0081503000801011020020341505000801011528080080d03000801011020020340c00068801011020020680d030008010c2044020340c09800801011021f30080d0300080009703c080080d03000761404044080080d030008010110200306c0d03000800011020020340c0b4007000040201b0340c14c007010a5044080700d03000800004044030080503400701011020024040d030008
  | 8, 0, 11 => 0xd404044080080d03022800004044020340c05800701011020d70080d03000800004044030340c04c0070d40429411020020340c80101102002034370b400800004044081dc0d03000701008078020340c14c0087d03501011020020340c80108f044080080d1d00080d40404550020020340c80000404408008050540070108f044030080d0300080d404044080080503400821404044080080d050008010110080d03026000478
  | 8, 0, 12 => 0x101174c080080d03000801011020020340c001f8801011020020340c20c008044080080d0302d3dc008010117dc080080d03000800004044080540c04c0070d404044080340c04c00800004020021b00c14c007010110201b0340c00041801011020020340c7d80080101100c600080d03000804484020020340c0b400801011020020340c7d40080108f04408008150300082ac04044080080d03000801011020020347f0dc008
  | 8, 0, 13 => 0x40440203414098007010110200300815030008010117e4080080d03000800004020020540c14c007010117b408008150300080d40404481020020340c801011020020340c0017d80d404020020340c14c00801011020020340c09800849404044080080d2000080d404044080080d2840c80101102060008150300080000404408008140880070114f044080080d0300080000400c020340c14c007010117b4030080d030008
  | 8, 0, 14 => 0x1011020020340c001fc8010112f8080080d030008010114ec080080d0300080101100c020340c00041801011020aa0080d0dc008010110200201c0d0300087ec04044080080d03000800011020690080d03000701011020025640d03000807c04044080087f03000849404044080080c08800801011020180080d03000801011020020340c4d00087e804044080080d0300080101102002030220a400825c0423c080080d030008
  | 8, 0, 15 => 0xd404044080080d030478010110201e0080c00057825c04020030080d0300080108f044080080d0dc0080101102002030220b400801011020020340c5880080d40430811020020340c801011020020540c000418011ff044080080d0300080101102002034e1030008010117f8080080d03000801011021fd0080d03000849404044020340c098008010110209d0080d030008010ac044080080d19400801011020020302214c008
  | 8, 1, 0 => 0x10110201b4040d03000807c04044080080d050008010110080d1fc0c09800801011022000080d03000801011020600080d0dc008010112f80807802030008010110080d030260b40080101103c080080d05000800004020020348714c00750c04044030080d03000849404044087840d03000800004044080343704c007010ac0440806c0d03000825c11020020340c0b4008010110080d0302614c00862004044080080d030008
  | 8, 1, 1 => 0x1011020020140d1c80080101120408008950300082ac04044aa0080d030008010080086c0340c14c008010110214b0080d030008010110201b0340c00068880804044080080d03000801011020030080d0dc00800004020020343714c007010117b4080080d0dc008000110201b0340c0b400780404044080080d030008010c2044080080d0cc0080001f0101102002014007010110218b0080d030008214040440800805034008
  | 8, 1, 2 => 0x1011020ca0080d0300082ac040440806c0d03000800035010110200203414701011020aa0080c08800801011020020341408800801011470030080d03000800004044080080d0300b70101100c020340c0019f8010110200203487030008010ac044030080d03000821404044080340c04c00801011009540340c09800800004044080087603400704408078020340c0b4008010110201b0344a030008010110200d0540c04c008
  | 8, 1, 3 => 0x4044810080d03068700004044020140d0980070108f044080080c0880080001100c020340c0b4007010112a8020340c09800821404020020340c14c008010080080d0540c14c0080101100c024040d030008010ac0440800815030008010110200203437000418010110a8080080d03000801011020020340c00017800004044080080508800701011210810080d03000800004044080082b03400725c04044080080d144008
  | 8, 1, 4 => 0x101100c020344a03000801011020020340c46c00801011020020340c3e8008010110080d030266ec00801203044080080d03000801011020790340c14c008390040440806c0d03000800004044080302204c007000040440e0080d030007010110200240415030008010110201b0340c0980080d52501011020020340c8010110209d0340c000418010110207c0080d0300080101100c020340c000688000040440800882030007
  | 8, 1, 5 => 0x2ac04044030080d030008010115cc080080d03000881004044080080d03000801011020020540c00068800004020180080d03000701011020600080c0880080101102002068150300080d404044080080d0305380108f044020340c09800855c04044080080d03000801011020020340c6d800800011020020540c0b4007010110201b0340c00057801011204080080d0500080000404408008310300070d411020020340c0b4008
  | 8, 1, 6 => 0x10a50443e0080d0300082ac0404408008150300080d404044080080d1fc0c801011020d70081503000801011180020340c09800801011020030080c08800800004020020302214c007010117b4080080c088008010110200256c0d030008010112f80806c0d03000801011020020800d0300080d404044080080d0302d881404044080080d0300080101100c020351f0300082f404044080080d030008000040440d03013098007
  | 8, 1, 7 => 0x7c0404408008050340080101100c020340c000578010ac044080080d0dc00839004044030080d03000801011020020341400047801011020020340c5e000801011020050340c04c008044080080d0302d0017680108c04408008050340080101100c020340c0980080101103c0800805034008010c2044080080d050008010110200203606030008000040080d0302614c007010117b4020340c0980080107d044080080d030008
  | 8, 1, 8 => 0x25c04044080080d0300b801011020020340c3dc00801008008050340c14c00801011020024040d0dc00801011824080080d030008010112f8030080d030008010ac0440808c0d03000801011020790080d0300080101103c080340c04c00801208044080080d03000839004044080081503000801011020020540c098008010080080d030534bc00801011020020302200041801207044080080d03000801011020020340c1e0008
  | 8, 1, 9 => 0x101102002030227bc008000042b0030080d0300070003501011020020140d70101182c080080d030008010112f80800815030008010117f8030080d0300080101102002034370006880d404044082a8020340c8010a504408008050340080001102002034370b400707c04044080340c04c00882804044080080d03000801011020020340c0003f8010110080d030260004180101179c020340c09800801011020020340c5b4008
  | 8, 1, 10 => 0x1011020020140d28400801011020020340c001de8010110220d0080d03000800004044be0084a030007010a5044080340c04c0082ac04044080080d0dc00825c040440e0080d0300080d40423c11020020340c807c04020020340c14c00849404044080780d03000800004044340080d03000701011020020360c03000801011020020344a0dc00800004044080240d030007010111b8080080d0300080100f020020340c14c008
  | 8, 1, 11 => 0x101102002035d00300080d404044080080d6ac0c801011020020340c6c80080101120408008050340080d40404408180020340c821411020020340c0b4008010110080d0317e09800807c04044080090103000883c04044080080d030008044080080d0540c0b4008011e9044030080d03000801011020020340c0018a80101100d8b0080d03000800035010110200d03013701011838080080d030008010110200d0302204c008
  | 8, 1, 12 => 0x1011268080080d03000800035010080080d03053701011022110080d0300080d404045ed020020340c8010080080d0302214c008010110200d2840c04c0082203501011020020340c80001f044080087f030007010110200203437098008011e9044080081503000800004044080081a034007010ac044080080c088008010a5020020340c14c00884004044080080d03000849404044080080d05000800004020790340c14c007
  | 8, 1, 13 => 0x101102002034140b4008045ce020020340c0b400839004044087840203400801011020024040c08800801011022140080d03000801011328030080d030008010ac044020340c09800801011204080340c04c00801011020020341414c00807c04044080084a0300080101102002034370005780000404408008320300070101184c080080d03000825c04044080080d0300080d4040440800c020340c801011020020340c848008
  | 8, 1, 14 => 0x101122c080080d030008000110080d030260b400701081020020340c14c0080d404044080080d03041801011009010340c098008010110203e0080d03000801011020020140d00047801011020020302200068801011020020347f050008010080080d030532c4008010080080d2840c14c008010c204408008050340080001102002030220b400701215044080080d030008010112f8080080d0dc00801011020020140c000578
  | 8, 1, 15 => 0x7b83501011020020340c801219044080080d03000801011021e100815030008010112100806c0d0300080d4040440861c020340c886004044080080d030008010110080d1280c09800885c04044080080d030008010110200d03013000478010111e8080080d03000801011268020340c14c00801216044080080d0300082ac04044080080c088008010c2044080340c04c008010110080d030260006880101100de10080d030008
  | 8, 2, 0 => 0x10110209e0080d03000801011020aa0080d050008010110200203022098008010080080d0305300047800004044030080d0300070121b044080080d03000801011868080080d030008010c2020020340c14c00801011020022ec0d030008000ab044aa0080d03000700004044080080703400704408008050340c0b4008011e9044080080d0dc00801011680080080d0300082ac04044020340c09800800004044080086c030007
  | 8, 2, 1 => 0x10112f8080080c088008010110080d030260005780108f044080080d05000807c11020020340c0b4008010110080d030260017d839004044020340c098008011a2044080080d03000823c11124080080d030008000040440800815030007010110201e1800d0300080d404044080080d03000801011020020340c6c00080440f020020340c0b400801011020020340c87000800004044080080d38400739004044080080c088008
  | 8, 2, 2 => 0x29411020020340c0b40080d40404408009010340c801011020020140d14c0080101121008008150300087683501011020020340c869c04044080080d030008010112f8020340c09800801011020600080d0500086f004044080080d03000801011020020361e03000849404044080080503400825c04044080083203000800004044080341404c0070d4042b011020020340c801011210030080d03000801011020028740d030008
  | 8, 2, 3 => 0x10110200d0301314c008011e9044080080c088008010080080d03053000d9800004044080080d21c0070d404044080080d03068801011020020140d0b400801011022200080d03000801011020030080d05000825c040440806c0d03000800035044080080d0302d70101187c080080d03000800004020020341414c007044080080d030220b4008010117b4080080d05000801011020020340c00176821411020020340c000418
  | 8, 2, 4 => 0x1011020021b00d03000801223044080080d0300080108f020020340c00047804481020020340c0b4008010110200d1fc0c04c008010110200203414000418011e9044020340c09800801011888080080d030008010110200d030130b40080d4ab01011020020340c849404020020340c14c008010110200283015030008044080080d2840c0b400801011020020340c0022180d404044080080d1280c821404044080080d030418
  | 8, 2, 5 => 0x3c804020020340c14c00825c0404408008150300080d404044080080d03057801011020aa00805034008010080080d1fc0c14c00804408898020340c0b40080d4e401011020020340c800004044080081a0540070d404044080080d030268010080080d030530b400801011020020362503000801011020020340c89000800004044082740d03000725c04044030080d03000801093020020340c00041800004268020340c14c007
  | 8, 2, 6 => 0x1011022280080d03000801011020aa0340c04c0080108f04408008050340080101102002014560340080d404044be020020340c801011021e10080c08800801011210087840203400801011020020340c354008044080080d0302d00047801011020360080d030008011c2044080080d030008000040440306c0d03000730811020020340c0b40080100800c020340c00047801011020020340c00227821404044080080d030008
  | 8, 2, 7 => 0x108f044080340c04c008010110201e00815030008380040440800805034008010ac044080080d05000801011738080080d0300080440f020020340c0004186203501011020020340c801011020600080503400801011124080080d03000801011784020340c09800801011020020340c1c800800004044080140d04c007000040440806c150300070101100c1e0080d0300080d4040440806c0d030008000040440800843030007
  | 8, 2, 8 => 0x122a044080080d03000800004044020340c098007010111e8020340c0004180d4047a411020020340c801011020024040d05000801011020030080503400801011020020340c75000800004020020140d14c007010117b408008050340083e011020020340c0b400800004044080080c08800749404044360080d030008010082a8020340c14c008010110203b0080d03000804481020690080d03000801229044080080d030008
  | 8, 2, 9 => 0x11d9044080080d030008010110080d030261e000801011020020344a05000801011020020340c05800801011020020340c4bc00801011020030340c04c00801011020028ac0d030008000040200d0301314c00701011210080080c0880080101102002034140006880000404403008150300070d404044030080d03000825c04044080080d0dc0080107d044020340c0980080108f020020340c14c0080001102002034140b4007
  | 8, 2, 10 => 0x10110200d0301300041823804044080080d03000800097010030080d030007044080080d030530b40080100800c020340c14c008011ed020020340c14c008000040440806c0d0dc0072ac04044080080d050008011e90447c0080d03000849411020020340c0b400801011210020340c09800801086044080080d0300080d404044080081503000801011020022280c00041801008180020340c14c00801011020020140d000418
  | 8, 2, 11 => 0x122d044080080d030008010080080d031dc14c008010110200203414000578010110201e00805030008044080080d1fc0c0b40080d40404408784020340c807c04044080080d030008010110200203414098008010110200203022001de88b004044080080d030008044080080d0302d7340080108c044080080d030008010110201e0080d0dc0080101103c080080d030008010a504408008820300080108f044080080d030478
  | 8, 2, 12 => 0x1011020026100503400825c04044080080c08800800004044081e40d0300070101102002034ad030008010112f8080080d0500087d004044080080d030008010118b8080080d0300080108f04408008c503000801011540080080d03000800004044030080d0dc0070101102002034ad00041801011020020340c000a68214040440806c0d030008000040440800805000577010110201b03415030008010080080d03053000418
  | 8, 2, 13 => 0x40440806c0c08800701011020020150103400801011020020340c104478010112e8080080d03000801093044080080d03000801081020180080d03000825c04044020340c09800804408009930340c0b400801011020020340c45800807c040440807802030008044080080d031770b40080000404408008150dc0070101188808008150300080d404044080080d0dc008010ac04408008050340080003501011020020340c7
  | 8, 2, 14 => 0x1011204080080d030008011e904408008ae030008000040447c0080d03000701011020020140d00068801011020020340c0005f801011020770080d0300080108f0443b0080d0300080d40404484020020340c80000404408008bb03400700011020020140d0b400721404044030080d03000801011020020345b030008010ac044080340c04c0080101100c02034150300082d404044080080d030008044082a8020340c0b4008
  | 8, 2, 15 => 0x2ac04044080080503400801011078020340c0980080000404408008221f8007000110200d030130b400701011204082580d030008010ac020020340c14c00801011021010340c04c00823c11020020340c0b400821404044080081503000848004044080080d03000800004044080080c0a400700085044080080d030417000040441b0340c098007010110201e0080c088008044080080d0302d474008011e9044080080d050008
  | 8, 3, 0 => 0x10114a8080080d030008000080080d030530b4007045ed020020340c0b400801011020020340c00047801011020020340c38c008010c2044080080d0300080101174c080080503400801008009010340c14c008010110200d1280c04c00800004044030080c088007010110201b0140d03000804408180020340c0b4008010110080d0302654c0084a404044080080d03000801011022260080d030008010110200d03013000688
  | 8, 3, 1 => 0x1011020c40080d03000800004044020340c1e0007010080080d1280c14c008010110200e0080d0300080101103c0806c0d03000800004044080089503000739004044080080503400849411020020340c00041801011204080080d03068801011020020140d0980080d404044080080c088008010080080d0305300068801011020020340c0022f80000423c080080d0304770440800c020340c0b40082ac04044080340c04c008
  | 8, 3, 2 => 0x101100c020140d030008010f8044080080d030008044080080d0302d00041839004044080340c04c00801231044080080d030008010112f80800805034008010110200d0301309800801011020020340c0023080101102002014070340080d49701011020020340c82ac04020020340c14c0080101100c020340c05800800004044020540c09800701011020020340c0013780d404044020340c09800807c040440806c0d030008
  | 8, 3, 3 => 0x10080080d0302614c0080000404408008ae030007010110201b0340c08800801011020020141503000800011124080080d030007010a50440806c0d03000801011020020345b0006880101112c080080d0300086f004044020340c098008010118cc080080d030008010110080d8780c09800821404044080080d0dc00825c04044080480d03000801011022320080d030008010110200d030130005780101102002034150dc008
  | 8, 3, 4 => 0x4044080083708800701011020020340c0a4008011e904408008050340080101103c08008150300080d40404408078020340c80101102200008050340080000424c080080d03000707c04044030080d03000801011020020340c000d98010c2044340080d030008010080080d03053000578044080080d7b00c0b400839004020020340c14c0080101103c030080d030008010112f8080340c04c00800035010110201b0340c7
  | 8, 3, 5 => 0x39004044080080d28400801011020020302289000801011020020340c14c008214040440800843030008000040440203437098007010a5044030080d030008044082a8020340c000418010112040806c0d0300088d404044080080d03000807c04044080081503000801011204080080d348008010118d0080080d030008010be020020340c14c008011e9044080080d350008010110201b034a103000801011020024040c000578
  | 8, 3, 6 => 0x21404044080080c088008010112f8080084a0300080003501011020020540c701011020340080d030008010a5044080081503000800004044080080d1c800725c0403c080080d03000801011020020340c0b40082b011020020340c0b400801011020020340c734008010ac020030080d030008000350101100c020340c70101100c020340c08800801236044080080d030008000040449a0080d03000700004044080080c134007
  | 8, 3, 7 => 0x44080080d0302d00068801011204030080d03000821404044020340c09800801011020020363803000800004044080080d2f0007010110080d0540c098008010110201b0340c0004788dc04044080080d030008010c2044080f00d03000849404044081800d030008010c20440806c0d030008000040443e0080d03000704408009010340c0b4008011e9020020340c14c0080101100c02034a10300083c804044080080d030008
  | 8, 3, 8 => 0x101102002054a103000801011020025500d03000801011021e100805034008000040448b0080d030007
  | 9, 0, 0 => 0x1011020020340c0980082ac04044080080d03000801011020020344a03000801011020020340c00068800011020020340c0b400701011020024040d030008010ac044080080d03000801011020020340c00041801011020030080d03000800004020020340c14c007010117b4080080d03000801011020600080d03000800004044080340c04c0070108f044080080d03000800004044080080503400701011020aa0080d030008
  | 9, 0, 1 => 0x21404044080080d03000801011020020341503000800004044080080d0dc0070000404408008150300070d404044080080d03000800004044030080d030007010110201e0080d030008000040440806c0d03000725c04044080080d03000801011210080080d03000800004044080080d03000701011021e10080d030008011e9044080080d030008010112f8080080d03000801011020020340c00057839004044080080d030008
  | 9, 0, 2 => 0x1011020020340c0b400801011020020340c14c00849404044080080d03000800004044080080d05000701011020020340c000478010c2044080080d03000801011204080080d0300080101102002034a10300080003501011020020340c701011020020340c088008010a5044080080d03000807c04044080080d0300080101103c080080d03000801011020020140d03000800004044020340c09800700004044080080c088007
  | 9, 0, 3 => 0x1011020020347f030008
  | 10, 0, 0 => 0x4044080080d030007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03800000003f3f000000ff7ec00f000000000ff0000000001fc0e039f9f7ef83f3f7e7eeeff7ef80000000000ffffffffffc00000fc000000003c000000000ff80000f07f81fc00ff01fe03c001fcf000000000003f3f000000fc7ec3ffffffffff0000000000000000
  | 0, 1 => 0x3ffff800000000003f000000000f0001fffc03fe0000001e1e78f03c3c7878ccfc78f380e66659b20cccd999aab8d9aafffe000000000000000000000000f07879e3c0ff0000000001fc003c1ffe7ff03fc07f80f0007f3ff007ffe000f0001fffc03fe00f
  | 0, 2 => 0xfc01fff800000000000000000000fffffffff0fffffffffc01fff000000000003c3c000000fc78c380e00000000cccc0000038d9a0fc3e01f80ffc03f807f0fff80c00f000000000ff01fe03c001fc0fffe0000003ffff800000ffffc00fff8781c300f0fe1e0cff01cc
  | 0, 3 => 0x1e1e78f3fffffffffffc78f00f07ff9ffc0fff1ffe3f3f1fff0001f807e003f3f7e7eee007e380f066019800ff0198028001fca03c000000003fc0000000007f0380e66659b20fcfd999aabfdfbafc3e001800fc03f807f0fff80c3fff8000000f0000000003fe000
  | 0, 4 => 0xfffffff800000000000000000000ff8001fff0fffe0003fc01ff0fc000000003c000000000ff80000ff8001ffff0001fffc0001ff003c1fe000003fc07f8000007f3ffff87861c3f0f0e1e1ccc0e1c3fc380000003ff3f000000fffec38007e7c00000001f9f803fc00e
  | 0, 5 => 0x1f9e7ef03f3f7e7eeefc7ef80007f81f800fc01fe038001f8fffffffffffc0000000000fffffc0f000000000fff0000003f1ff0e039e1e78f03f3f7878ccff7ef00000000000ffffe000003f1e30fffe0000003c3c38000000387000f00000000ffffe000003f1ff0
  | 0, 6 => 0x1fc66669937cccc9999551c99540007f80000f0001fffc000000f00000000003fffffffffffffffff007878000f0001e1e003fe00ce03981860c03333606088e366a000000000000f0f1e1e333f1e300001e1e00003c3c787800fc78f3f000000000f0000000003fe000
  | 0, 7 => 0xe039f9f7ef80000000000000003f006664000f0001999803fe00a03c000000003ffc7878cc007f000f07801e000ff01e0030001fccfc01fff8003c000000000ff800000066019800fcfd999aabf1fba03c1ffe7ff03fc07f80f0007f3ffff800000000001fffffc0000f
  | 0, 8 => 0xfffe000000000000000000000000007ffffffffffffffffffffff03fe0007fffc0007fff00ff803ff0e0000000f0000000003fe0000001e1e78f03c3c7878cc00000380e66659b20cccd999aa80000000000000000000000000000000000000000000fcfdf9fbb800000
  | 0, 9 => 0xe039f9f00003f3f7e7e00ff7ef80f07ff9ffc0000000000000000fffffffffffc3c3ffffff03873fffffffffffffffffffffc00000fc000000003fc3c000000fff8c0000787800000001e1e003f000c00000000003ffff800000000003f000000000f0000000003fe000
  | 0, 10 => 0x1e1e78f0000000000000000000000000000fcfdf9fbb800000e039f9f7ef8000000000000000380e00000000fcfdf9fbbbfdfb00001ffffffc00007fffff00003c00007861c30f0f01e1ccff1e33e038000000033336666aae36683fff800000000001ffffffffff0
  | 0, 11 => 0x3c1ffe7ff00000000000000003fff8000000ffffffffffc00000e03800000003333000000e366800007f819800cc01fe02800198ffc39fffe6c833336666aae366a80007e79fbc0fcfdf9fbbbfdfbe0001fffffffffff80000000003c7f1ffffffff0303fffffc0204f
  | 0, 12 => 0x3c1fe07f003fc0000000007f03f007e7c000f0001f9f803fe00ee03999900003333666600e366abf007ffe0000fffe0003fc01ff0e039f9f7ef83f3f7e7eee0000000007879e3cf0f0e1e1ccc0e1c303c1fe07f003fff7ffefe007f3fffffffffff0ff01fe03c001fcf
  | 0, 13 => 0xfffffffff8000000ffffe0000000000003c1f807e003fc07e00e0007f380007ffffff0f0f1fffffff1e3f03fffff80003fffffff00007ffffff87861c30f0f1e1e3300e1c300000000003c0007fff00000003f007ffe0000000000000000000
  | 0, 14 => 0x3c1fe07f003ffc7ff8fc007f3f80e66659b20fcfdf9fbbb8d9aa0001fffffffffff800000ffffc380e66659b20cccc0000038d9a000000000003c0000000000000007f18182041f030206044402041fc01fff80003fff8000ffff803ff000001ffff00000003fffe000
  | 0, 15 => 0x3c3c7878cc00000380e060418200c0c1818880c182fffe0007fffffff8000ffffffc3f007f80000f0001fe0003fe00fe039f9f7ef83f3f7e7eeeff7efbf007ffe000f0001fffc03fe00f03c1ffffffc3fc07fffff007f3c0ff80000000fffe00000001ff0
  | 1, 0 => 0xe039ffffffc33337fffffe366bfffff878000fffffe1e003ffffcfffffffffffffffffffff000003f0e7fff9b2fcccdfffeabff9affc01fff80000000666600e3002800060618300f0f1818223f1e38fffffffffffc0007fff00ff803c00066019800cccd999aa80198a
  | 1, 1 => 0xfffffffffffffff800000ffffc3fff8000000ffffffffffffffff0001ffff8f03c3c7fffccfc78ffffffe7dfbeffffff9fbbbffffefc01ffff8f3c0007fff00ff803c0007879e3c0f0f1e1e333f1e3c00000000003ffffffffff00003c0007879e3cffffffffffffffff
  | 1, 2 => 0xfffe0000003ffffffffffffffc00f07f81fc000001fe00000000f0001e1e78f00000787800fc0033f0e7fff9b20cccd999aabff9affffe0000003ffff800000ffffc000000000000f0f0000003f1e30fffe0000003c3c3878733038703f0fe67f9bf0cccd999aabff9ba
  | 1, 3 => 0x3c1fffff003fc07ffff0007f3c00000000000fff1ffe3f00000003c1fe07f003fc07f80f0007f3c0f07f9bfcd0ff01fe67d401fcf1fc06669903ccc01999501c9917f007fffffff0001fffffffe00f1fc66669937c0c09999550081140007879e3c0f0f1e1e333fffff
  | 1, 4 => 0xffffffffffc000000000000003c0f07f81fc00000000000000000ffff99966cbffffe666aaffffe800000000000f0f0000003f1e30fc01e1e0003c000000000ff80000fff879fff0fffe0003fc01ff0ffffffffffc33336666aae366abf0e7fff9b20000000000000000
  | 1, 5 => 0xe039fffe6c833337fffaae366bc0007801e000f0f1e00303f1e3ce03999966c833336666aae366abffffffe000ffffffffc03ffffffc01fff8003ffffffffffff803c0000000000f0001fffc000000003c1fe07f0000000000000000000f07ffffff0ff01fe03c001fcf
  | 1, 6 => 0xfffffe07f0000000000000000000000001e3c0f0f0000333f1e300001ffffffffffffffffffffffff007ffe03ff0001fffc3ffe00f0001fe00003c0007fff00ff803ff007fffffff0001fffc03fe00f0001e1e78f000007878cc0000300ff8001fff0fffffffffc01fff
  | 1, 7 => 0x3ffffffff00000003f007fffe3cff0f1ffff33ffe3fffffffffffffffffffffffffffc7f18000000f333200000072650e039f9f66c833337e7eaaff66b80f00000000ffffe00000001fc0e039f9f7ef800007e7e00ff00380ff807ffff0fffe01fffc01ff0
  | 1, 8 => 0xfc3e01f80ffc003800703ff80c07f1981860cf3332606110726540001e1e78f03c3c000000fc78c00007ff800000001ffe003f000fe039ffffffc3f3f7fffffff7effffff879e3cfffffe1e333ffffcfc01fff8003c000787800ff803380066659800cc01999a838d98a
  | 1, 9 => 0x3ffffffffc3fff8000ff007fff8007ffc00000001fff803fc00ffc3e01f80ffc03f800000ff80c3fff8000000fff00000003fffc003c00007f003fc00000f0007f03fffffffffff0000000003fe000fffe1e00703c3c387803003870c0f07f81fc00fff1ffe3f001fcf
  | 1, 10 => 0x3c1fe07f003ffc7f80f0fc7ffffff8000000ffffe000003ffff0000000000003fff8000ff007fc380e66019800cccd9802838d9aafc01ffff8f3c0007fffccff803f80e66659b2000019998038c00a03c06601903cccc99995500191780e000000000c0c0000000c180
  | 1, 11 => 0x1fc60609937cccc8181550099447f1999a64df000066640072005e03999966c83fffe666ffe366ab80e7e7dfbe0cccd999aab8d9aaffffffffffc00007ffffffffffc0f000000000fff000000001fc00001ffffffc00000000000000000007879e3c00000000003f0000
  | 1, 12 => 0xfc39ffffefbc0007fff00ff803c0f1800064df333266655472655e03999966c833336666aaff66ab80e66659b2fffffffffff8d9aa0000000000033336666aa00000380e0000000000000000038c000e039f9f7ef833336666aae366ab80e7e7dfbeffffffffffffdfbe
  | 1, 13 => 0xfc01fffffffc0007fff00ff803ff007fffe3c00000000000000001fc61e1870fc0c087873300810ff0f8000000f00fe01fc3ffe030fc3e01e00f3c03f80780cff80c00ff8001fc00fffe0003c001ff0fc01ff90003c0007fe600ff803c0007879e3c0f0f1fffffff1e3f
  | 1, 14 => 0xfffe00000000000000000ffffc380e66659b20ffff999bff8dffa0001e1e78f03c3c7878ccfc78f3f0f807e03ff00fe01fc3ffe030fc01fff8003c000000000ff803c0007ffffffffffffffffc0000ffffe01ffffc3fff8000ffffffc3ffffffffff00000000003ffff0
  | 1, 15 => 0x1fc66669937cccc9999551c9957f0e7ffffbe0cccd999aab8d9aa0001ffffffc00007fffff00003ff007ffe000f0001fffc03fe00ffffe0000003c000000000ffffc0000000000000001fffffc000000001e1ff8fc3c3c787fcffc78f3ffffffffffffffe000003fffff
  | 2, 0 => 0x3fe0007ffc3fff8000ff007fc380e66659b20ffcdff9beb8d9aae03800000003333000000e36683f0e7ffffbe0fcfdf9fbbbfdfbe00001e1870c000007873300000c0007ffffff0f0f1e1e333f1e3cffffffffffc3c3c7878ccfc78f380e00000000cccc0000038d9a0
  | 2, 1 => 0xe03800066c833330000aae366800007879e3c0f0f1fffffff1e3cfffe00000003c3c000000fc78c00f07f81fc00ffcdff9be801fcffffe0000003ffff800000007f03f007f80000f0001fffc03fe00fe039e1e78f03333000000e36683f007fffe3cf0001fffc03fe00f
  | 2, 2 => 0xffc00000003fffc000000ffffc3ffffffffff0fffe0003ffffffffffe1e18003c3c387870003870f80e66659b20fcfdf9fbbbfdfbefc3e0000003c03f800000ff80c00007ff8000f0001fffc03f000f0001fe00003c0007f800000003ffff8000000ffffe000003ffff0
  | 2, 3 => 0xfc000380e00000000cccc000003fd9a00001e1e78f00000000000fc78f3f007879e3cff0f1e1e333ffe3c00000000003c3c387873303870f80e7e7dfbe0fcfc000003fdfb00001e1e78f03ffff878fffc78f380e667f9bf0cccd99febf8d9aa
  | 2, 4 => 0x3fc3c7fffcc0000000f07f81fc000001fe000001fcf03c1fe07f03ffffffffff007f3f80066019800cc019802838d98a0001ffffffc00007fffff00003f80e66659b20cccd999aab8d9aae3f800000003fff000000ff7fc00f07ff9ffcffffffffffff1fff
  | 2, 5 => 0x1fff800000007fff0000003c0007879e3c00001e1e003f1e3c0001e1e78f03c3c000000fc78f00f000000000ff0000000001fc0fc3801f80cbc033007f0aff80800007879e3cff0f1ffff33f1e3c00000000003fffffffffffc78c3f0e7fff9b20cccd999aab8d9aa
  | 2, 6 => 0x1e1e78f0000000000000000380e7e7dfbe0cccd999aabfdfbefc01fff8003c000666600ff8028000000000000000000003ffffffffe0000003ffff800000ff8003f007ffe64df0001fffd57fe00f0001e1e78f03ffff878fffc7ff380e6665fbe0fcfd999bbb8dfba
  | 2, 7 => 0xfc3e01f8003c03f807f00ff80c3f0f807e03ff000001fc03fe00003fe00066c83fff8000aa007fc00007ffffff00001fffc000000ffffffffffffffff80000000000380e66659b20cccdffffff8d9af0001e1e7ffc3c3c7878fffc78f00f07f81fc00ff01fe03c001fcf
  | 2, 8 => 0xfffe0000003ffff8000ffffffc07f1999a64df030206044472655fffe1e1870fc3c38000000387000000000000fffff999aa800000fc000000003ffffffffffff80007f18000000f333266655472650e0399997ffc33336666ffe366a87f18182041f333266655472655
  | 2, 9 => 0xfffe0000003ffffffff00ffffc3f0e7fff9b20cccdff9aab8d9af03fe0007ffc3fff8000ff007fc00f07f81fc00fffffe03fc01fcffffffffffffc0007fff00000003f0e0000000fcccc000003ff9a0fffe1e1870fc00007870003800ffff8604182f0f0e1818880e1c2
  | 2, 10 => 0x3fe0007ffffffffffffffffffffffe6659b20000000000000000e039e1e00003333787800ff66b00fff879fff0ffffe1e3fff1ffc000000078f03c3c0000cc0078c3f0e00000000cccc0000038d9a0003800066c833336666aa0066800000000000ffffe000003ffff0
  | 2, 11 => 0x1e1e78f03ffc7ff8fcfc78f3fff8000000ffffe0003ffffff0e03f99966fc333fe666afe366e80f07f81fc00fffffe03fc01fff000000000003fc07f80f0000003f0e66659b20cccd999aab8d9aafffe00000003fc0000000007f000f07f81fff0ff01fe03fc01fcf
  | 2, 12 => 0x3c1ffffffc3fc07f80f0007f3f80e66659b20fcfdf9fbbb8d9aa0001980660033336666aae366abf007ffe000f0001fffffffe00ffc01ffe0003c0007ff800ff803c0007ffffff000000000000000ffffe0000003f333000000ffe6800f07f81fc00ff0000000001fcf
  | 2, 13 => 0xe001f9f7e003f007e7ee0ff7e380007879e3c0fcfdf9fbbbf1e3c03fe000070c03c3800033000703ffffffffff00000000003fe00fe039ffffffc33336666aae366abf000000000f0001fffc03fe00f03c000000003fc07f80f0007f3ff0e7fff9b20cccdf9faabfd9ae
  | 2, 14 => 0xffffffffffc0000000000ffffffffffffffff0000000000000000e03999966c833337fffffe366a80f07f81fc00ff01fffffc01fcffffffff8003c0007fff00ff803f80e66659b20fffdfffbfb8d9aa00000000003ffffff80f00000000f00001fc00fffe0003fc01fc0
  | 2, 15 => 0x1fc60000003c0c0800000008103ffffffffff0fffe0003fc01ff003fe0007ffc0000000000000003fff87861c3000000000000e1c30001e1e78f3fffff878ccfc78f380e7e7dfbe0cccdf9fbbb8d9ae0001e7ef9f43c3c79f9ddfc78f40000001fff000000003fc00000
  | 3, 0 => 0x3c0007fff00ff803ff0e7ffe0000cccc0000038d9a00001e1e78f3ffffffffff000003ffffffffff0fcfdf9fbbbfdfbefc01fff8003c0007fffffff803c0000000000ffffffffffc01ff0fc01fff8003c0007f8000ff803f80e00000000fcfde1e3338d9a0
  | 3, 1 => 0xfc01fff870fc0007fff33ff803c0ff80001c30fffe0003fc01ff000000000003f3337fffaa0000000f000000000ff0000000001fc000000000003c000000000000003ffffffe000000000000000000000000000003fffff878cc000003f007ffe000ffffffffffffffff
  | 3, 2 => 0xe03800000003333000000e366807f1999a64df333266655400000000000000000000000000fc000380e66659b20cccc0000038d9aaffffffffffc3c3c7878ccfffffc0000000000fff01ffffc000000e039ffffffc33336666aae366bf80e66659b20cccd999aab8d9aa
  | 3, 3 => 0xfc00000000000000000000000000ff8001fff0fffe00000001ff00001ffffffc3c3c7878ccfc78fc0f07f81fc00ff01fe03c001fcf03c000000000000000000000003f007879e3cf0000000003fe000fffe0000003fc3c000000fff8c3f006664000f0001fffc03fe00a
  | 3, 4 => 0xfffffff8003fffffffffffffffffff87861c3f0f0e1e1ccc00000fc01fff8003c0007fff00ff80000ff80000000fffe0003fc01ff000000000003c000000000000003ffffffe000ffffe000003ffff0000000000003c3c7878ccfc78f3ff00000000fff00000003fffc0
  | 3, 5 => 0x1ffffffc3fffffffff007ffc0ff8001e3c0fffe00033001ff003c1fe07ff03ffc7f80fc007ffff007878000f0001fffc03fe00c000000000003c3c7878ccfc78f380e66659b20cccd999aabfffff1fc66601903cccc9980501c99540f07f81fc00ff01fffffc01fcf
  | 3, 6 => 0xfffe1e1870fc3c387873303870ff0f8006003f000e001c0c0e00003c000000003fc0000000007f0380e7e01f800fcfdf80383fdfbee001ff90003c0007fff00e3003fffffffffff00001fffffffffff0000000000000007fffff00003c0ff8001fff0000000000001ff0
  | 3, 7 => 0xfc39fffe6cbc0007fff00ff803ff007ffe000f0001fffc000000ffc000000003c000000000ff80000ff8001fffffffffffffc01ff0000000000003fff8000ff0000000ff8787fff0fffe1e1ffc01ff3e03999966c80000666600e366abffff879e3c0000000000000000
  | 3, 8 => 0x3ffffffffffffffc3f0f8064032f00fe01982bfe03003c1ffe7ff03fc07ff8fc007f3c0007879e3c0f0f1e1e333f1e3cfc01fff8003c0007fff00ff803ffff8000000fffffe1e333ffff003fe666fffc3fff9999ff007fd400066019800cc019802800198a
  | 3, 9 => 0x3c3c000000fc78c3fffffffffff0001fffc03ffffffc01fff80000000000000ff803f80e00000000cccd999aab8d9aae03999966c800000000000000007f1f879e3cff3f3e1e333f3e7cfc3ffff80ffc0007fff00ff80ffffffffffff0fffe0003fffffff
  | 3, 10 => 0xe0399f9e7cc333367e7bbe366ac7f1999a64df33320000007265003c7fe07f343fccff80f5007f7ffff80000000cccc0000038d9a0fc39ffffefbff3f7fffeefffefc7f1999a000f333266640072655fc000000003c000787800ff800000000000000f0f1e1e33000000
  | 3, 11 => 0x3c1fe1ff0c3fc07f87f3007f3ffff87861c30000000000000000e03999966c80000000000e30003ffffffffff00001fffffc0000fe039fff66c833337ffeaaff66bc0000000000ffffffffffffffff00000000003ffffffffff00000380e00000000fcfc0000038d9a0
  | 3, 12 => 0x3fffe07ffc3fffff80ff007ffff0f807e03f00000000003fe03000000000003cccc9999551c9957fffffffe3cfffffffff33fffffffffffffffc3c3c7878cc000003ff07fffffcffff1fffff3fffffe3f9ff97fc83ff37fe6fae37fbff0e66659b2fcccd999aabff9aa
  | 3, 13 => 0x3c3c38787330000000f07f81fc0ffffffffffffffffffc1fffff03ffc07ffff0ffff3fffffffffff0cccd999aabfffff003e00000fc003f80000f0000c3f007ffe000ff0f1ffff33fe00ffffffe07f03ffffff80f0fffffc7f1999a64d0000000000072655
  | 3, 14 => 0x3c1fe07f03ffc07ffff0007f3c000007e03f0000001fc3c0000000000000003c03f807f0fff80c380e66659b2fffffffffffffffffc01fff8003c0007fff00000003fffffff9b2ffffffffeabffffffffffffffffffffe666aaffffebffff879e3c0f0f1e1e333f1e3c
  | 3, 15 => 0xffffe1e78f3ffff800000ffffc3ff07f81fc0fff01fe03c3fffcfffffffffffc3ff37fe6fae37fbffffe6659b20000000000000000fc01ffff8f3fffffffffffff8ffff07ffffc0ffffffffffffffcffc000000003ffff800000ff8003ffff879e3c0000000000000000
  | 4, 0 => 0x3ffffe666aa000003f007ffe00000001e1e003f000cffffe1e78f3fffffffffffffff3fffe6659b2fffffffffffffffae03999966cbffffe666aae366abffffffffffffffffffffc01fcffffffffffffffffffffffff803f8fe7ffdffe0fffdfffbfbfdfff
  | 4, 1 => 0xe3f9ff97fcbffffffffffe37fbffffffffffffcccdfffeabff9afe0019990003c0007fff00e3002bffffffffff0f0f0000003f1e3000000000003ffc07ffff0000003f007ffe000ffffffffffc00000e03999966cbf3337fffaae366abffffff9ffcfffffffe3f3fffff
  | 4, 2 => 0xfffffffffffffffffffffe366abfffffffffffffffe1e333ffffc00000000003fffff878cc000003ffffffffff0fff1ffe3f3f1fff00000000003fc3c7fffcc0000000f1800064d033320001540065003c1ffe7f003fc07ff8f0fc7f3ff0e7fff9b2fffffffffffff9af
  | 4, 3 => 0xffffffffffffc3c7fffccfff8ff8ffe665fff0ffff999bff8dffafc01ffff8f03c3c7878ccfc78f0000199a64d000006665540000500000000003ffffff80f000000380e0000000ffffe0000038d9a0ffffff97fcbffffffe6fafffffc0007878000ffffffffffff000c
  | 4, 4 => 0x3ffffffffff0ff01fe03c3fffffffffffffffc0000787800fc0033f000786000f00001e1c000e003fffffffff03fffffffff0fffffff007ffe000ff0f1fffc03ffe3fffc1fffff0000000000000000000007878000f0001fffc03f000c
  | 4, 5 => 0x3fffffffffffff01ffffc3fffcf00000000003ffffffff00000003fffffffffffffffffffffffff0fc01fff800000007f800000003fffffffffffffffffe03c3ffffffc01fff8003ffffffff00ff803fff07ffffc00ff01fe03c001fcf
  | 4, 6 => 0xffffffffffffffffffffffc78f3ffffffffffffffffffc03ffffffffffe07f03fffffffffffffffc0000000000fcccdfffea800000fff9fffffcbfff37ffffaffffbffffff81fc00ff01fe03c001fcf03c1fe07f03ffffff80f0007f3ffffff81fc00000000000000000
  | 4, 7 => 0x3fffe6659b20cccd999aab8d9aa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4faa8a2a50ff3f2a2a00ff7ef9bf6aaa8a944ffa0aa0002d7fffe4fbf9f7ef8ff3f7e7eeeff7efa489555756bffffffffffd28000fd00aaa0003d5552aaa00ffab3d2f47f81fc04ff01fe03c097fcfe4faa8a2a50ff3f2a2a00ff7efbffffffffff8aaab5557fe41530
  | 0, 1 => 0x92240000003ffffaaaa004a0003f407ffe000f5555fffc03feacf248be1e78f0bc3c7878ccfc78f381e66659b21cccd999aab8d9aaffffffffffe2aaad555ff9054c1bf6faf9ebc4ffa1eb4332d7fff6fdbffe7ff13fe87fd0fcb5fffff407ffe000f5555fffc03feacf
  | 0, 2 => 0xff25fffd5ae2aaad555ff9000000bfd557fff0aaab5557fc01530248aa0a2850bc3c282800fc78f381e22208901cccc8888038d9aab42e01f80fec03f807f0fda00c12f47f81fc04ff01fe03c097fcffffeaaa2a53ffffaaaa00fffffc99d78781c325a5be1e0cff0b0c
  | 0, 3 => 0xb6aff5ffdfffffffffffffe78f1bf6fff9ffc6fff1ffe3f3f7fffc0f1f957ea8ff3f7e7eee6f7e392f46e81b804ff01ba028097fcf4bd0aa02a013fc02a800025ff3f93eee6dbb63fcfdb9baabfdfbe9024001800ec017802f034a0003fffaaa8a94ffffeaaa803fffff
  | 0, 4 => 0xffffffffffe2aaad555ff9054c00bf8001fff0aaaa0003fc01530fd01fff8003d5557fff00ffab3e436d556a94f5555fffc01295304bd1fe02a013fc07f800025ff3f6dd07861c3d0f0e1e1ccc0e1c3fdfaaaa2a53ff7f2aaa00ffffff9007e7c00035455f9f803fca8e
  | 0, 5 => 0xe4fbf9f7ef8ff3f7e7eeeff7ef92747f81f804fd01fe038097fcf6ddaaaa2a500000000000b5fffdbf6aaa8a946fff0aaa003f7fffe4fbe9e7af0ff3f7a7accff7efadaba828a14ffffeaaa803f9e3cdb740a0020343c382820003870ffffaaa8a94ffffeaaa803fffff
  | 0, 6 => 0x1f8666699378ccc9999551c99576407fd6000f5555fffc01beacf00000000001d5552aaa006fab3ff407af8000f5555ebe803feacfe07989862c07333626288e366a8922f879e3c2f0f1e1e333f1e3c248be1e2850bc3c787800fc78f3f62aaa8a14ff5f4aaa803ffeff
  | 0, 7 => 0xe4fbf9f7ef82a2a5454ee9054c3f406eec000f5555bbb803feacf4bd1eb47aa1bffc7af8cc6dff3d2f47a81e804ff01ea030097fcffd01fff8003d5557fff00ffab3f93eee6dbb63fcfdb9baabfdfbefffffffffff3feaffd5ffb5fffffffaaa8a948aaaa00000241530
  | 0, 8 => 0xfffeaaa2a522aaa8000009054c0000000000075554aaa801beacf02fe0007ffdffffaaaaff6ffffff7eaaa8a94ffdfcaaa803fffff248be1e78f0bc3c7878ccd850c381e66659b21cccd999aab091209225555d5ae2aaad555ff000002489555756bbfefffdfffd28000
  | 0, 9 => 0xe4fbf9f2a50ff3f7e7e00ff7efbffffffffff8aaab5557fe41530db755f5d7af43c3d7d7ff03870db76aaa8a9475554aaa80369530fd8aaaa2853fd7d2aaa00fffbfc900787800025051e1e003f0a0c9225555d5afffffffffff4a0003fc97fff56bffffffffffffeacf
  | 0, 10 => 0x248be1e78f028285050cc9050c2008545552a3fcfdf9fbb928000f6fffdffffe2aaad555ff9054c393efe7dfbe3fcfdf9fbbbfdfbe0001555d5ac00005555ff000000922ad2eb572f0f0b4b4cff1e3ce07999966c873336666aae366a9b76fffffff000015557fed7fff
  | 0, 11 => 0x6fdbffe7ff02aa85550fc9054c3fffffffffffffffffffff69530e4faa8a2a507b3b222200f376e92547f819804dd01fe028097bcffd79fffe6ca73337777aaf366a9936fe79fbc3fcf5f9ebb3fdfbe92240000003ffffaaaa004a00006c155d756bc03035757fc02041
  | 0, 12 => 0x4bd1fe07f013fc07f80f025ff3ff407efc000f5555fbf803feacfe07999922407333666600e366abf407ffe0008000155540240000e4fbf9f7ef8ff3f7e7eeeda54c0922f879e3c5a5a54b4b324f4f3cbf1ff57fa9ffff7ffefe6fff3fffffffffffcffabff57fed7fff
  | 0, 13 => 0x9225555d5ae2aaad555ff25ab3ffffaaa8a94ffffeaaa803695304bd1fa07e013fc07e80e025ff3c922fd7ff7f2f0f1f5f7fff1e3c02ff555aa502aaad555000054c125452d14a82f0f1e1e331261c39225555d5afffffffffff4a0003f407ffe0008000155540240000
  | 0, 14 => 0x4bd1ff47fa1bffc7ff8fc6dff3f81e7675dba3fcfdf9fbbbad9aa0001555d5add5557fffff6fab3f81e66659b21cccd999aab8d9aa9225555d5afffffffffff4a00006c10182041c0302060444020416f24aaa55ac2aaa8000ffb5ab3ff402aa956bf5554aaabfffeacf
  | 0, 15 => 0x141450a0bc3c7878cc48000301c060418210c0c1818880c182fffeaaa7fffffffaaaafffffffff407fa8000f5555fea803feacff6fffdffffeffbfff7fffff7efbfc97fff56bffffffffffffeacf4bd1ff5ffad3fc07fd5ff25ff3c0bf8000a940aaaa00000001530
  | 1, 0 => 0xe079dddf7ec73337777ffe366abffffaf8a94fffffebe803ffffffffffffffffffffffffffda54c3f5e7fff9b2fddddfffeabffbeffd01fff80025111777700f32228922e869a342f0f1a1a223f1e3cfffffffffffffffffffffffffff01c66459a21cccd999aa98d98a
  | 1, 1 => 0xffffffffffffffffffffffffffffffaaa8a94ffffeaaa803fffff248bf5ff8f0bc3c7d7dccfc78f3ffffefdfbeffffffbfbbbffffffd8bffff8f3fd7d7fffccfffbfedabfd7ff7fafafbf5f7fff1e3c9225555d5afffffffffff4a0000922f879e3c7f5f5ebeb33ffeff
  | 1, 2 => 0xffffffffffffffffffffffffffd2f47f81fc04ff01fe03c097fcf248be1e78f0bc3c7878ccfc78f3b5e6eed9b21cccd999aabdfbefffffffffffffffffffffffffffc922f879e3c2f0f1e1e333f1e3cdb741e1870f43c387873303870f91ee66d9b61cccd999aabcd9ba
  | 1, 3 => 0x4bd1ff5ff013fc07fd5f025ff3c08055515686fff1ffe3f120000dbf5ff5ffaf3feaffd5ff25ff3d2f47f93fc94ff01fe47d497fcf1f8066699038cc41999501c9917f407fff56bf5555fffffffeacf1b04464912700c0919155008104922f879e3c2f0f1e1e333f7eff
  | 1, 4 => 0xffffffffffe2aaad555ff9054c36fd7fd7feb8aaab5557fc01500ffffbbb6edbffffeeeeaafffffedaba828a14afafaa0a003f1e3cfd01ebe0003d5557afa00ffab3c9bff879fff0aaab4143fe41530ffffffffffe7bbbf777fff376ebf5e7fff9b2888895556aa41120
  | 1, 5 => 0xe079ddde6c873337777aae366a8922f829e142f0f1e0a303f1e3cf27ddddf7ee7bbbf777ffe366abffffffea94ffffffffc03fffffff25fffd5afffffffffffffab3e4005556000f5555fffc01280004bd1fe07f013fc07f80f025ff3d2f47fd7feb4ff01ff57fc97fcf
  | 1, 6 => 0xffffffffffe2aaad555ff9054c0922a829e3c2f0f0a0a333f1e3c0001555d5add5557fffff6fab3ff407ffe02bf5555fffc3ffeacf4901fe00001d5557faa006fab3ff407fff56bf5555fffffffeacf000141450a000005050cc0000000bf8001fff0aaaa0003fc01530
  | 1, 7 => 0x9225555d5afffffffffff4a0003f62ffffe3cff5f5ffff33ffeff6ddaaaa2a51d5552aaa00fffffc7e18888204e333222200072655e479f9f66c8f7377e7eaaff6ebb6fd2a80a80ffffeaaa801bffcfe4fbf9f7ef8ff3f7e7eeeff7ef80bf8057fff0aaaa0157fc01530
  | 1, 8 => 0xb42e00b805e40038007039200c07e1989860ce333262611072655248be1e78f0bc3c7878ccfc78f1b407ff800065551ffe003f6acfe4fbfdffffcff3f7f7fffff7efbffffaf9ebcfffffebeb33ffffffd01fff8003d5557fff00ffab3f81466659801cc45999a838d98a
  | 1, 9 => 0x2fe0007ffc2aaa8000ff0054c3b407ffc00075555fff803feacfb42e01f80fec03f807f0fda00c3fffaaa8a94ffffeaaa803fffff4bd0aa07f013fc02a80f025ff3fffffffffffffffffffffffffffdb741e0070343c387823003870f6fd7fd7febefffbfff7fdb7fcf
  | 1, 10 => 0x6fdbfea7f51bffc7fa8f0fdffffffffffea94ffffffffc03fffff00000000000000000000000000381e66219901cccd988a838d9aafd01fffd0a3d5557fffccffab3f81e66659b21cccd999aab8d9aa1b8466499278ccc9999550c991701c020008010c0c0808000c182
  | 1, 11 => 0x1b86060993708c88181550091447e1999a64de333266655472655e27d99977ec7bbbe666ffe366abdbfff7ffff9eeefdddfffcddba6ddaaaa2a500000000000b5fffd2f42a80a806fff0aaa001b7fcf0001555d5ac00005555ff000000922f879e3c2f0f1e1e333f1e3c
  | 1, 12 => 0xfdfbffffefbff7f7fffeefffffc0a1800064d6333222215432655e479b9b66c8f7376e6eaaff6ebbc9f7777dfbfffffffffffad9aa9225555d5ae7bbbf777ff42000381e22208901cccc8888038d9aae4fbf9f7ef87b3b7676eef376ebdbfff7ffffffffffffffffdfbe
  | 1, 13 => 0xfd01fff8003d5557fff00ffab3ff62ffffe3c8a0a1555732414301b04161850f00c0858533008106d0b807e03fb00fe01fc3f68030b42e01e00f2c03f807a0cda00c00bf8001fd40aaaa0003c001530fd01ffb0003d5557fee00ffab3c922f879e3c2f0f1e1e333f1e3c
  | 1, 14 => 0x6ddaaaa2a500000000000b5ffff81e66659b21cccd999aab8d9aab48bf5ff8f2bc3c7d7dccfc78f090280280143005400a80368030fd00aaa0003d5552aaa00ffab3e489555756bffffffffffd2800026fe00a7ffc2aaa8000ff9054c1b76aaa8a9400000000002d7fff
  | 1, 15 => 0xd82222081184440888001c9957f7efffffbe9eceddddfbbcddba000000000000000000000000001b402aa800075554aaa803feacffddaaaa2a53d5552aaa00fffffc000555756b000015557fc00000248be1ff8fcbc3c787dcffc78f3fffaaa8a94ffffeaaa803fffff
  | 2, 0 => 0xda0002a5000000000000054c3c9f7777dfbdffefffdfff8d9aaf27c88822427bbba22200e366abf7efffffbebfcfdfdffbbfdfbe0000141850c0000050533000000922fd7ff7f2f0f1f5f7fff1e3cffffffffffebebefd7dfffc7cf381e66659b21cccd999aab8d9aa
  | 2, 1 => 0xe07888866c873332222aae366a8922fd7ff7f2f0f1f5f7fff1e3cfffeaaa2a52bebea82800fc7cf36fd7fd7febdffefffdffd9ffcffffeaaa2a53ffffaaaa00fffffff407ffe000f5555fffc03feacfe4fbe9e7af07b3b7272ccf376ebfebfffff7ffffffffffffffeff
  | 2, 2 => 0xffdaaaa2a53fffd2aaa00fffffdbffaaa9fff0aaaa0003fed7fffdb741e1820343c387870003870f81e66659b23dcddb9baabbdbaeb42e00a0052c03f802a00da00c3f407ffe000f5555fffc03feacfd901fe00003d5557faa006fab3db76aaa8a9475554aaa803fffff
  | 2, 3 => 0x2400a0a00009414282800fc283391e2a288903dcdca8a803fdbae248aa0a28500000000000b478f3f62faf9e3cff5f5ebeb33ffeff00000000001414102820003830f93efe7dfbe3fcfdf9fbbbfdfbe26afe1e7dfcbebef878fffc78f381e66779bb1cccd99debf8d9aa
  | 2, 4 => 0x9225555d5afffffffffff4a00012747f80a8045501fe000097fcfdbf5ff5ffafffffffffff6fff3f81466219801cc45988a838d98a9225555d5ae2aaad555ff000003c1e77779b29cccddddeab8d9aaeffaaaa2a51ffff2aaa00ffffffffffffffffffffffffffffffff
  | 2, 5 => 0x155580000000555500000000922f878a1425051e1e003f1e3c248aa0a2850bc3c282800fc78f36fd7fd7febcffabff57fc97fcfb42801f80cac037007f0ada0082d22fd7fe3cff5f5ffff33f9e3cb6aff5ffdfffffffffffffe78f3fdf7fffdfb9eeefdddfffcd9aa
  | 2, 6 => 0xb6aff5ffdfe2aaad555ff9050c393eee6dbb61cccd999aabddfbefd01fff8003d5557fff00ffab3c00000000000000000000096acffffeaaa2a53ffffaaaa00fffffff407ffe449f5555fffd57feacf248be1e78f0bc3c7878ccfc78f383ee665fbe1eced999bbb8ddba
  | 2, 7 => 0xb42e01f8052c03f807f00da00c2d0b807e03fb00fe01fc3f6803002fe0006ed82aaa8000aa0054c0000555756b000015557fc00000fffffffffffffffffffffda54c381e66659b21cccd999aab8d9aa248be1e7dfcbc3c7878fffc78f36fd7f81fc0cffabfe03c097fcf
  | 2, 8 => 0xfffeaaa7fffffffaaaafffffffc7e1898a245c030206044452655db741e1870f43c387873303870e489555756bffffffffffd28000ff25fffd5afffffffffffffab3c7e1999a64de333266655472655e07999977ec73336666ffe366a86c10182041e131226244432245
  | 2, 9 => 0xfffffffaa53ffffffff00fffffff5e7fff9b2dddcdffdeabdfbef92ff555fffe2aaad555ff0054c12fd7f81feb4ffabfe03fc97fcffffffffffffffffffffffda54c3f5e2aa8890fdddcaaa803ffbefdb741e1870f43c387873303870f6dd0684182d0f0e1a18880e1c3
  | 2, 10 => 0x2fe0007ffdffffaaaaff6fffffffffffffff8aaab5557fe41530e479e9e2240f7377a7a00ff6eb89bff879fff2fafbe1e3fff1f3c008a00078f028280000cc0050c3f5e2aa88909cccc888803cd9aa807911166c873336666aa424480000000000075554aaa801beacf
  | 2, 11 => 0xb6aff5ffdffbffefffdfffc78f3fffaaa8a94ffffeaaa803fffffe07f99966fc733be666afe366e92f47f81fc04ff01fe03c097fcf9225555d5af3feaffd5ff000003f5e6eed9b29cccd999aabcd9aafffeaaa2a533feaaa8000b5fffd2f47f81feb4ff01fe03fc97fcf
  | 2, 12 => 0x4bd1fe07f013fc07f80f025ff3fc9f7777dfbbfefffdffffad9aa4051980660073116622a063662bf407fff56bf5555fffffffeacffd01ffe0003d5557ffa00ffab3c00000000000000000000000000fffeaaa2a53ffffaaaa00fffffd2f42a80a804ff00aa000097fcf
  | 2, 13 => 0xe4d1f9f7e00ff157e7ee0ff7e3adabfd7ff7fbfefffdfffff9e3c0274000070c0282800033000401b76aaa8a9400000000002d7fffe079dddf7ec73337777ffe366abf402aa8000f5554aaa803feacf4bd0aa02a013fc02a800025ff3ff5e7fff9b2bdcddfdfeabfdbae
  | 2, 14 => 0xffffffffffe2aaad555ffb5fffdb76aaa8a940000000000241530e079dddf7ec73337777ffe366a92f47fd7feb4ff01ff57fc97fcffffffffaa53ffffffff00ffffff89e7775dfa7fffdfffbfbad9aa9225555d5afffffffffff4a00000bd0001feb0aaaa0003fc01500
  | 2, 15 => 0x1b04020000300c0808000008107ffffffffff8aaab5557fe4153002fe0007ffc2aaa8000ff0054c1254028008000000000000061c3b6afe1e78f3fffffafaccfe78f381e7675dba1cccdd9dbbb8d9aa248be5ef9f4bc3c7979ddfc78f0000000156b000000003fc00000
  | 3, 0 => 0x1d5552aaa006fab3ff5e7ffe8909cccddddc03cd9aab6aff5ffdffffffffffffda50c3ffffffffffbfefffdfffffdfbefd01fff8003d5557fff00ffab3e489555756bffffffffffd28000fd01fff8003d5557fff00ffab3f81e7271cb83fcfde9eb33ad9aa
  | 3, 1 => 0xfd01fff850fd5557fff33ffab3c09d00001c300a0a0000cc001009225555d5afffffffffff4a00036fd2a80a80cffaaaa000097fcf90000000003d5552aaa004a0003ffffffea948aaab555402415309225555d5afffffffffff4a0003f407ffe000f5555fffc03feacf
  | 3, 2 => 0xf27ddddf7ee7bbbf777ffe366a87e1999a64de333266655460410248aa0a2850bc3c282800fc78f381e22208901cccc8888038d9aa6ddbebe7af0bc3c7878ccfdfffe489555756bffffffffffd28000e07999966c873336666aae366abc9f66659b29eeef999aab8d9aa
  | 3, 3 => 0xfd00aaa000200000000009000000bf8001fff0aaaa0003fc01530248be1e78f0bc3c7878ccfc78f36f47fd7fc0cff01ff57c097fcf4bd0aa02a013fc02a800025ff3ff62faf9e3cff5f5ebeb33ffefffffeaaa2a53ffffaaaa00fffffff407ffe000f5555fffc03feacf
  | 3, 4 => 0xfffffffffffffffffffffffffff6dd07861c3d0f0e1e1ccc08100fd01fff8003d5557fff00ffab3c0bf8001fff0aaaa0003fc01530d900aa00003d5552aaa006fab3fffffffea94ffffffffc03fffff248aa0a2850bc3c282800fc78f3ff42aa8a80fff54aaa803fffcf
  | 3, 5 => 0x1555d5ac00005555ff0000000bf8001ebc0aaaa000330015304bdbfe07ff13fe87f80fc25fffff407ffe000f5555fffc03feacf0000000000094142828006c283381e66659b21cccd999aab9fbef1f8666219138ccc9988501c99552f47f81fc04ff01fe03c097fcf
  | 3, 6 => 0x49500a00201414102820003870e40900060039000e001c0c080004bd1fe07f013fc07f80f025ff3f93efe29f943fcfdf8ab83fdfbef901ffd8003d5557fff00efab3db76fffffff000015557fed7fff0000000000000000000000000000368000a940000000000001530
  | 3, 7 => 0xff7dffff7efffffffffffffefbff407ffe000f5555fffc03feacfff24aaa0003ffffaaaa00ffab3e4bfd557fffffffffffffd29530022400055ac2aaa8000ff0000000bf8507fff0aaaa1417fc01530e05999922405111666600e366abffffffffff8aaab5557fe41530
  | 3, 8 => 0x1d5552aaa006fab3ed0b806c036b00fe01b82b680304bd1ff47fa13fc07fd0fc25ff3edabf879e3cafafbe1e333f1e3cff25fff8003ffffffff00ffab3fffffaf9ebcfffffebeb33fffff02fe444fffc2aaa9111ff0054c12546e819804dd01ba028097bcf
  | 3, 9 => 0xb6aff5ffdfebebefd7dfffc78f3f76fffea94f5555fffc03fffff6d00aaa00000000000000b5ab3f81e22208901cccc8888038d9aaf27ddddf7ee2aaad555ff804480fe3f8f9e3cef3f3e3e333f3e7dfd0bfff8053d5557fff00ffabfdb76aaa8a9400000000002d7fff
  | 3, 10 => 0xe0799d9e7cc73336767bbe366a87e1999a64de3332666554726554bd7fe07f353fc8ff80f525ff7ffffaaa8a949eeee888803cddbafdfbffffefbff7f7fffeefffffc7e1999a204e333266640072655fd01ebe0003d5557afa00ffab3e489555756bafafbf5f7fd20000
  | 3, 11 => 0x4bd1fe1ff0d3fc07f85f325ff3f6dd07861c380a0a1414cc00100e07999966c873336666aae366abffffffffff8aaab5557fe41530ed79fff66c9f7777ffeaaffefbe489555756bffffffffffdbeacf00000000001d5552aaa004a000381e22208903fcfca8a803ad9aa
  | 3, 12 => 0x4bfffe07ffd3feaff80ff25fffc902802801400000000002400300000000000184440888000c8917fffffffebcfffffffff33fffffffffffffffebebefd7dffd854c3ff6ffffffcffff5fffff3fffffebf9ff97fc97ff37fe6fae7ffbff5e6eed9b2fddddbbbaabffbef
  | 3, 13 => 0x9224141850f43c38787330200012f47f81fc07ff55feabc1bffcfffd1fffff03ffd57ffff0ffff3fb7eeeedbb61cccd999aabdffff002e00000fc002a80000f0000c3f407fff428ff5f5ffff33feacffffffea7f53ffffffaaf0fffffc36088882040000000000052655
  | 3, 14 => 0xdbd1ff5ff03ffd57ffff06fff3c000005602b0000001543c0000000000000000c015002a004a000381e66659b27ddddbbbaabbfbeffd01fff8003d5557fff00da0003fffffffbb6ffffffffeabffffffffffffffffffffffffffffffffffffaf9ebcafafbe1e333f1f3c
  | 3, 15 => 0xffffebe7af3fffffafaccffffffff47fa9fc0fff55feabc3fffcffffffffffff7ffbfff7fff7fffffffeeedbb68aaab1112aa41530ffafffffdfffffffffffffffbffffd7ffffebffffffffffffffcfff24aaa0003ffffaaaa00ffab3fffffaf9ebc8aaab41433241530
  | 4, 0 => 0x9225111448bffffeeeeaa4a0003f407ffe000a5051f5f403f0a0cffffffffffffffffffffffffffffffffffffffffffffffffffffff27d99966cbffffeeeeaaeb66abfffffffffffffffffffffffffffffffffffffffffffffffffffffbfefffdffe7fffdfffbfbfffff
  | 4, 1 => 0xfbfdffdffefffffffffffefffbffffffffffffffffffffffffffff001ddd8003d5557fff00eb222bffffffffffafafbf5f7fff1f3c9201555d503ffd57ffff04a0003fc97fff56bfffffffffff68000f079ddde6cbf7777fffaaeb66abffffff9ffcfffffffebf3fffff
  | 4, 2 => 0xffffffffffffffffffffffb76ebffffffffffffffffffffffffff922541450a3fffffafacc4a0003ffffffffffefffbfff7fff7fff9001555d0a3fd7d7fffcc4a00000a1800064d02222000154004106fd1ffe7f01bfd47ff8f0fdff3ffdf7fffdfbfffffffffffffbef
  | 4, 3 => 0xfffffffffffffffffffffffffff8bfe665fff1eeef999bff8ddbafd8bffff8f2bc3c7d7dccfc78f00001112449000004445540000092255405503ffffffaaf04a0003c9f2220890ffffeaaa803ad9aaffffffb7fdbffffffeefafffffed897d7f56bffffffffffff8a0c
  | 4, 4 => 0x922400000022aaa800000000001bf6ffa9fd44ff01fe03c2d7fffffffffffffebebefd7dfffc7cf36400786000d05041e1c000e0c3fffffffff53fffffffff0fffffff62fffea14ff5f5fffc03ffeffffd1fffff022a805555f0905402d007d7e000f5555fffc03f8a0c
  | 4, 5 => 0x900155580020000555500000003ffffffffffffffffffffffffff92255558003ffffffff004a0003fffffffffffffffffffffffffffd01fff800315407fd500b5ab3fffffffffffffffffffffffffffff25fff8003ffffffff00ffab3fff47ffffc0cff01ff57c2d7fcf
  | 4, 6 => 0xffffffffffffffffffffffe7cf3ffffffffffffffffffffffffffffffffffffffffffffffffffffe4085557122fddddfffea928000fff9fffffcbfff77ffffaffffbffffffa9fd4cffabfe03c2d7fffdbf5fe07f03ffffffaaf06fff3ffffffa9fd48aaab5403c241530
  | 4, 7 => 0x3fffeeedbb69eeef999aabcddba
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 106 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 106 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 569 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 569 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 569 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 569 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 34
  | 7 => 545
  | 8 => 439
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfc30d252fad055b8f4feff73f09d7c7edf8f5db4df583019d56f5e53cf277506cda74cf9ca549a3bb5ad6f90aec4b88eabebf1e89987696597ec637e9785756a7abadbe9792f912b6f930b7c6d040aab636591d65e83809f4fc08e324ce7c78c44bd9bbc3d2ad4bf2861a910222beb001de1524011578d530dffe04f0d8a932a06d7368306b12922
  | 7, 0 => 0x1d54a8761c9b82401bf5e104193520121931313f18fa9369188644d018734bb3172286eb16d9da4615decb08150872d614a7a4591499daaf146ac20b14403d951431388813f7d32512f79db512373fbc12344f221224450011ed677b10e7060f10a1038e1090d4930f5129f60cd582ae0c7697f70c51f0e90c3bfefa0bb963950b5e74380ac65b250a6e173a0a4866b609f9386e09c352630975d7d209380fd408c240fe07f001d1079798d6074862a906ea8bbd06e2624606b831c806702c4b0508f76c04c274a204bc7839049854cd0488472a03ccfee4039d8bc802dd72760285c8da027d3c0501c4277f00fc454700e3454100ddacaa00b040de009cca1d
  | 7, 1 => 0x390fc926390a1faa38468b1c36e9b4de36b8760235d2ac59352c5bc134fe19b3348bc674347febe2342ef2dd337f06c1335a973e32607e9c321c086431e7888830e893b330cc821c30be6335309f5c533067234630166e862fab20bf2fa1bc442f45eb3b2f2ce4cc2df7d7e62dc2dfc42dab3dfe2d3c4e342cf7c6862cf1b2a32c76e7bc2bdfc8002ba1668d2ba14e5f2b6264c42b18875c2b03ffa72a9d14172a52b62928727a4427b71d7427658a0526f027f626cf67d326bde4b6268b5817265d765726256a52261f058325b8ea7e25952790251245d0249f76b323f4142323d66c0123a126b023622185231a64bb231151c2202c095d2014f6c61f0d534a
  | 7, 2 => 0x5bd404c65bd210fe5b5bdba75ab49b4a5aa9b1995a85d80d598fc8a558e63e3957836091577cac46566fec9355e5f96d55d71e3d55601229551bf51d5402e19b53f4d42852d7e4e851fa356a51b27c0b51664bac511a28bf508cb8124f794c924f3dc68f4f18773d4e924c5f4dcababa4cbfb1264acb698b49d14abc4968042248eba98648d1af47479b1e8f471f10cd470492d145d30e8d449cab7f4412fe8643c02be142158be1406abf2a4062af313f565a033e9706b43e2400eb3e1326ac3db5a0413da1925e3d79f0be3d53b7463c1d7d8b3c1464d73b772aa23b4aeb913aafa0d53aa6996f3a98b8af3a7ddcbe3a13611739e0f847398723eb3918c5e2
  | 7, 3 => 0x7dab24af7d6c15fc7d58310d7c35fc257c14b8b77b3c6fc47a7d51517a4dbe1a7a36134c79f6d08477dab3ce779c153b75ae762f7567283f744b2fc67340ec50731dec597318b3507261ed7972311bb171b92228719899b97168e67070f2bb846fea429c6df22b9e6def1a866d25bd346bfb4b7e6bdbbe3f6b71051d6b33727669cebe9e69745b966889e0736819581967bc2ba9679e9220679d2e7c6770f1946769073666cce62465a07173655ad6176534f21a64e4a61b647e4f7463e67dd563e0daa36381a82a62ccf2c46101f15c60f5c7d65fe8db155fd8f5d75fbe7b1f5f57bf115f1c13215e5e75555d8b50955d2738d75d2251fb5cbea7345c09abb4
  | 7, 4 => 0x98b731ef9823d74397b68f5e97acbdb1973c9ebe96a41741969f2afe95b92b56956f33f7953d68bf9537d78c93f2783893da54a1923e8a8f91f8021390faa97290a7af9c9066cae3901edd428ff1716e8fcb74758f9cdb348f212ce38f1e1dd48f0439188eec82708e4095808df3f5888deb1aab8da15e9c8d6196138ce575f98c5bedf68a6c67b389aaf21e89a8159288b6579987e6404786e08336868e905285325e86846045eb84408b8683f258eb83e6ada883bdb7d783bda70983b5fb248395fa12837e504a82af60f18269d182823aeeab81104681800163fe7ff077797f9eb9e17f7740317f34ac6f7f16c98d7ed72b9e7e36f1407e1a41d17e091308
  | 7, 5 => 0xb5c72fceb398956eb2de4f3db2ab3aa7b1e2dbb3b0989e97b03607c1aff01394af29480eaf12edf9af01c3a4ae532b4aae42d19aac93430fac52b293abbbaa1bab155983aafa63baaaab4b85aa7b3ef3a9430d46a93de178a8050626a728727da71f7285a7149313a6b3d68ea5b70c88a5b5c75aa56db6dba5131d6fa4cde5cda4c3c76aa48c7509a46037bda37e4e9ca2d128c4a28f9fb3a2410fa2a1f05e96a1b1e8b9a13bc272a11191f4a0d8e4b19f22ad409ee8402f9e937c8b9e5b78069e2fbb699d8adec59d693aad9d2c109c9cb6c4159c7455d99c542b6c9b3bcf879a9a9c9d9a9081629a8f70539a757b5a9a5a1d3399eba472999e74a498cd0570
  | 7, 6 => 0xd4a25d6ad3e96be5d3014440d1f2a976d1f036bad09a36e9d0808f85cfd87c68cfa4cb5dcf1008b0ce7fff8fce2a00c4cdd866edcdd59e19cd679067ccf611f9cbc0b069cb5a5184ca8e7499ca6dabcfca3cff01ca0578e5c9ebfcccc8bc96b5c887f139c802a480c76e04fac76de763c74f970ac6ebced0c6adc326c639282cc58af705c506b13dc49e94e4c45af3f8c4163a5fc1ef4465c1816788c1609695c120a13bc11c134cc0b3ed53c07bc497c03691f8bf9a88d3bf4c849dbf055f88bea24833bd816734bd57b953bced9093bbcb0e11bb18f567ba7e2584ba417da3b9012b50b89cf869b7c2403cb7a1f54db7599c14b678c9cab5f12616b5cf45d4
  | 7, 7 => 0xf264f621f22a66b7f0efa983f0c94cbff0af8180f06e3af4ef7bc3b0eed2b9b3ee5c41c7ee4b3756ed7f06a7ebe9a055ebbf6fd7eb9773f1eb693e5beb5b6847eb51c987eb502601eaf3ab7deaf38a52eab87239ea86bbdde973ebefe8d49d57e835be74e772088ce5fdd998e5eb0704e5d574bbe4cb9d88e453c108e37f4679e2646d41e243d4c0e1f6455ae123dac1e11b01c6dfcc4edcdfc005fcdebbf3e3ddf25f6fddf1c139dc9f5b07db126aabda208f12da05f54ed9c529f5d962ace9d92f797bd8c02ba6d86c86d8d7eff94dd7c9d0fdd72631afd7064a02d6dac6d3d60ffd06d5d1d8d7d58b596ad5411c2fd4faffb6d4f9c91cd4e71ac7d4a27a0d
  | 7, 8 => 0xfff9a920ffe094c3ffd52eb8feda9194fde618fefdcf3e09fd9364acfd5d2f32fc4be3ebfbdf11d5fbb3eaeffb9b0fd5fb762a92fa0eb0fff9ff19d6f9fde3c6f8b10098f72cb833f6819ca5f5feb24ef5aa601df5a8419df5603df3f55246cef54c801ef53ae9b1f51d45bdf4a87c20f441931bf3e928d1f383f695f35513bef3412ecf
  | 8, 0 => 0x254a64ef24ebbc02248ae7172406283b2337f35b22a83ace227957f71ec5cdd51e6c691a1dedaf2f1cca14431c4f9d401c4397801b23c1681aea0a4d1a512f1a17beeb921795e897165c071915ecdf7b15d59321143b447a13753dcd11f56dd811f2fca411337061100ddd370fc3b1df0f5790440f3fa5900f2555520f0eb80d0ebf39420ebc67fb0e0815b50dd52f760cf90b1c0c773f860c6a0e1c0c61d3620c51f0e90c0d30c809d68ccf08f35af2089092cb0833f08107db97c807c4f17b074f616d074f5184069910f8068a022605dedabf053879fc04d9263804c063540449746d03b7b65302aad2c502364b0c017be39a00e34df100ddf2a300274461
  | 8, 1 => 0x48729a87475dbbe84732c7a14719203d46710d2045f21165455186bb4518904744fac76444bce07c43007ac4429c681a4127055141063c8740fbaa51404f1c0b403c12c63ff68f7c3f2081f13ef803273eaffdf93e95daab3dd5d1c13d79f0be3d5b38783d4653de3cecc7523c82caf53c5a87423c4fa8a53b833cf43a5d6d8d38e13390386f3fd6378e462f375cae6736a4a3bc36703f89360b263135758c3a353ad8eb34fa3e9534f2412834b61b21346eef69343d60ba342fa72932f7a62631cf51d5304d10ac2efd20052eaf12402e5ad0f42e4d59812dbc729b2d194d4a2c15bd4a2a709c1529c14690298a64c92946da2728775138281f5435264ef7d7
  | 8, 2 => 0x6ecbe70b6dc9ac696be756ea6be59fe46bdfc9916aa615616a43e0666992b6f7698745fb696c7d4d687be4eb686b79bd67fd978d679d2e7c670c27f96673a3f365a07173658d4dec653f8376650d018564551b28640b0b2163e0daa3632cf89862fdb38361ea5a3f61acaf40611f4c95610435b360e2837260800df65faa0f485f0070025d9313835c4f4d0e5b75e7395b642e405abc8ed05a718fc259d44cdb586cdc5d57897d1857071c3856f6dacc55ca6f1f548865cf547a381d53a138d55169f3c25146eedb4f67b15a4f47666b4f402cf04ea4dd984d8b8bdc4ceeee9e4ca88dbe4c976bcf4b8bd0864b68370a4b53c2cf4a46c8134979bcf2493fdda9
  | 8, 3 => 0x9510fdda93ed392e926d21cf923e8a8f92271bc39222e77090bdf7528ed83cbc8e6174548dbb17a38d6196138c564a1f8bd5dd3d8ac9c94089aaf21e890870db878bfb7786ca8c4985e9baae8533b15685096e75848e7339847d64f5847427a684515c6283f51b85838f1173835820f58269d1828245fc6c823aeeab814747358065600a800163fe7fd0a08c7f3218677e66cd0b7e1a41d17df89e587d7af2fe7cd1c3137ba151157b9511f57b0689127aa961167a73dcc5796de2c776c6f065769239d8761042237583527674b531aa7432ac4a742490e173f5bfea73c806ee723112c2722f1a6071df654070c409cc703826c06ff842d26fe334a96fdfd470
  | 8, 4 => 0xbafd5248ba6412eab94a71c2b91fb8a3b8d96746b8acea46b87c35b6b7304f88b6b87180b68da774b64c94f2b5f3d32ab2f317fab1c03c6db12b8a76b0ba412eb07988ffaf18598aaec60e88ae13f666ad2b887facade3f4ac905a35ac03c689aa57ed2baa179779a9dcb0daa85be6eea854886da8249728a7d6ccb2a787170ba6c36e48a5131d6fa46f7ccda445f1fca443ceb6a390573ea34e479da31aba40a11191f4a02f27be9f665d639e937c8b9e87d3649e6b37349e2ebeaa9d88b8ae9d7dd3be9c8387569c5f7a039c2db8489b3bcf879af4a6149a24df7599ef25fd9980045f98cdf0cd980b9786971576b396d0746a96598bf095cf9faa95a5e402
  | 8, 5 => 0xd9ce1a0cd9572f2ed8a178c2d8a058a1d85ec19bd714b7dfd70629ebd6d9413cd56ac50dd4faffb6d3803890d3360f72d2ef6187d2ef3c3dd2cc32a8d292fa8ed1866965d14d2c02d12c9509d0a58c92d0a04b2ccfe18f39cfa4cb5dcf3c511ccf2bfc21cd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbf52518cbc2a3a1cb4cccc0caff024acad798a1cacc134fc9d63b18c88e04d1c7bf2e41c7b2b977c78ef939c6961c3bc5b466f5c550af1cc401c7bcc3c94e1ec28895cfc2838668c23db30dc1c961a3c1a17268c174ce48c0847af0bf932072bf203be4bf043721bee9bc69beaa9bedbe46a967be137c31bd29a123bc493651bbe65413bb57e24f
  | 8, 6 => 0xff4ee851fdf36a02fdcbb131fc481500fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3f9cf5244f98822def6b1a46cf60d202bf5fca222f589f083f4d53b27f3f7ad9df3b5d1abf3481209f2d294c6f2d2750bf284aa95f2721ab8f1b3c92ff1714c2bf110d2ecf0cb414aef86a911ef56e089ed407379ecdca221ebbf6fd7eb937f53ea52f08fea35130de9c11186e87f2d23e682d354e5b9d19ce4f1973be48b24f7e42de242e2b31bb3e1f7d916e1daa23be052c65fdfb9ecf3df752a01ddcd5c28dd4e61d9dcdb46dbdbcd82d2da3e4308da1a38e2
  | 9, 0 => 0xfbb07c3fb2f317faac905a35a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe82eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x64188402c8300801b0209009650020100000000d81048058064100310c02016c082402c03108058860100b10c020062190402c83008013020900b20c420160188402c43008058062100320c020062190402c43208053020900b10c820164180400d81048058860100300c820062190402d81048058062100320c0200
  | 6, 1 => 0x1886010000000002
  | 7, 0 => 0x6218040000000008000b080000000030000420000310404000000080012100001902000005840000000010000000000188202001044040000000000061010000000400028404000000000016101000000040030040000000010000000200000004000000040000000800000000000c20200000000000000100000002
  | 7, 1 => 0x400000008000708080006100000000020000000400600800000000000000004000000098064100000411010000000400320400000508080000002000822020031040400000000000e10100000000000000040000001000c010100082202003104040020880800000030000000400000004006008000000002
  | 7, 2 => 0x180202001044040000001000000020002c2000000000400000008000a100000000000000000c00000010000000000000004000000000001080000000030002c20200000000006208000108101000000040010440400000000000000100000004000000080000000000c01010001c20200000000000b08080000002
  | 7, 3 => 0x19020000300404000000000000000001902020000000c0064080800000020018020000038400000000100000002000000020000000800000018000000200024202000000080009080800c81000001c2020000000800000000010810100190202000084000001080000000020008220200000008000000100000003
  | 7, 4 => 0x2c200000584000000000000000020000c2000000000400000000010810100000004003004000007080000161000001420000300404000000100041101000000020004840000000000000000000000004000184040001080000000020000c2000032040000000010000000200000000001044040000000800c4101
  | 7, 5 => 0x6003204000005080000c4100000000040030040000208808000000200000006000084000000001000121010000000000000008000b08000041101000000000000000800000008000000200180200000000080000001000000020001c200000484040000001000000000001c2000000000800000008000e101
  | 7, 6 => 0x600000008000000000012101000000000000000400000008000000200180200d81048040000000800000010019020000038404000000080000002000000000000000800000000000000100000004000284040000000800c01000001c202000484000000000000000020000000000000008000000080006101
  | 7, 7 => 0x40000000c006408080000002000000040000000000000010000000200000004000000080064080000000020002c2020000000c0000001000000000000000200038404000000080000001000000040000000400000010000000200000004000000040009080000000020000000400000004000908000000002
  | 7, 8 => 0x4000000000000000000000000000000400018402304a9008000a1000001c20000000000000000100000002000000040000000c0064080000000020002420200000004000108000000001000000020000000800000000000000200000004000184000000001000000020000000000000004000000000012101
  | 7, 9 => 0x400000008006008000000000000000000032040400000008000000200000000c43208040000001800000020018820200000000000000100012101001802000000000800000010000a10000000002000000080000001800c4100000000040000000000000010000000100000002000384000000000000c8101
  | 7, 10 => 0x40000001360952010000000600000008000000000000001000000040000840400000000000000200000004000000000000000000000030000000400300400000000000000002000000040000000c000b0800000000100024200003104040000000000411010010820000038400006408000000002
  | 7, 11 => 0x40000000800090800000000200190202003104000003080000c0100000822020000000000620808000000000000004000000080009080000000030019020200008404000000080000002000000040000000c0000001800000000001c202000000080064080000161000000000200000000000000080000003
  | 7, 12 => 0x1002060020040400010800000a100001902020002840400000000000a1010000000400000008006008000002100000000000000000c0000001800c010000000000000184040000000800c41000000000400320400000708080000000002002020004840000208808000a10100000000000384000007080000c4101
  | 7, 13 => 0x18820000000008000000000006101000000040000000800208808000000200000002000000040000000001081010018020000000008000b080800000000000000000300400000000100000000000000060000000800640800000000200000004003104040000001000c81000000000200000008000000100002101
  | 7, 14 => 0x1802000000000c00010800000e100000000040000000000090808000000200188202004204040005080800000000002c20000320404000b080800021000002420200018404000108080000002000000000005840400000010000000100000004000284040000000800000020000000000000000006408080012100
  | 7, 15 => 0x2c20200028400000000000002100000142000000000400000018000a10100004202000084000000001800c01010000000000058404006208080000000000000040000000c0064080800061010000000400038400006208080000001000000000000000800000010000000300014200000184000000001000c4101
  | 7, 16 => 0x1902000004840000000010000000000188200000000000000001000000020019020000000004000b08000000000001902020000000400000000000e1000000000400000004000000100000002001802020031040000050800000000200000004000000040005080300c4201000042020000000c0000001800c8101
  | 7, 17 => 0x2
  | 8, 0 => 0x200000008000000080000000000000020005840000208808000000000000002000000080000000800000000000000400000008000000080000000000000040000000000070800000a10000000002000000000000001000000010000000200000004000108000000002001902000000000000030800000a101
  | 8, 1 => 0x24200000000000064080800061000000000400000004000000080000001000000000000000400000000001610000000002000000040000000000951010001c2020000000800000008001610100000000000484040000000000000020000000200000008000000080000000000000020000000800000008000e100
  | 8, 2 => 0x4202000000000000001000000000000000000048404000b08080000000000000000000000000000008000000100180202000000080062080000000000018820000000004000000100000001000000020000000000000000000000100000004000484000007080000000000000000200310404000000000000002
  | 8, 3 => 0x2420000000004000000100000001000000040000000000000008000000000000002000000000000000800c0100000000040000000000000008000e1000018020000000004000000100000000001902000000000400000000000000000000002000000080000001000000010000000000320400000000100000001
  | 8, 4 => 0x24200000000000000000000c41010000c2000003840400000000000000100000000003204040000001000000010000000000000000000508000000000000000020003840000208808000a101001882020000000c00000008000000200000004000384040003080000061010019020200420404000000000000002
  | 8, 5 => 0x60000000400000010000000100004202000000000000001000000010000000200028400000000000000001000000020000000400050800000000000000002000084000000000000161010000000400000004000000000002100000000000000000800000000000e1000000000400000000000000000002101
  | 8, 6 => 0x9080000161000000c202000000000000000000000010002c2000000000c00000000000000000000002000000040009080800c4100000000040002840400000000000000200000002003104040000001000000010000c202000000000060080000000000019020200048400000000080000002
  | 8, 7 => 0x8006408080000000000000060000000000010800000000200000000000000080000000000000000002c2020000000400000000000000100000004000000000000000800c0100000000020000840400000000000000000000000000000080060080800c410000000002000284040000000800c8100
  | 8, 8 => 0x4202000000040064080000000020000000200000008006408080000000000000000000000c0000000800000000008220200000004000000000000002000242020000000400000010000000200000002000284040000000800c41000000000000000004000b080800061010000000000310404000000000000002
  | 8, 9 => 0x190200000000040003080800000010000000200000000000000100000001000000020030040400000000000000100000000000000000000000800161010000000200000000000000000000001000000000010440400000008000a10000180202000000080007080800c01000002c20000008400000000000000001
  | 8, 10 => 0x420000000000000000000000000000000040004840400000008000000200000002000000000000000000411010001c2000000000400000008000000000000004000584000007080000c4100000000040000000800000000000000100180200000000000003080000000000001420200000004000308000000002
  | 8, 11 => 0x31040400000000000a101000000020000000800000000000000000190202000000000000001000000000000000000058404000000100000000000822020031040000000008000e10100000002003004000000000800c010100014200000000080000000000000000000000200000008006408000000000
  | 8, 12 => 0x40060080800000000000000200000004000908080000002000000000000000000000010000000000082202000084040000001000000020001420000058400000000080000000000242000000000800010800001210000180200000000000000000000000020001c20200320400000308000000002
  | 8, 13 => 0x80062080800061010000c20200000004000908080016100000000000000000800000010000000200000004000284000000001000000010001c202000000000000000000000000000000400000008000108000000000
  | 9, 0 => 0x1000000000000000400000000000000000000000000000040000000000000010000000200000004000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 170 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 170 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1486 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 1472 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1486 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split z7_1440 (range_split z7_1456 z7_1472)))))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 900 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 896 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 900 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366919985829935820908531759972352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109901__k11_aux

theorem PEqualNP.Outside.V_meta_109901__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919985829935820908531759972352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919985829935820908531759972352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109901__k11_aux.upper, PEqualNP.Outside.V_meta_109901__k11_aux.lower⟩
