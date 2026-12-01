import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97337__k12_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x151f151f151f151f151f151f151f151f151f151f151f151f151f151f151f151f
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x555555f0555555f0555555f0555555f0555555f0555555f0555555f0555555f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_89 : Nat := 0x30303030000000003030303
def goal_89 : Nat := 0x5555ff005555ff555555ff555555ff005555ff005555ff555555ff555555ff
def roots_89 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0x3333ff003333ffffffffffffffffff003333ff003333ffffffffffffffffff
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x15151f1f15151f1f15151f1f15151f1f15151f1f15151f1f15151f1f15151f1f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x151515151f1f1f1f151515151f1f1f1f151515151f1f1f1f151515151f1f1f1f
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x555555555555ff00555555555555ff00555555555555ff00555555555555ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x515151f0515151f0515151f0515151f0515151f0515151f0515151f0515151f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x15151515151f151f15151515151f151f15151515151f151f15151515151f151f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5555550555555f005555550555555f005555550555555f005555550555555f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3f3f3f0f3f3f3f003f3f3f0f3f3f3f003f3f3f0f3f3f3f003f3f3f0f3f3f3f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x111f111f111f111f151f151f151f151f111f111f111f111f151f151f151f151f
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0x1111ff001111ff555555ff555555ff001111ff001111ff555555ff555555ff
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0x55555f0055555f0555555f0555555f0055555f0055555f0555555f0555555f
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0x33333f0033333f0f3f3f3f0f3f3f3f0033333f0033333f0f3f3f3f0f3f3f3f
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0x333333003333ff00ffffffffffffff00333333003333ff00ffffffffffffff
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x1515151515151f1f1515151515151f1f1515151515151f1f1515151515151f1f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0x11111f1f11111f1f15151f1f15151f1f11111f1f11111f1f15151f1f15151f1f
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0x111111111f1f1f1f151515151f1f1f1f111111111f1f1f1f151515151f1f1f1f
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0x555555005555ff00555555555555ff00555555005555ff00555555555555ff
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1515150515151f001515150515151f001515150515151f001515150515151f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x11111f0011111f0515151f0515151f0011111f0011111f0515151f0515151f
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x11111111111f111f15151515151f151f11111111111f111f15151515151f151f
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0x111111001111ff00555555555555ff00111111001111ff00555555555555ff
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5555550055555f005555550555555f005555550055555f005555550555555f
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3333330033333f003f3f3f0f3f3f3f003333330033333f003f3f3f0f3f3f3f
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1111111111111f1f1515151515151f1f1111111111111f1f1515151515151f1f
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x1111110011111f001515150515151f001111110011111f001515150515151f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (6, 2), (7, 3), (11, 3), (5, 4), (6, 4), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12)]
def r1sG : List Nat := [5, 9, 6, 7, 11, 5, 6, 9, 11, 14, 13, 14]
def r2sG : List Nat := [1, 1, 2, 3, 3, 4, 4, 8, 10, 10, 12, 12]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf92e6db5c5bb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80c6031c01b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (5, 4), (9, 8), (13, 12), (28, 12), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24)]
def r1sG : List Nat := [5, 9, 17, 5, 9, 13, 28, 17, 21, 28, 25, 28]
def r2sG : List Nat := [1, 1, 1, 4, 8, 12, 12, 16, 20, 20, 24, 24]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7564fbb865805664ea4f45b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444470303030cccc00033003300888888883030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6a546a146884
  | 5, 0, 0 => 0x6a14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa40b69fc4e725bf496
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff8368f80c70007c97
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_89
def pairsG : List (Nat × Nat) := [(9, 1), (17, 1), (9, 8), (17, 16), (25, 24), (88, 24), (73, 65), (81, 65), (73, 72), (88, 72), (81, 80), (88, 80)]
def r1sG : List Nat := [9, 17, 9, 17, 25, 88, 73, 81, 73, 88, 81, 88]
def r2sG : List Nat := [1, 1, 8, 16, 24, 24, 65, 65, 72, 72, 80, 80]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584372993]
def xsM : List Nat := roots_89.map (· &&& dom_89)
def goalM : Nat := goal_89 &&& dom_89
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9a920602
  | 4, 0 => 0x929c73288d8258f1840898a8358ea24834c035e234241c29
  | 5, 0 => 0x840898a8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c000000000000000000000000000000000003030303c000c00000000000c000c000300030000000000030003c0c0c0c000000000000000303000000000000030300008080808000000000808080b0003000000000002000200
  | 0, 1 => 0xc0c0c0c00000000080808090101010000000001010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x259142583425134251746251421434
  | 5, 0, 0 => 0x25134
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 90 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xea001fb7548afe0eba5dfb75
  | 0, 1 => 0xfffa20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc0003f334ccbfc0c380c3300
  | 0, 1 => 0xfc3f3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_89 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_89 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_89 == dom_89) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_89 goalM u ys) : RunD dom_89 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_89 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_89 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_89 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_89 roots_89 goal_89 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_89 goal_89 := by
    have h0 : isConstB dom_89 goal_89 = false := by decide +kernel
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

end S_89

theorem low_89 : Lower dom_89 roots_89 goal_89 6 := S_89.noCircuit

namespace S_90
def pairsG : List (Nat × Nat) := [(74, 10), (82, 18), (88, 24), (90, 26), (74, 66), (82, 66), (74, 72), (88, 72), (82, 80), (88, 80)]
def r1sG : List Nat := [74, 82, 88, 90, 74, 82, 74, 88, 82, 88]
def r2sG : List Nat := [10, 18, 24, 26, 66, 66, 72, 72, 80, 80]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [99344104163850]
def xsM : List Nat := roots_90.map (· &&& dom_90)
def goalM : Nat := goal_90 &&& dom_90
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9413061
  | 4, 0 => 0xb2af6ce78a1ce7457723a8c54b0abe70
  | 5, 0 => 0x7723a8c5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a01400140000000000140016828000000000000282800040404040000000004040404a0a0a0a000000000000000140014000000000014001402828000000000000000000040404040000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xf544b334aa345194
  | 5, 0, 0 => 0xaa34
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 91 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x122eb97bffeddeb97b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f32c383bfc0cdc0030
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_90 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_90 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_90 == dom_90) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_90 goalM u ys) : RunD dom_90 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_90 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_90 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_90 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_90 roots_90 goal_90 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_90 goal_90 := by
    have h0 : isConstB dom_90 goal_90 = false := by decide +kernel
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

end S_90

theorem low_90 : Lower dom_90 roots_90 goal_90 6 := S_90.noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_57 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (6, 2), (7, 3), (11, 3), (19, 3), (5, 4), (6, 4), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (28, 12), (17, 16), (19, 18), (22, 18), (21, 20), (22, 20), (28, 20), (25, 24), (28, 24), (27, 26), (30, 26)]
def r1sG : List Nat := [5, 9, 17, 6, 7, 11, 19, 5, 6, 9, 11, 14, 13, 14, 28, 17, 19, 22, 21, 22, 28, 25, 28, 27, 30]
def r2sG : List Nat := [1, 1, 1, 2, 3, 3, 3, 4, 4, 8, 10, 10, 12, 12, 12, 16, 18, 18, 20, 20, 20, 24, 24, 26, 26]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 15
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc461122f
  | 5, 0 => 0xe1e622f0b5b5bc32a9e72701a7a7eaf98f9570a78b4dccdc7f95d5885b35c641567403934f6731103d11f78b387480052515df97167b5bfa028c45e6
  | 6, 0 => 0xb762f0afb41bdfa3aacb8ff0599be9b2564c93562c35619121a8620b20b0149c14e17f6b09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55555555f0f0f0f0cfcfcfcfaaaaaaaaffff0000ff00ff00fafafafae0e0e0e0
  | 0, 1 => 0xffffa0a0a0a0a0a00000ffff11111111cccccccc0f0f0f0f00ff00ffeeeeeeee
  | 0, 2 => 0xffffff00ffaaffaafff0fff0ecececec
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xc46811446411aa232ced5788cb228c415b94620990a65912d518904528c4601146259d4a31148a5188c4628d64525462320ea3118a45
  | 6, 0, 0 => 0x6232c876008cb23566311964600c4b22946232c8a61882659186232c8e600c464114031196751c846591871119646
  | 7, 0, 0 => 0x3119645
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xad3484579e667575efca596f7ffe0227c1f88bffffff0e3999
  | 0, 1 => 0xffe86a8104244007f76504000c596bc28619981f03bbafbfff
  | 0, 2 => 0xffff337d7fbdffcff778f3df9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffc4071c603c71cfe000077ffc000781f80038e3ee000000
  | 0, 1 => 0xffc000000000000fffe7cf380c1863c78e39fc3f03ff830c7f
  | 0, 2 => 0xffff00781f9dff8ff01830c78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 1
  | 5 => 16
  | 6 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x825476e9
  | 5, 0 => 0xce52c4facd39c9f0cd02aab6b49b635da23928b7989ce8d7887f5fa96c3d0aee5f84236f519fbd25476b04832f7dd14f27b9bfe120f514d61f16380d11bd14fd
  | 6, 0 => 0xd7376358d5d7a2cec3e14ac6974979bd92b4184b7f5dffb962f72036569c8b9034b0cb8f258c480e202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1610021000000000100012100e1000001000021000000e100000100006100
  | 6, 0 => 0x1000000000000000000020001000100000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 8 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_39

namespace S_61
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (33, 1), (5, 4), (9, 8), (13, 12), (28, 12), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24), (56, 24), (33, 32), (37, 36), (41, 40), (56, 40), (45, 44), (60, 44), (49, 48), (56, 48), (53, 52), (60, 52)]
def r1sG : List Nat := [5, 9, 17, 33, 5, 9, 13, 28, 17, 21, 28, 25, 28, 56, 33, 37, 41, 56, 45, 60, 49, 56, 53, 60]
def r2sG : List Nat := [1, 1, 1, 1, 4, 8, 12, 12, 16, 20, 20, 24, 24, 24, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 14
  | 5 => 21
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe6f09be1ae054c46865caf2a7f9e9ec97460f2d770333a8e6f9a33a06b466abd51e5dc714b49906a34199e16193a20f3160839ec085d682b
  | 5, 0 => 0xf6c3773ce822043fd24ccf0ecfcd481eaf7648c19aaeb1999953016468652c875a7f155357df1c2f524a38024d85af6445a0ae9d444174143d75ea881c7b7505107f9fde0fa633c90ce7aa0805d65b6e0182928b
  | 6, 0 => 0xe3c1d732d3b21256cefa400aa323d1d68cff9f0a6921a5eb6888f6dc30ead9672f8f2932
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444444444444444033003300330033cccc0000c8c80003300330033003300ccccccccc0c0c0c3333000033330000cc88cc88cc80cc82222222222222222
  | 0, 1 => 0xccccccccc8c8c0c3322000033220000cccc8888cccc888a222000022220000cccccc00cccccc03300000033000000cccc8800cccc8800000000003030303
  | 0, 2 => 0xcccccccc000000030303030303030300000cccc0000cccf333333333303330cc00cc00c000c003322332230203020ccccccccc8c8c8ca222222220202020
  | 0, 3 => 0xcc88cc88cc88cc8b3223300332233008800880088008803333333322002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x110e84180d54a0a6041488048889047888041b88041b48c41ad4041a4804100c84188e64194804188204
  | 5, 0, 0 => 0xc40320c5b20140220108311010518893028c44019403110e9716ac05bd806aa8c440656831100b8112c0588c44028c4401d6ee2580b7692cc5
  | 5, 0, 1 => 0x3111405bad56028d622014622010b7158e65
  | 6, 0, 0 => 0x17112c75b8896065800188804b889601dae222ac06b8896055aeb112c0605c560196e2d92c06
  | 7, 0, 0 => 0x17112c05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa348050c31dfa3f84af3ce2fff6d9fa3f84fffefb55cb7f
  | 0, 1 => 0xffffddfa3f84ffffff500b04ff3fe6aa3c80ff3fe6000926
  | 0, 2 => 0xffe008cc96d105c07bfffefbaf34c0fff6d9ffffff55c259
  | 0, 3 => 0xffffffff3fe6050862ffe86a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f0c71ff006000f38e0ffc6d0f03f000f38e000000f
  | 0, 1 => 0xffc6d0003800f03f0f000000ff3fe0003800f03f0000392f
  | 0, 2 => 0xffc000cc86d00fc0fffffef00f00c00f00c0ffc6df000000
  | 0, 3 => 0xf38ef0f38e0000000ffc000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcefa400a
  | 5, 0 => 0x9ad58d1b653667d861c1332d43e2c35c41fba8d22fa0b86e
  | 6, 0 => 0xcc9e836fb9bca21d938a2981782e51cd653667d836487f0126460bbe1c4a1dc11acbddc71944d73e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x210100002100a1010000e101
  | 6, 0 => 0x100000001000000000000000100000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 2), (6, 4), (14, 10), (14, 12), (28, 12), (22, 18), (22, 20), (28, 20), (28, 24), (56, 24), (30, 26), (58, 26), (38, 34), (38, 36), (56, 40), (46, 42), (58, 42), (46, 44), (60, 44), (56, 48), (54, 50), (58, 50), (54, 52), (60, 52)]
def r1sG : List Nat := [6, 6, 14, 14, 28, 22, 22, 28, 28, 56, 30, 58, 38, 38, 56, 46, 58, 46, 60, 56, 54, 58, 54, 60]
def r2sG : List Nat := [2, 4, 10, 12, 12, 18, 20, 20, 24, 24, 26, 26, 34, 36, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [33114701300226]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1ded6f73
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa80002aaa80005500550055005500aaaaaaaa0000000154000001540000028282828282828284444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfd4ff0afcf9cfffa00ad4f90d6b5ff73bc6f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe007cf1cfff000000f00c620da319c25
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

theorem low_79 : Lower dom_79 roots_79 goal_79 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000000000000000, 10, 74)] (by decide +kernel) (by decide +kernel) low_15

theorem low_91 : Lower dom_91 roots_91 goal_91 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_90

namespace S_93
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (5, 4), (9, 8), (13, 12), (28, 12), (17, 16), (21, 20), (28, 20), (25, 24), (28, 24), (88, 24), (69, 65), (73, 65), (81, 65), (69, 68), (73, 72), (88, 72), (77, 76), (92, 76), (81, 80), (88, 80), (85, 84), (92, 84)]
def r1sG : List Nat := [5, 9, 17, 5, 9, 13, 28, 17, 21, 28, 25, 28, 88, 69, 73, 81, 69, 73, 88, 77, 92, 81, 88, 85, 92]
def r2sG : List Nat := [1, 1, 1, 4, 8, 12, 12, 16, 20, 20, 24, 24, 24, 65, 65, 65, 68, 72, 72, 76, 76, 80, 80, 84, 84]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [84994399731969]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1a9c2224
  | 5, 0 => 0xf604d5f7f43b863fbaa93a3497feb5289028597a7d10cf9672f31d2e36490a0e33563d383196aef11b7ac4e91a67e2ea116b396f02c61392
  | 6, 0 => 0xe2251973c6b8b985bba31ac89bba0d6c9134d666827c04663711957c1e233b2e02f05875
  | 7, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88008800000000008800880333333330000000000000000c0c0c0c000000000c0c0c0c000000000000000011111111cccc000000000000cccc000330033000000000033003300ccccc0c000000000c8c8c0c222222220000000022222222
  | 0, 1 => 0xcc00cc0000000000880088033333333000000002200220044444444000000004444444733333330000000000330033cc88cc0000000000cc88cc00033003300000000003300330000cccc000000000000cccf32233220000000033223322
  | 0, 2 => 0xcccc888800000000cccc888b33333000000000033333300cc00000000000000cc00000323230300000000032323030cccccccc000000008888888b32200000000000033220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x622c5ab499406518a403288b1025602280ca31140f51940c528c450394456a4ca31140c51aca032940a49946829cca3114045
  | 6, 0, 0 => 0x62994066188a0519aa311406600c45881683114066188a0699803115a6500ca0519462280e66
  | 7, 0, 0 => 0x3114065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x522197ffc0033256d2000a40fa4fe257979cbfb7fdaabe5bf
  | 0, 1 => 0xaf2a197ffd0caa83481fff18dff6ffb286863416c077ffffff
  | 0, 2 => 0x3fffffffedff6aa0f206e6bfb7ffeb7ff49fc4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80033206d0001ff8f00fc007871c3f206d000e007
  | 0, 1 => 0xf00007ff8003fe3ff1ffe38f0f0e387878e3c3fc0fe1efc77
  | 0, 2 => 0x3c1ff0ffe1ff0000e006640da3ffc00e001c00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
  | 5 => 18
  | 6 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdde4f9eadcc6ccf1dcbfe90fc37d243db7507463adb11717a4292a3e7eb9c84061a2d8285ff8bc81594a539446604782416860ff333e2b2923167e411dc7ecc80a2823f3022f4b0d
  | 6, 0 => 0xdcc6ccf1c8cbb5b6c5157f0bbf3ad1c9a8d49e7b97cfd6749170f91d827520847bc2f6316fac8fea63b414c55d05abd843bcfd8a3d0e949d2aa9ff7d2767d654178e18bc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd10100012101000021000000e100a1010000e100e1000001d10100002101210061012100
  | 6, 0 => 0x10001000100000001000100010001000000010000000000000000000100010000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_89 roots_89 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 8 := S_93.noCircuit

theorem low_94 : Lower dom_94 roots_94 goal_94 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000050505050, 2, 6)] (by decide +kernel) (by decide +kernel) low_90

namespace S_122
def pairsG : List (Nat × Nat) := [(74, 10), (82, 18), (56, 24), (88, 24), (58, 26), (90, 26), (98, 34), (56, 40), (58, 42), (106, 42), (56, 48), (58, 50), (114, 50), (74, 66), (82, 66), (98, 66), (74, 72), (88, 72), (82, 80), (88, 80), (98, 96), (106, 104), (120, 104), (114, 112), (120, 112)]
def r1sG : List Nat := [74, 82, 56, 88, 58, 90, 98, 56, 58, 106, 56, 58, 114, 74, 82, 98, 74, 88, 82, 88, 98, 106, 120, 114, 120]
def r2sG : List Nat := [10, 18, 24, 24, 26, 26, 34, 40, 42, 42, 48, 50, 50, 66, 66, 66, 72, 72, 80, 80, 96, 104, 104, 112, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [64021756250634]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 2
  | 5 => 21
  | 6 => 15
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x50b48bbb0ba32e3e
  | 5, 0 => 0xf7d98ef4e582d713da706d3ec1391d9bb79750f7a2b8d3e29362a53d82c7c4c5817900ee71b7ce1e6c08278064ee6a915c44953159decb6958e1f408251b644424fe93ea0e716ffb0a074d1c02e7b4e90232be72
  | 6, 0 => 0xc2a576ecc042794abf9d3c79a11cf2c09aa7785694313c408716937f54a2a1e151cf746f517260153175902124ac2c941246d04e0a3f9f99014bd3c7
  | 7, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000b41414141414141400000000000000028282828000000002828282800000005040404050404040000000000000000a0a0a0a0a000a000a0a0a0a0000000141400001414000014140000141400028002800280028002800280028002804040404040404040000000000000000
  | 0, 1 => 0x808080808080808080008000800080141410101414101000000000000000008080808080808080000000000000005050404050504040505040405050404808000008080000080800000808000101010101010101010101010101010100000000000000002828282828282829010101010101010101010101010101
  | 0, 2 => 0xa0a0a0a0a0a0a0a080808080808080901010101010101014141414141414168002000280020002800200028002005040404050404040504040405040404a0a0a0a0a0a0a0a0a0a00000a0a000141400001414000000000000000000028280000282800002800000028000000000505000005050000050500000505
  | 0, 3 => 0x800080008000800080008000800080141414001414140014141400141414028000000280000002800000028000001010101010101010505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0x288320294473014a2aa8ca515026549441429661549525128ea50c54652a8f03294417994a20a9ca5104cd52b02b328c415195251040a5120e65
  | 5, 0, 1 => 0x164944152eb2a32e0a20994a20dc0b6288265
  | 6, 0, 0 => 0x5104c052882a4198a20dd4662882a3498a20e5466024a20a94a20ab6662cc415198a20aa0662882a3018051050650144a3994ba1054662b041519925105466
  | 7, 0, 0 => 0x5105465
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4a68217ffc9afe13fa9fff26bfddffef3976fad65f7ab5f263
  | 0, 1 => 0x5afdb9fffc9ae940011ffffff422c992d7edcc001b294a048c
  | 0, 2 => 0xfffdbdad7ffded65f7bfffffffffffff3940ab9cbb7c31a241
  | 0, 3 => 0x109598fbdfefe941b794a0d9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xce7e217ff8003e03f8000e000f98fe063070f8c6077a00e000
  | 0, 1 => 0x7198e338003fe00018cff7f000c19003edcc003fffff048c
  | 0, 2 => 0xfffdb9803fffc00067a00fb7ffffe1f630000318007873e3c1
  | 0, 3 => 0x198fbc7efc000079ff1fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 8
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd5b699d18d6c922872faedb266318a2553eefe434de301cb0d106d2d042ad47d
  | 6, 0 => 0x95745bd48d77a5d88ca6c7588bd0b10679ff66195f9e90f753eefe43369b876d0a158780
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xe100c10021006100000000000000c100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_90 roots_90 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 16 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 15 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 0 = true)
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 8 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 8 := S_122.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

def isoMv_87 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_87 : Lower dom_87 roots_87 goal_87 6 :=
  lower_iso isoMv_87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79

def isoMv_103 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_103 : Lower dom_103 roots_103 goal_103 6 :=
  lower_iso isoMv_103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79

def isoMv_121 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_121 : Lower dom_121 roots_121 goal_121 8 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

namespace S_63
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (33, 1), (6, 2), (7, 3), (11, 3), (19, 3), (35, 3), (5, 4), (6, 4), (9, 8), (11, 10), (14, 10), (13, 12), (14, 12), (28, 12), (17, 16), (19, 18), (22, 18), (21, 20), (22, 20), (28, 20), (25, 24), (28, 24), (56, 24), (27, 26), (30, 26), (58, 26), (33, 32), (35, 34), (38, 34), (37, 36), (38, 36), (41, 40), (56, 40), (43, 42), (46, 42), (58, 42), (45, 44), (46, 44), (60, 44), (49, 48), (56, 48), (51, 50), (54, 50), (58, 50), (53, 52), (54, 52), (60, 52)]
def r1sG : List Nat := [5, 9, 17, 33, 6, 7, 11, 19, 35, 5, 6, 9, 11, 14, 13, 14, 28, 17, 19, 22, 21, 22, 28, 25, 28, 56, 27, 30, 58, 33, 35, 38, 37, 38, 41, 56, 43, 46, 58, 45, 46, 60, 49, 56, 51, 54, 58, 53, 54, 60]
def r2sG : List Nat := [1, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 8, 10, 10, 12, 12, 12, 16, 18, 18, 20, 20, 20, 24, 24, 24, 26, 26, 26, 32, 34, 34, 36, 36, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 50, 52, 52, 52]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 8
  | 6 => 77
  | 7 => 77
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf3897635cf6ec789bab1e85fa36c1c719bfc9f1e6a0153b25b45ae1501d0f80e
  | 6, 0 => 0xb71d2d87a898adeca76b4f4da47192b6a07792429b5bb1f199d170c597c47c1b919631ea91044f178eaae584792f85fc76711a506df603116c8c6b616740b07266c925b06437af456117005560df19d360cdeb92605cf99259328847544d5c36519c89944e54bd934cd391e84ac954934a87dc2f479721794702dc3b465d31f04487986f43e0bf3842c9bb703d9d2ccf3cafee803bc2caa43b3a508c358231292a55535329d53e962967649127ab8edf2411b2591fbacff51f1b30f31cc1c76018667dc9185ae16017407d6b149ae07f148feb9a12d7e57c1182c6e911734e1c0ebbdfe608a714d3074667d8061909390573298d052d688b03e84179008bbbc1
  | 6, 1 => 0xfd0daae1fbada986efb20903ed589f70e5d3fff0e2199ef9e12e834bdefd89bbd89bc046d60a019dd1bb4020bd599473b792a617
  | 7, 0 => 0xa8fc3611a69e95f1a32c97658ed4acb6861a5c8184fccbd184135e95824f20f6824ebd767b7c8fb079930e2178e4f5a274289a006bc4a6676ad5427668db01f7644d152061ede0566013f4555a910ab559ccc4ac56b134915593a3e1537f76e652b235144cd640494cae6cf64c8d80f44a598181497bcdb2492e513d480017ee47c656fb43a4ce573d7b1e3a3d4337b83d0508da3cc117773b4067bb3a2919be3a1a9e3834f9221f34e3ed303284b86630b17a1b2ee5f83b2e00a7792de5fa2426ebfa142070a6001d2459041d0c61251c1160c61c02e4e51af782c81ae5543519b22bfc16ed244d169ad4dc147ef837106602d20ecd7e0607f908f70451cc9a
  | 7, 1 => 0xfc1eeddaec663512e9a376e3e3aa85bdc982fc62c7bf284bc4628c2dbe620e8cbcfd0d22baf4e799b978175fb8f04debb7f96484
  | 8, 0 => 0xd43a869fb03b1c5fa42346308f8b65ae8d2c30e48302b3d677cbd1823e51fe3b242a74e0196926bf17a485a0167ebc1d0ee8d64b
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa5555aaaa5555eeeeeeeeeeeeeeee0000ffff0000fffffffffffff0f0f0f0ffff0000ffff0000ff00ff00ff00ff00fafafafafafafafa1111111111111111
  | 0, 1 => 0xeeeeeeeeecececec000000000f0f0f0feeeeeeeee0e0e0e0eeeee0e0eeeee0e00505050505050505ffffffff00000000f0f0f0f0f0f0f0f0cccccccccccccccc
  | 0, 2 => 0xf0f0f0f0f0f0f0f00ff00ff00ff00ffffffff00ffffff00ff000000ff0000005555555555555555cdcdcdcdcdcdcdcdeee0eee0eee0eee0aaaaaaaaaaaaaaaa
  | 0, 3 => 0xfffff0f0fffff0f0ffccccccffccccccfffffffffff0fff0ff00ff00f000f000cceecceecceecceeffffeeeeffffeeeeeeee0000eeee000000ff00aa00ff00aa
  | 0, 4 => 0xffaaffaaffaaffaaaa00aa00aa00aa00eecceecceecceeccfff0fff0fff0fff0ffaa0000ffaa0000ff00aa00ff00aa00aaaa0000aaaa00000000555500005555
  | 0, 5 => 0xcccfcccfcccfcccffffffff0fffffff0ffeeeeeeffeeeeeefffffffffaf0faf0faf0faf0faf0faf0ffffaa00ffffaa00ffffffff005500551111333311113333
  | 0, 6 => 0xaaaaaaaaa0a0a0a0ffffaaaaffffaaaaeeeecccceeeeccccffff0000fafa0000ffffaaaaffffa0a0ffaaff00ffaaff00ffffffffaaaa0000050f050f050f050f
  | 0, 7 => 0xffff0055ffff0055ffaaffaaf0a0f0a0fff0f0f0fff0f0f0cccccccccfcfcfcffafaf0f0fafaf0f0ffee0000ffee0000ffaaaaaaffaaaaaafffffffffafafafa
  | 0, 8 => 0xaaaa0000aaaa5555000055550000ffffffaaffffffaaffffffffaa00aa0000000f0f00000f0ffffffafafffffafa0033333300333333fffffffffafaf0f0
  | 0, 9 => 0x55005500550055fefefefefefefefe
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x80c1011ea0c1010c39420304046a8a060808c5080c10616a28109101d420202182a8406080805
  | 6, 0, 0 => 0x140d109104d850212210a06147cf0212418004060808653a0ce0910418503126c816614244132c1582030424790614681093241850312208186080c1090c4d85030c40b9661454a09104d8182022080e6140c1092441850304248906
  | 6, 0, 1 => 0x14b8a09104185035a08490614084900015960304ac410614a8108205d852304208176520c10910418503104cb96614084862615850304248286140d3884c5d85030494817614911891041820304248006080c101104d8182122098e6
  | 6, 0, 2 => 0x140c110005d9c030424437608d8109108582030425a90608d0109104182091040b05608cc1091041821528244106080d9091041850304189976620c108205d850304208306080cf021241851f06080866140c1011201850304257906
  | 6, 0, 3 => 0x6f8109104182021220985614208172c1582037a08410614080890c1585152820817606084bc2039820304ec4106140cf02205d82020220805604244100a39820212188056148c1090c41853a042431061455c891041820344244106
  | 6, 0, 4 => 0x20304044376140cf02124d8203040431060608486203985030424841614243102c158503042430b6080c10978418203042469061454a090c418203042080b6800c1091041853f04244106
  | 7, 0, 0 => 0x2819e042483040608e091041c503480848620e2a10304244107140c0891040b38a06084102e59c20304244106ee005021040b85600101891040b30a0608488202dc50304ac48820e28fb604244107140d38212209b8a2a0c108205dc51f045048820e281a412208167
  | 7, 0, 1 => 0x8d818212208380140d1091041800a6c0848842c005030425a906080c10910409b8014244102c158203045048820e2818212208437080c10910402b8a06901011041c503040448620e00203042431060028a941220830a0608410425dc00a06c848820ce020304244107
  | 7, 0, 2 => 0x140c10112209b80080c109104d850212208130ae2818212209c6700281820224330a06084862059c00a04243100ac281b90424410715141821220838a06084862001c51f06244102ce281a40424413700101820220830a2a0c1090c41c044060848820c00182122080e6
  | 7, 0, 3 => 0x28182104cbb0406084882099c527460848820e29b0304208177140c109104cb38014084882615850304208132ee2938212208057140c1141040bb8a04244100b1dc00a06083102ec28a830424413700281827620830a340c1090c41c53604244100ae281821218c907
  | 7, 0, 4 => 0x50304248006140c11412209b8a06f41091041c00a060848626c29b030424310708541821220838406084882039c503042441092e281822824310714541a71220838a060a4090c41ce84060848820e2970304244107
  | 8, 0, 0 => 0x50304208176002810910402b0a2a0c1091041c503040448820e0020304244106140c1091041338a06901091041c00a060848826c29b0304244107140c10910409b8a0608a091041c50304244100ae0050304243106
  | 9, 0, 0 => 0x50304244106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 53
  | 9 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2548a125a9251f5f7fcbeffff006df8003fdeffffffb79e739ff9207ffc02124bfc1fc1f842ededfb7fffffe0a0803410000
  | 0, 1 => 0x7d7dff0f3dfe40000048618c67d7dfe0e39ce5f5e39cbee6b51212048000003fffff2000108e8e8e25e798c57172dc2cb5f0
  | 0, 2 => 0x17171da186739b403e03e07bdffff07fffe31a4a481fc10000dadaa6da69041797ade2cb5f0787de72e3f9cc949564965bef
  | 0, 3 => 0xfffae7fff9ad77b7adfedb5f0fffffffe7fdee4bfc1b41e0007d5cff0fadff7ffffffffffff7d10072f80211b401603e03ad
  | 0, 4 => 0xb7ff5ff5fefbc0094048058425c7db72b3f7cbebff9ff9fe73b79207f5c02124adc1fc15842250001258021001228000a410
  | 0, 5 => 0x5d5cbf0bad7f3ffff9ffffef7ffffffffffffffffffff9ff7be8ede37e7f9cffedc1fff58c6fffffc8a014620a8d23414a0b
  | 0, 6 => 0x2525580410ca7fedd7fff5bef7d5cb72fad7d3fe481fff0084ffb75fffd0eb6dffc1fd7f8c6fffffda5806305c487206018c
  | 0, 7 => 0xff92a7ffc1252dffd7b51e329fafae7fe798c57172dcaebdf6ede8e37ff9ad7fe481fff0084b7b75ff5d6fbfffffffffffff
  | 0, 8 => 0x25580016daf6a481b690000ffff5ffffefbffffff680594a000518000652bffffffffffff212148049283fffffffffe7bd
  | 0, 9 => 0x4800a00a01043f7f7fdffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8007f8407070dc0c31ff00fff8007ffffffffe071c600ff0007ff8000003fc1f81f800e0e0c01c71fbf8f8f23f3ce00
  | 0, 1 => 0x1c1c37030c7c000001f8e39ff1c1c30000000070001c0c00001f1f3fe38e043ffffe0000000e0e0c01c718007070dc0c31f0
  | 0, 2 => 0x1f1f3fe38e7fffc03e07e07ffffff07fffe00000001f800000ffffffffff8407c7cff8e39f0001c07000c0000000000001ef
  | 0, 3 => 0xffe0c7fff18007070df8c31f0fffffffc7f80003fc0001c0001c1c37030c7fffc70dffe31ff1c00070300003fc00007e01ef
  | 0, 4 => 0xff07e07e7bc0000000000001c1c37030c7c383ff1ff1fe00000007e00000000001f800000000000000000003ffe001fe10
  | 0, 5 => 0x1f1c3f038c7ffffff1ffffe001c1c37e30c7ffffffe071c600e0e0c01c71803fc001ffe0000fffff81f818438f8f23f3ce0f
  | 0, 6 => 0x3fc001ffe01ef1c1c37030c7c3fc0000700000ff0007ff8000003fc1f81f800fffff800000007c7cff8e39ff
  | 0, 7 => 0xff00ffff8184003fc0001c000e0e0c7fc718007070df8e39ffe0e0c01c7180070001f8c0000000007e0007bfffffe071c7ef
  | 0, 8 => 0x7bffc001ffe0000ffff07fffe7bfffffe0000000001f38000e7ffff831fffc7efe3e3c81cf383fffffe071c600
  | 0, 9 => 0xff00f81f81843f3f3dc7df7ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 74 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 74 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 74 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 74 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 39
  | 6 => 209
  | 7 => 247
  | 8 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x895dba121534a09e
  | 5, 0 => 0xfced1906f484e9edf047fa88e3f49658e2ff509ed51e0118ce89d308bd765735aad52fdea9a0fb8c959e4307848c636b7e4ffc7f6fcb7ce46ed6372a68363310642a624862b411115c9a46cd5a6684cb55ddb47c54e55661545effdc38ec11ba3808cf812e737f6a2b6a7e3d2849cf4d2800ba8a278fc88a2065573f1f4125771efe49521b802b2e18cf588c17f869a612d42d2d0f32e6e6047b3e88
  | 6, 0 => 0x3a75cc833a5309ac39b6ce1a367fe06b35e2418d3528e206324f85182fedf4002fe2e0532fd3221f2f4894ad2e00a7792d7eac9529f9f12b298caa252920af4e28d427a8282b699427a2b1ad26bcb7da219084bb1ff147e71fe205301fbf3ceb1ed2190f1df000af1ba5c5371a4fe54519b9c8681981218218917f9417f42600178f9dc81788ef50170095b513e23a6c13bbb735132809e31229ef521204e72a11f4ba6d112e07290f32e6e60ef925f30eef30450ee8d64b0c76b2fc09ea9178097f42550567fa510437d7d203d793ba03ac249f0330b35302f9ec8602d338cd02c256eb027336b302064bea01eb76ea014d6d300119280e00ae951800412c3d
  | 6, 1 => 0x7e1df5e77d68a6c77d3ab3ae7c1d2c5778b944807800ad2e775e3e2c74289a006ff442ca6eaf552a6dd164e96d96c7aa6d7bb37a6d6172a36cd020406cc1acb76acc82b869904ec9689eda76682cfc4166899712647309a46452eb0d642a62486415b43d62c7ad3b629a1d46628562b16130f73c60c03ec660b20f5b5fc4a3aa5f3c4a0f5e8bb1c25d9e8de65a306ec7570000b756882d2e560eb095559b09524ed591294e2680794e24e1914df656554cea2c554987522148ea4972479899714668985f45054006442a69e743a4ce57433fa33f42bbf588429c0ff2421efd33419fe2174183cd8d417c5d424042a65f3efe3b2b3eb076c03e8136503e51fe3b
  | 6, 2 => 0xdb010e31dad02734d63d5bf9d4e6c38fd47f7a3bd43a869fd38a3481d0e09d4cccf82890cc98182cc72b1105c49eaffdc476fc82c1e22041c1438dfbc0eb8503bff9ab6cbbc01f92ba91b1d3b533f09fb4fd6111b4e1b4b7b4081b57b2aa4fc4b0e7594fb03b1c5fafa76697ab6e7098aa939139a9a87301a750f76aa4292f40a406231da09ee23d9f67cab99ea8900c9e5b2f2f9d2ef03c9b09cd72998bcfd199357d91981307c2973ceb8395b99e2f9588eb7e91ee75969180cfe58f8431c68ef1f7438dd86dd48d2c30e48b955b258b726e8e8b5cd5cd8a7a9db88a34206a8781e194862eae4f85a908c18577d88582572dd280a1645e80231ce37e6b005c
  | 6, 3 => 0xfe1584a5fdaefc54f83989bdf6b5bc52f518c91cf44034d6f3cf20daeed2dfb9ee0d2566eb2014dbeb1dc141e22a51c0e1909ee4dfdcb5a4de4f3b30dc29c0fddc0d1a39
  | 7, 0 => 0x2d6782ad2cf45da32c9d909e2b5379482ad2a9b42aa9504828a5bcb4285b3b582616df2125029ba324f1d90e24c4815c241a19e722f2b39021f40ce020bd10b41eb180c41dbf2e791cf1298c1cc9b3b41b9b06e31acafc521a1563af19b15e681983ef5b19728323196926bf194d07b418bc18ae189246be17802805167ebc1d159b56a6147805fc147387c8141f8fdd140ddc3213b478a211f546a611c9fc5910739a890f52f7e70e50224f0de1f81f0db6ae630db3a33c0d359d660c0c577e0b8bbf6b0ae68dfb0a5133e10a4a180907852a5a07540f08063f5ebf0626d89105e2e7ad0544cdf6052b8f990402104d03edab4902f5fddb02c7e1c600f26ece
  | 7, 1 => 0x655e0be164bb1a686438425e62125aeb61b0ce8d60a42f025e4f53365bcd8fcd5ab5abb1595fd07058bcfd2357c46348560409b255e7a0d6555e780a545effdc542b0a20538ed0be5310cae852e1023b526f455b52652dd55164663951529dc450c1bb7d509f8ca34f85907a4f1c75a54b550f714969bbff48a30f4847a51ae0467f515d45d1eda14541e8484514c0b444aae86243cfd02242a809fe417604ab400015073fd89f2f3efe3b2b3d084ce73cd4cbae3c5cd0913aefec363a9cdd1a398f9d1e38495668376a4f69375c328c3661bf2535db23933551f27834d1c21a34bd92e333513a6031c32ec331b30d7c315f0dca30cd8a4230a941482f474c87
  | 7, 2 => 0xa7cc66c2a6ea9da8a6bea662a3efa234a3dc3944a3ac4ce7a32013a5a304b735a039bc459deb9d439c26fc249bca85189b67b39d97eea95496f519d9956af0e495546bd094dbd1b4936b4ccf935864a691869cbe8f0950aa8d8425078c0b847c8b9a7c8c8b4b4a8a8b3625d88a7a9a9d88c8f86088ac19158644821285cf5b43856ebf5584d2c17583b31a7d80b185227f2d59fd7c3a52057ac3e1087a5ac63379ff8fe979fc07f678ba6f2e773a3b4c764d3db575a3370771e3fb2171631f676e52937b6d5d4dc16c615d286bf88c416afb3f026a3c8bb969904ec96986998d690b0d3968f8c50e688b9111686021f668273a5d679b211f6722ad006608c413
  | 7, 3 => 0xffbdcac9ff33d146fa359d84fa1398e4f7d668baf3898ba0f1dccc71efb5a3deec4ae460ec31def3ea5d0618e7311744e260d469e173acfedf1b03fdde7c5035dde38353dd44ebefdb152e11dae80bf1dae5b725d5f72ec6d50030ebd423db70d358ca24d24ac501cdef810bcdc8ba32cd52d7cdca94fea2c7abb727c73f73a1c2d474bfc11b76cfc08ae272bf8bfaeebec1ae41bd2cc624bb5f66ffbab4727ab8db3bf4b7d2f7b7b5e0fc76b3954d11b32747c9b3034916b19e29acb1838f47af359018aba7945faa6baa8ba95c4675a9536d8da8aceb64a888922b
  | 8, 0 => 0xfe971ab2f92dd199ee12c54de5f2c308c0a94172ba47a138b749d50ab40748eea0e187959990e4099437159c8ff96af669904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303d084ce7358f846f19570811
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x820b20a600414140e300
  | 5, 0 => 0xa6a98829800000002840400828824018532105300c2a2a6018065105204c001c8280460105038413008c8aa6018000094104808000000000200000000030001c2090003816414c00000000000200059052000000001080c1455300c02908298260141501053006020a6098063141414c020a0501c600d9501053000020a20900000000384060a6419260105254c0300000000308080000008404000b20a4000000000001
  | 5, 1 => 0x10505008c00008288240000000000030102c8298010416414c0000000000020041441200
  | 6, 0 => 0x18000a214800008081c4040000000004000000000000000000008008a98040000000000050020a0510000000000014000b20a40000414c1200000aa40100000000000000040900400000000210100004091010000000000c0082804400004140e200000000000180000000008000000000a00000061010000000002800c8414800006a90040000000000050020a071000014c20480000000000060000000001
  | 6, 1 => 0x28000000001000000822000000000005000000308080000000004004a98040400531012020022a6010000041404808000011820a000000000500014011010000000001800000000000041402200000000000300105104800000500440400000000020020a071000004103880800000000080035480200002984090000000000014000000000a000000000100000000028000000001400010144000000000004
  | 6, 2 => 0x202011010000000001000000000060041402200000000000100115300808000000000200540c120200182601010010510480000000000020000002100000000508080000000010000000000a00000000050020a071000000000001400a620a4000000000004001826010100000000010008288240000104022000000000000800553008080000000008000590520000000010800000000001400000142020001802200
  | 6, 3 => 0x10808000000000400000000000053505200000000000100016414800000000000a000000000500000000010000000000c00829004000000000006001826010000041204808000000000c000280e200000000000080000000000000301c40000104022020000000000800000000000060814404000000000100000000028000000001400828044000000000003002a0609010000000000000641924000000885200
  | 6, 4 => 0x30808000000001000050244040000000003000000000280000000004008281c400000281220200000000020010510480000000000020005905200000000000300105008800000001420200000000030020a6490000105008800000b20a4000005905200000000000080000000004000501c400004544120200000000028000e304808000101c400000000210100000000028001610480800a4a0a40000320c9200
  | 6, 5 => 0x10808000000000000a0a0a40000018022000020a011000000600880000828824000000002100000000000080000008404008621a4040000000005000000000080055300800000702440400000000000020a2090000000000014000b20a400004310d2020000407100000000000040007082400000000a1020001c011000000e0288000082804400005150c202000000000200006008800000518a40000154c0200
  | 6, 6 => 0x1040a202000000108080041028808000300440000505052000000000000800000000040000000000000000000400000000000000000000400a020a400000000a10200000000000004120480800000000020000000007
  | 7, 0 => 0x104408000000000c000004110000000408810000000840000001802000000002101000008088100000000008000020a20000000c5100000000508000000048408000001420200000000060000003080000000000180000004204000008110200000600810000003840000000000020000000000000002088100000000014000008220000000000040000068081000000000140000024204000000e100
  | 7, 1 => 0x50800000000000000000242040000006100000000000080000008408000021a2040000000005000000508000000000008000000c200000000e102000000708100000008408000000c2000000006101000000508100000038400000020a200000010510000000010810000000000000000042000000002100000000000080000000000000000420000000021000000000000000000000140000000002000000e100
  | 7, 2 => 0x7080000000000040000024204000010110200000848810000002840000000000020000000005000000708000000038400000000420000000061000000000002800000084080000200204000010d10200000000028000000000c00000042000000000006000000000000000038408000000000200000000050000009081000000000100000004200000000a102000000708000000414400000000000600000c5100
  | 7, 3 => 0x6408000000008404000001c2000000000005000000000300000000004000000000c000000000200000000028000010440800000142040000000005000000000080000000008000000c2000000105100000006088000000038408000000c202000000a102000000000100000028408000000000a0000000004000000000180000204400000000000a0000002101000000000300000008400000001c20400000c8100
  | 7, 4 => 0x828800000000000400000142020000000005000000108000000048408000000000a000000000100000000020000000000c0000000002000000a100000000000080000008400000018220000000c51000000001080000000000000000082204000000000100000808810000000000000000000000000000006000000308080000000014000020a200000008010000000828800000000840800000042000000000004
  | 7, 5 => 0x4288000000048408000000000200000411020000000002800000384000000102204000000000300000050810000000840800002182040000002102000000000080000000014000000000c00000021000000064881000000484080000082204000004110000000000020000000840000000242040000002100000000708000000104408000001c2000000000002000000108100000000014000020a2000000000006
  | 7, 6 => 0x6488000000008408000019020000000021000000000003000000184000000000004000000610000000000028000000840800000000020000000002000002088000000000014000020a200000000a10000000010810000002840800000000020000006100000000000080000000004000010020000000061000000005081000000184000000014204000000210000000000008000003840000002022040000085100
  | 7, 7 => 0x41440000000000000000000001000000000080000000004000008220400000c910000000000000000032440000000822040000002100000000000100000000004000021820400000000010000000000800004144000000082200000010510000000208810000041440000000000060000000004
  | 8, 0 => 0x8000000000000000000020000000001000000000000000000000000000000000000000010000000000000000000000000000001000000000080000000000000000000000000000000000000001000000000080000000000000000000000000000000000000000400000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 7 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 77 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 77 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_64 : ∀ i, 64 ≤ i → i < 77 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 64 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 77 → Z 7 i = true := (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000cccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_93

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff000000ff000000ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_103

namespace S_123
def pairsG : List (Nat × Nat) := [(9, 1), (17, 1), (33, 1), (11, 3), (19, 3), (35, 3), (9, 8), (11, 10), (74, 10), (17, 16), (19, 18), (82, 18), (25, 24), (56, 24), (88, 24), (27, 26), (58, 26), (90, 26), (33, 32), (35, 34), (98, 34), (41, 40), (56, 40), (43, 42), (58, 42), (106, 42), (49, 48), (56, 48), (51, 50), (58, 50), (114, 50), (73, 65), (81, 65), (97, 65), (74, 66), (82, 66), (98, 66), (75, 67), (83, 67), (99, 67), (73, 72), (74, 72), (88, 72), (81, 80), (82, 80), (88, 80), (97, 96), (98, 96), (105, 104), (106, 104), (120, 104), (113, 112), (114, 112), (120, 112)]
def r1sG : List Nat := [9, 17, 33, 11, 19, 35, 9, 11, 74, 17, 19, 82, 25, 56, 88, 27, 58, 90, 33, 35, 98, 41, 56, 43, 58, 106, 49, 56, 51, 58, 114, 73, 81, 97, 74, 82, 98, 75, 83, 99, 73, 74, 88, 81, 82, 88, 97, 98, 105, 106, 120, 113, 114, 120]
def r2sG : List Nat := [1, 1, 1, 3, 3, 3, 8, 10, 10, 16, 18, 18, 24, 24, 24, 26, 26, 26, 32, 34, 34, 40, 40, 42, 42, 42, 48, 48, 50, 50, 50, 65, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 72, 80, 80, 80, 96, 96, 104, 104, 104, 112, 112, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 3
  | 5 => 7
  | 6 => 22
  | 7 => 47
  | 8 => 9
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0690b3256e7059628a9d228
  | 5, 0 => 0xfaaaa2f7dffbdb95c1e4ec5ebba12cf087788a1a3f37c3242a80a0b7
  | 6, 0 => 0xf317a14ae5f04f04a3f0aaae9f5a30de9d2a72be9648f17d94a3b66874b9908b7393671169959bae5ca572a63b5868403b0eb103392392e2391e882c246c707520b3a4501ecacc891a6fe4e2151f7c2f120194a70e11997c
  | 7, 0 => 0xfd50be05e369d59be237fda9dcced7c4ce4fc308ccdeb539c48117bebde62b99ae29c769a816d6f7a108f4449edcd3239ab7efac980b84319691d7889060c6da8e89078f83cfc13f81d68e2379d1f5dc79b4b5e671f115866ffe11716f0a91e257ce4385513237be4be729fa435caf9d38de045d37abcd053500f0fa316df3dd2cf6ead2279b113025ad09a32312cad41f5895b5159fdd6e1591b07a12e3eec30fe501130b5cbab70652e92804f9368d03b933c80353fb780336bb82
  | 8, 0 => 0xd717d1f4b313b80c569c0c2d41e4e9c031d42deb2a4cf9df1a1e1dce0d8d18330d6fd83d
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f000000000000f0f0f0f000000000f0f0f0ff000f000f000f000f000f000f000f000000f0f00000f0f00000f0f00000f0ff0f0f0f000000000f0f0f0f00000000f0f0f000f0f0f000f0f0f000f0f0f00f0000000f0000000f0000000f000000f0e0e0e0f0e0e0e0a0a0a0a0a0a0a0a
  | 0, 1 => 0xf00000f0f00000f0f00000f0f00000fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f0f00000f0f00000f0f00000f0f00f0f0f0f0f0f0f0f0000000000000000f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000ff0c0c0c0f0c0c0c0000000000000000
  | 0, 2 => 0xc0c0c0c0c0c0c0c0c0f0c0f0c0f0c0ff000f0f0f000f0f0f000f0f0f000f0f0000f0000000f0000000f0000000f00f0f0f0f00000f000f0f0f0f00000f00f000f0f000000000f000f0f000000000000000000000000f0f0f0f0f0f0f0fc0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f00f0f0f000f0f0f000f0f0f000f0f0f
  | 0, 3 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f0f00000f0f0f0f0f0f0000f0f00000f0f00000f0f0000000000000030303000303030003030300030303f0f0f0f000f00000f0f0f0f000f0000f0f0f0f0f0f0f000f0f0f0f0f0f0f00000000f0000000f0000000f0000000f
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f000000f0000000f0000000f0000000f0000f0f0f0f0f0f0f0f0f0f00000f0f000000000000000000000000f0f00000f0ff0f0f0f000f000f0f0f0f0f000f000ff000f000f000f000f0000000f000000f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f00000f0f00000f0f
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f00f0f0f0f0f0000000f0f0f0f0f000000f0f0f0f0f0f0f0f0f0000000f0000000000000000f000f00000000000f000ff0f00000f0000000f0f00000f000000000000000000000000000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c500640c500440c20404
  | 5, 0, 0 => 0x33ce28c50ce28d31431cb14050c7141014308128851c528621431ca2485
  | 6, 0, 0 => 0x8138a18c60c138a60c64831cb14a60cb14a10c60c715728c60c22c128c60d638a54c648538a106650714e28c648338a24460c72c528864c538a10c60c7141288648308138a60c715128c60c238a40c6
  | 6, 0, 1 => 0x1cb14a18c675c14e28c638a24418c60c714a6cc668738a24c664304e28c6
  | 7, 0, 0 => 0xc714e2a431e30c738a24c71c504e28631c31c588e28c77c31c138a31e10c538a10c70c738a24431c31c538a80c70c704e28931c714e28918c77c31ce28931c308704e28c76431c538a31c31d614e28c708714e28631c778538a18c7
  | 7, 0, 1 => 0x4831c538a25c31dc14e28c748308714e29c314e2a010c70c214e28431c378538a10c77611c538a31c358538a10c79c31c538a31c31c538a98c749d0c714e29e30c714e28c70120c538a11831ce28998c700738a246318394538a10c7
  | 7, 0, 2 => 0xc72c528c60c714e29831c3b4714e28c7b031c538a31c31cb14128c70121c538a19831c5ace28c70c714e2aa31c00ce28910c64831c504e29c31c538a40c700308138a31831e914e28c70c714e2a831df0c538a10c7
  | 8, 0, 0 => 0x4831c538a68431c538a31c01c538a18c60031ce28931831c504e28c77c31c538a31c31c538a24c70c21c538a31c31de14e28c7
  | 9, 0, 0 => 0xc714e28c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 46
  | 9 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f125f50ff84803f6d8002dfdb9c9c92af8fc7243c3b682bc01edff0249fff48093f3f6dffe3ffdb909000a50fc003fffffd6bedfff
  | 0, 1 => 0x939248a57fc091292fc739b8db86c6db75a803f6ffffffc2124900dadbf1ef6ff6e0949e394ac96ff63636d507038db6b6fc42124900
  | 0, 2 => 0x4a4bf1de7e3efa7e7b6abfff1ed0c0c920a800727fc3b6fffd21ed9f0248aff48090000003dedb6ff4a4bf1ce6e7fedbdbffd6bc0fff
  | 0, 3 => 0xff9edbffffc7b7fffffebf3f9c9fff36dfffff8dbc3c497d43680025240e1090091ffd8db7ffd2e36fffffffffffffc0c092001c0024
  | 0, 4 => 0xfffffffffffcd98184954000e12fffffffd4ffc480000000ac00edff636dfff4b8da72724ab43f100fffffffffda493fffffc2be49ed
  | 0, 5 => 0xffffffffcfff6ffe4927ffff024ffffffad4fe4000184900000e12f09001f50fc00000000000096db
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe0e001f00ff80003fff8003ffff1c1c000f8fc7007c7ff83fc01ffff0001fff00003f3f007fe3ffc0000000000fc000000ff8000003f
  | 0, 1 => 0x303fe007fc0fc000fc739b8db8fcfc01ff803f03fffff800000000003f1ce6ff6e0000e38000003fe3e3fff07038fc000fc00000000
  | 0, 2 => 0x3f1fe7e3efc7c7ff83fff1ff1c1c000f800703fc7007ffc01c01f00000ff00000000007fffffff0003f1ce6fffffffffffffc0fff
  | 0, 3 => 0xff1c01ffffc703fffff83e3f1c0ffe001fffff803838007c000000fffc0e3190091fff8007ffc0e00fffc01ffffff000c0ff801c003f
  | 0, 4 => 0xfffffffffff803838007c000e00fffffff00ff8000000003fc01ffffe3fffff038fc707000003f000fffffffff00003fffff83fc01ff
  | 0, 5 => 0xffffffff8fff03fc0007ffff000fffffe000fc000038ff80000e3fe00001f00fc000000000003ffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 46 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 46 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 46 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 46 then wireAt i else 0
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
  | 5 => 1
  | 6 => 68
  | 7 => 181
  | 8 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xef02b8de
  | 6, 0 => 0xd81bcf7ed717d1f4cb01783fc9de599abe58567ebbb483f9b0f78795ae4bcb92a6a634f1a422139ca11dee0b9c129291979b7169963a03e9934730a49154eb2590b72b728c29bfa68ae8f7fd87571fc283f4a956833e2464822bf443816a372c7b037f6074158b50729ffd556d769db66d74d1d6697eb2c267ea0b1b6353090f61bf662260d528e8603460735e27dd905e1dbdaf58bf7b49569c0c2d54837ddb4970dfdf45fa763241e4e9c02928a8c22889c875286aff8f2522201a235fa4151ee32b8f1ea41a541e3e87d91c44a2a41c055b221a39310e1a286edb1627f1631471865513d2a60813554fed0a2c092207d2e5890524920f02a7ba0a01071bb5
  | 6, 1 => 0xea5dfd7ce9b6660fe63b9e32dfde220e
  | 7, 0 => 0x3977a1dc392970363817ed5937390c4436f5cea434ce2f2834829474344d27063361c57d32c2e5302fbdc9b62fac95dc2f03d23d2ca8ecb52ba53df42a64c9092a4789132a140a4b29566118291c484a26730b3524724dc923443372229b70a420170cbb2013dd241ff75add1d0f26af1cce6d5a1b1cd72c1b1242191b06a7491ac3ec721a1e1dce195b76f81937359f174e6197171d809f15e7169a155ce7de146191f414501b7e13f04d2b12d358fd11d9147d0d7a327e0cdcbfac0cda5de80cc883210bc379b30a154df508d58d9a0858044206b4283b06a81523065b1fac04c3c981043839540410101903691b93028facb1012ff42d00c7368e00690d46
  | 7, 1 => 0x99f6b1b598fdd2c6981becd79662dc61965ec54895a11c15925793368f89111b8e2dc6118d32493d881bbd8988071dbe87ff24d78638627485dcdae683944a528065dcba7e1df2267d25e6bd77afba717789edf873d4d71f7373bd0372ecf2cc725ec2797257cebc718140076edd27e56ec29a046e28f4d16d8a14846a4add8f63f7cd6663e3779e6158986e60d528e85ebc9a965e5e55825cd79dab597afee255d9716d50ae45ee50a43cf64fcdd1c44ed43b7f4eabdec14b27b88f49fe200c4724aab54585555345634a5d44beabab44af196a4293be1841600f2241374d9e41224f00407147b03fdb71ed3efebc5d3ed2bc743bf723813ab14e073a7deab8
  | 7, 2 => 0xf99db6f8f7aafa6df6ed513af64a63d7f4b6c0eaf3ef82caf184d398f11f3858f01a7c3cecc0d984ecb0e873eaff1a92eabab195ea063cdae6f22dbbde9453bad969283bd6553734d5b35875d5a42fe4d2034e1fd12a0bb5cfeb68e2ccd822a0c4dd5b2fc3f8c224c1dbd4e9bce3cb19bc2621e6bbfa8f1fbbe62fe1b8be47cbb7d64162b7ce58d8b71ac66cb6fb7880b6970836b3997487b1f9aa30ae84dfb4adf49517ab49775aa99fd440a8da9b51a651f3fda63bc41aa33532b4a315cef4a2b93b3b9f65c49e9d8aec769b8e07e09a3a991f
  | 8, 0 => 0xce6c705ec71ce7d4acf257f6a097e2039c90aff18dcd670d7dacd9be7d4e94aa60d528e860128e285f6186d85ae762a94e9cd5044b992bdd43628cf1418bafcc3f074be339f6e671344d27062748436a254b5ed423b408a92020335517019fdc11d9147d05e26ce301e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x188344c9300
  | 6, 0 => 0x108429008000000000400090144020021085200000000000180012018804000301c402000180e20100000000018000002840c000900c402000280e2000000007081800d10288000000000000000000e102000a207100001510288000068814400000000000200000070810000603880400a0908402000000e10200014031000000001840c000001420600018512000002405100800842148000009014400000000a102
  | 6, 1 => 0x180012028804000500c402005440620000000030818008421480400000000000000000000000000000180000000000000b1a240000000121020029068900000000484080000000006000480e20100014031008001203880000a8814400000280e201000000708180006244800000501c4000021085201001a26490000000000008000500c402000480e20100014031000000000000400000000000021085201
  | 6, 2 => 0x1203880400a09084020050484201
  | 7, 0 => 0x288808000001840400001a2200000000a101000000308000000028404000001c200000000610300000420808000000000800001922020000012100000000708080000000008000001420200000c51010000007081800000384040000122200000000a1000000003080800000484040000014202000000610100000030800000034440000000242020000085100000000308000000018400000001420000000c9101
  | 7, 1 => 0x100000038404000010820000000511000000003080800000384000000000000000001210100000050800000000000c000001c200000000a1020000048880000000184040000000000000008510100000288808000003840c00000000060000000000000000308080000018404000000000600000061010000003080000000000080000000004000000e10100000000010000001840c000001c2020000006100
  | 7, 2 => 0x508100000000000000000c2020000000001000000308080000028408000000000400000000030000007080800000384000000024200000000a1000000007080000002104040000024202000000000100000628808000000000c00000000020000000003000000908080000038400000001c20200000c91000000003080800000184000000000004000000000300000090810000001840000000142020000000003
  | 7, 3 => 0x90800000000000400001082000000012100000000708080000344404000001c200000000a103000000000180000244404000002420400000911000000000000800000384040000000004000000e10100000030800000003840800000000000000012101000006888080000214400000001c202000000a101000006888000000000008000000c2020000006101000000000180000028400000002420000000c5100
  | 7, 4 => 0x908000000344404000010a2000000000002000000908080000048404000001c20000000d11000000000000800000384040000024200000000000000000090808000000000800000000060000000002000000000100000000000000002420400000000020000048880800000284080000000004000000a1030000005080000003444040000192202000000e101000006488080000048404000002420200000c9100
  | 7, 5 => 0x851010000007080000003444000000108202000008410100000090808000000000c0000108200000008510100000000000000000000400001a22000000000003000000000100000018404000000c202000000610000000090808000012440400000242000000085101
  | 8, 0 => 0x400000000000000000001000000000080000000000000000000200000000010000000001000000000040000000002000000000000000000000000000000800000000020000000001000000000080000000000000000000000000000030000000000800000000040000000000000000000000000000018000000000800000000020000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 8 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 8 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 7 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 47 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 47 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 9 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 2), (6, 4), (14, 10), (74, 10), (14, 12), (28, 12), (22, 18), (82, 18), (22, 20), (28, 20), (28, 24), (56, 24), (88, 24), (30, 26), (58, 26), (90, 26), (38, 34), (98, 34), (38, 36), (56, 40), (46, 42), (58, 42), (106, 42), (46, 44), (60, 44), (56, 48), (54, 50), (58, 50), (114, 50), (54, 52), (60, 52), (70, 66), (74, 66), (82, 66), (98, 66), (70, 68), (74, 72), (88, 72), (78, 76), (92, 76), (82, 80), (88, 80), (86, 84), (92, 84), (98, 96), (102, 100), (106, 104), (120, 104), (110, 108), (124, 108), (114, 112), (120, 112), (118, 116), (124, 116)]
def r1sG : List Nat := [6, 6, 14, 74, 14, 28, 22, 82, 22, 28, 28, 56, 88, 30, 58, 90, 38, 98, 38, 56, 46, 58, 106, 46, 60, 56, 54, 58, 114, 54, 60, 70, 74, 82, 98, 70, 74, 88, 78, 92, 82, 88, 86, 92, 98, 102, 106, 120, 110, 124, 114, 120, 118, 124]
def r2sG : List Nat := [2, 4, 10, 10, 12, 12, 18, 18, 20, 20, 24, 24, 24, 26, 26, 26, 34, 34, 36, 40, 42, 42, 42, 44, 44, 48, 50, 50, 50, 52, 52, 66, 66, 66, 66, 68, 72, 72, 76, 76, 80, 80, 84, 84, 96, 100, 104, 104, 108, 108, 112, 112, 116, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [121420571083266]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 116
  | 7 => 152
  | 8 => 18
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbd08a248
  | 5, 0 => 0xe343e180dfa261e0a0ddb29994868f4b66e754f15d9fc8cc3a08910c27c04b852532c48c1113a1d9
  | 6, 0 => 0x636c6e1d5f3167bf5e46d3195ca4d8dc59b8dd7c58fe1c3058d60c0555d34060507eb97a4bf3050a4bdd0db04a8ccbe649eea0064645a58a431e97c842eed253413b56513ea82b8c38fcd82b382652e537ccce3735ee504d35d9f8ad35c22b933132e9b730b41c5a30ae39102fa9f45e2e45a85b2befbad92ada863a28976d0b254e495d22ff33e12281baeb21b4982c1eeabfc31d2c59ea1c0b1922193a235b184f1bc117bcb8091557126313fb6f3112a31740127a0ff211d946521098bae00ef82a920e5d0b3a0c314cc80c0335310bea9c0f0aff89330a2d34da09a551b2095fa7c507bf443f07134d8d06d8859f06650df205e36e0f0143df5f00acebb5
  | 6, 1 => 0xec37419de90c0443e1d20fc0db48e058da88d8b8d650e2aed5010f32d3f28bc5d2f2f7e6d0ca4917cddcf9bac3492693bc792aeaba74b951b914ba90b853d2d5b09cf43ab03de2a0ab2e4f6baa6b872ca707a062a63a6412a3d1d35d9ffb16db9d806c329a948b7593d37cc3930bae5592c008f591df22f491dad5e39187228b8eca77a08afa062289d3949f898d27b5875265288624e5e283bf4b8b839dc3bc7f7a085d7f1565c87aa3b8d07750d66b724c759f6fec0a176f7eb5d26b3ce7b56a7bee3768fea022674c9f2064a801fd
  | 7, 0 => 0x556cd20e52cdd7225204903b51b0da78516064bb4d692e1b4c5a6c824b11270d4b0e70d64acd833e4a7dafd04a1c7718499a879c46765029457bc461454d151e4060cd443e37d6be3d9a91213aed81a6365b989033591ca031446ced311f799e3106a70b2fff5b602fdafe4d2c68313729d2ccb627a045e1233de51b2324558d228edf1321f19976215748bd20c8c5ab20b6c2f520b372791e24986e1df50c931d3d21e41be848351aaed19617bcb809155e1731154595cc144e9074117af30d0f20d1730e6b5a600c40ff8009ec042b09c265dc089617100794ed70071d21b105e3d82c053ecf9704f2e5a004366f070316f38a027dc1cd01f00109019c8785
  | 7, 1 => 0xba95a499b880a235b61921c9adb1ba19ad2d25c6abe7c392a89a8e76a6cd1ff1a4d84378a4920aa0a3f7ddfe9ef6676a9df742b698ad6a46981b0a15977dc47896e8fc5294d0b4fd935abf1a935478609295e2a29111c02f8fc700288ec3cc988cf196cb874aa1a184c724e884b9a48084aa8c6a834d6fbf811887657ef6c07f7e13d8c27d04729b7b2117a27b06fc3478e2848e78007b5c7647cbd074f6c620739fe49173433617721a0e6b72174bb97149e7d56f414a886d735e8e6bc288946acea11269b22ce7691225c66907988e690404ca689436d1656f8fba653fcf4565188329646b093c635564576100550860c21638604f3aa15d398ce35d33b327
  | 7, 2 => 0xfdf176e9f9b51f86f50bcaa8f377d9c8ee430c80eb742a06e90c0443e2a8999be2581fd4e0379701df5cf050dafbbabcd53f521ed3f9a18bd3d7c4ecd2f2f7e6d27d958acb5bca6fc6446f98c397601dc2ec6b33c0eb7501be0e64f5bdc06d85
  | 8, 0 => 0xef1d8f74d37497c9ce5d6c26c4b9451aa6db65159ea5623e77c76deb6b3ea21163fab46e635d6ed160b05f564900c2cb3b20f4e134e3af232faee1db2cdfff61183a16db112cbf77
  | 9, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaa00aaaaaaaa0000000154000155540001555400015554000156828282828282828282828282828282855555555555555550000000000000000aaaaaaaa00000000aaaaaaaa0000000154000001540000015400000154000002aaaaaaaaaaaaaa8282828282828282844444444444444444444444444444444
  | 0, 1 => 0x2288228822882288228822882288228955540001555400000001555400015556aaa80002aaa80002aaa80002aaa8000550055005500550055005500550055008888888888888888222222222222222355555554000000015401540000000002aaa80002aaa80002a8000002a80000055005500550055000000000000000000
  | 0, 2 => 0xaaaaaaaa00000000aaaa00000000000154015401540154015400000154000002aa222222aa222222aa222222aa222225544000055440000554400005544000000aaaa0000aaaa0000aaaa0000aaaa0155555541555555414141414141414142aaaaaaaaaaaaa80000000000000000044441111444411114444111144441111
  | 0, 3 => 0xaaaaaaaa00000000aaaaaaab551155115511551000000000000000000000000000000002aaaaaaaaaaaaaaad555555555555555555500005555000000aa00aa00aa00aa00aa00aa00aa00ab555400015554000000000000000000008888888888888888888888888888888d5555555555555555500550055005500
  | 0, 4 => 0xaa880000aa880000aa880000aa8955540001555400015554015555540156aaaaa802aaaaa802aaa80002aaa8000000000005555555500000000550055008800880088008800880088008800880000440044004400440044004400440046aaaaaaaaa802a802aaaaaaa8000000000005555000055550000555500005555
  | 0, 5 => 0xaa00aa00aa008800aa00aa00aa008801540110015401100154011001540110000000282800002828282828282828282d5445500554455005544550055445500000000000000000000aa00aa00aa00ab55555554000154015555555400015402aaaa2222aaaa2222aaaa2222aaaa22211115555111155551111555511115555
  | 0, 6 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaa00015554000155540000000000000002a802a802a802a802a8022002a80220000000000000000005555444455554444aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a000000000015401540000000155555556aa82aa82aa82aa8282828282828282855555555555555555500000055000000
  | 0, 7 => 0x88008800880088008800880088008954444445544444455444444554444446aaaaaaaaaa82aa82aaaaaaaa828282844440000444400004444000044440000aaaa8888aaaa8888000000000000000155555401555554015555540155555402aa22aa22aa22aa22aa22aa22aa22aa255445544000000005544554400000000
  | 0, 8 => 0x88888800888888008888880088888941454145414541454145414541454146aaa802a800000002aaa802a80000000000000005544554400000000554455440000aaaa0000aaaa0000aa000000aa0155555555555555551111111111111112222222222222222000000000000000044554455445544554455445544554455
  | 0, 9 => 0xaa000000aa000000aa000000aa00015554000155540155555401555556222220022222200222222002222220055555555001100115555555500110011aaaaaaaaaa00aa00aaaaaaaaaa00aa0154015401540154015401540000000002aaaaaaa802a80002aaaaaaa802a800000000000000000001111111111111111
  | 0, 10 => 0xaaaa888800000000aaaa888800000001540110015401100154000001540000028a8a8a8a8a8a8a8a828282828282828550055555500555555005555550055550000aa000000aa000000aa000000aa0155555401555554000000000000000002aaa8008aaaa8008aaaa8008aaaa800880555555005555550055555500555555
  | 0, 11 => 0xaa22aa22aa22aa22aa22aa22aa22aa2244004400440044004400440044004402aa22222000000002aa222220000000055550000555500005555000055000000aaaaaaaaaaaaaaaa000022220000222355555554000000015555555401540156aaaaaaaaaaaaa802aaaaaaaaaaaaa8055444444554444440000000000000000
  | 0, 12 => 0x888888888888888888888888000000015555555400015555555555540001555402a8000002a8000002a8000002a800000111111001111110011111100111111aaaaaaaaaaaaaaaa222222222222222244444444444444440000000000000002aaaaaaa88888888aaaaaaaa8000000000115555001155550011555500115555
  | 0, 13 => 0x888800008888000088880000888955555555111111115555555511111112aa22aa22aa22aa22a802a802a802a8055555555555500005555555555550000aaaaaaaaaaaaaaaaaaaaaaaa00000001555555555555555510011001100110000000000002a802a80000000002a802ad5555555555555550055005500550055
  | 0, 14 => 0xaa00aa00aa00aa00880088008800880155555555555555555555555554015402aaaaaaaaaaaaaaaaaaaaa802aaaaa8000000000000000005555000055550000aaaaaaaaaaaaaaaaaaaa8888aaaa888844440000444400004444000044440002aaaaaa22aaaaaa22aaaaaa22aaaaaa244444444444444444400440044004400
  | 0, 15 => 0xaaaaaaaa22222222aaaaaaaa2222222355555555100110015555555510011002aaaa2222aaaa222222222222222222255555555555544445555555555554444aaaa2222aaaa2222aaaa2222aaaa222355555555540000015555555554000002aaaaa802aaaaa802a802a802a802a8055550000555500005555000000000000
  | 1, 0 => 0x8888888888888889555555551111111155555554000000000000000088888888000000008888888c4444444444400004444444444440000000000000000000000000000aaaaaaaa00004444000044440000444400004446aaaaaaa802a802aaaaaaaaa802a802ad5555555555555555555555544444444
  | 1, 1 => 0x110000001100000011000000110000002a802a802a8000002a802a802a80000055550000444400005555000044440000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0x30500130450302120004503020500115030c0510045030d050f045030c05000e5030d0c050b50a0905000850702050004503060500045
  | 6, 0, 0 => 0x3290c0528046030c05002704603260c050004603250205000460d0c0500240460d1705001b046030d052322046210d0c05190461d0305001b2060d0c05001f1e61d030c0905006031c05001b1a6030d18051908603180905000860d171605000460315140c05046
  | 6, 0, 1 => 0x210c050020046030d0c33190460d0c0500320460d0c31001f046030d0231000461d030d150c056030d3005000860329140c05046030d2f0500046030d2e0500046030d0c002d046032c020500046031405001b046030d05002b0862a0d0c05000460c0519201f046
  | 6, 0, 2 => 0x3150c053c046030c330020046030d3e0c0504605001b201f046031c0d0c330063d0d0c31000460c0905001f04603290c053c3b6210d05001b0461c170c05001a6033a02051904603390523200460d380c0519046030c050037366030d35050004603340d0c05006
  | 6, 0, 3 => 0x30d0c05191e6030d0c0547046030d0c460004603292e053c046450d05001b0461d0d170c050060d0c0500440460d3805001b046030c0500430460d150c051f0461d030d2e05006030d33001b046380c050020046033a1502050460d0c05421f416030d05403f046
  | 6, 0, 4 => 0x38140c05000461d0c0500201f6033a0500500461c0c05001f1a60d0c0a0519046030c0500201e60d2e05001f046030205004f046030c05004e046032e05003c046030205004d0464c0d0c05000461d0d0c05191f64b0d4a0500046490d05001b046030d0c0548416
  | 6, 0, 5 => 0xd0a05001b0461d033a02050061d0d380c050065a0d0c05000465903020500046030d150c055860305191b20046570d0c05003b6030d560500046030d0c55190460354050053046030c0905190460302050004526030d05001b1e603510c05000461d030d3905236
  | 6, 0, 6 => 0x610d0c0519046030d2e05190463a0205001f046030c050060046030c090500046030d5f055e0460d155d0c0504603150c052004603140c05001e6030c054220416030905001b0460d3905231f046035c0c05000460d39380523046210d020500046030d0c05005b6
  | 6, 0, 7 => 0x30d0c0564046030d150c050461d030c0519206030d0c0563626
  | 7, 0, 0 => 0x6b030c050020047030d0c05006a047030d0c050069047030c050020044170d0c0205001f047030d0500681b047001d030d0c05196030c05001b20047030d0c050067047030d2c0c050004703290d390c0504766030d0c0500047030d0c0500650471d030d0c05420070d180c05001f0470d0c05001f041a7
  | 7, 0, 1 => 0x31c0d0c0519047033a0d0c05190470d0c05003c1f047030d0c05006304700031c0c05001a603540c050020047030d0c0500720476c030c02050004703710d0c0500047030d0c050070047030d0c05006f04700030d2e05000466e030c050020047030d6d0c0500047030d0c0500370471d6c030d0c05007
  | 7, 0, 2 => 0x31c0d160500047031c0c050020047033a0c050020047030c05001920047000d0c05191f046030d5f0c05000470d0c0542001f047030d740c050004729570d0c0500047030d0c05195e0470339140c050004703730d0c0500047030d0c0519040871d0d0c05001f047001d030c0500206030d0c160500047
  | 7, 0, 3 => 0x30d390523046030d0c050048047000c0500201f046030d0c050077047030d05001b0408703290d0c05190471d030d390c0500700210d0c05000460d180c0a050004776030d0c050004703750d0c0500047031c0d05001b047030d0c2e0500047030d540c0500047030c050020040871d030d0c0500237
  | 7, 0, 4 => 0x3290d0c05003b7030d0c05002b04703290c050020047037b0d0c05190471d6b030d0c05007030d0c05004f047030d0c0205190471d030d740c05007030d0540001b04700030d0c33000467a030d0c05000471d030d0c05001b7030d0c05004d047030d790c05000474b030d0c0519047030d780c0500047
  | 7, 0, 5 => 0x30d05001b3f047030d0c053c190470d390c05001f047030d150c02050474b030c0500200477c030d0c0500047030d150c050004703290d05001b047030d0c050028047030d0c30050004700033a020500046031c0d0c05001a7030d020500230471d6e030d0c05007030d0c0542004174b6b0d0c0500047
  | 7, 0, 6 => 0x30d0c0519046271d030d0c050019781030d05001b04780030d0c05000470d0c05001f044177f030d0c05190470d0c05001b1f04759030d0c0500047030d0c054219047030d390c05230474b030d05001b0477e030d0c0500047030d0c057d000471d030d0c0519047030c02050020047030d0c054000047
  | 7, 0, 7 => 0x30d0c050085047030d0c050050047030d0c05008404700030c051920046030d0c050083047001d0d0c05001f6030c05420020047030d0c05008204700030d0c05001e6030d05003c1b047033a0c0205000471d030c05002004721030d0c0500047030c05003c200471d031c0d0c050071d033a0d0c05007
  | 7, 0, 8 => 0x30d0c89050004700030d0c0542416030d0c0563190471d030d0c0205007000305001b200466b030d0c0500417030c0500200436700030c0905000467f030d0c0500047030d020500040873a0d0c05001f0470d0c0500191f047030d880c0500047030d0c05008704786030d0c0500047030c05002053047
  | 7, 0, 9 => 0x30d0c05008a0476e030d0c05190471d030d0c05008776b030d0c0519047030d0c051904417030d0c05191b04700030d150c05046030d39050023047
  | 8, 0, 0 => 0x30d0c0542000471d030d0c0500047030d0c0205000474b030d0c0500047000d0c05001f046030d0c050004087031c0d0c0500047033a0d0c0500047030d0c050019047001d030d0c050066e030d0c05000476b030d0c0500047030d0c050004417030d0c05001b047030d390c0500047030d0c050023047
  | 8, 0, 1 => 0x30c05002004600030d0c0519046
  | 9, 0, 0 => 0x30d0c0500046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 60
  | 9 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffddffff6222abaaccb2ffe23ccb32396549ddffffff90429088ffc011fffd2002a8aa04b28fe20ffffffd75edffd5755fbcf7e1df
  | 0, 1 => 0xfafebbdc3c7f8fe8fa210959097fa3e89fca3ff82bcaf14bf8fe3c55d57f4d2a3aa3ff0045bfa4800fa3e896ca3fa82bcaf100409008
  | 0, 2 => 0xffc011fda92002bcaf14b68fe28ffffffffffffffe8fa27f28ffe055154cd3400773feffbf5d5b7ffffffdc410a4221405023c20e1c0
  | 0, 3 => 0x3fee0002dffffffff90429088000001bef5bddffffffff6affe850d43ad01c070fe8fa210009080aa2a810c207883fffffdbfafebc
  | 0, 4 => 0x5c176035c007fe8fa27f2dffe3ff3fcdfda3ffa000ffb8000b6bc05014423c380700000000000000ffebd5ffff60201705d80d7001f
  | 0, 5 => 0xaf2bc52fe3f8f2bcaf14bf8fe3c01405429a92023fcff37ff8fffc0000009014050fff0557fff481cfffffffffffffebfafdc3df1e3f
  | 0, 6 => 0xfffffe435e427c1705d80420008af2bc52fe3f8f0000006fbd6f77febfabd656dfdc0050a800027f7efbbe79756ddfffffffdb6afea8
  | 0, 7 => 0x50d43ad01c070ea8aa04b28fe20fffbf7fffffdfd405023c20e1c0fffffe410a4223fcff37ff8fffcffffffffffffffff0047fff4800
  | 0, 8 => 0x55d57ed35c077f32cc8e5952777fac011fcbd200000ffb8000b7ff05c17603480073fffffbcf7f1df55d57e410a02215755fbcf7e1df
  | 0, 9 => 0xc032001c000c1705da4d7015f55154cf3c38773ff0047fff4800ffebd5fffff8f2bcaf14bf8d808ffd419fffd27000000043080e20
  | 0, 10 => 0xffc011fffd2002bcaf14b68fe28eebba39654dddebfafdcbfffe3f05014403400073fcff310409088fa3e89fca3ff815755fb4d701df
  | 0, 11 => 0xaf2bc52fe3f8f2a8aa043081e20ffc011fffd2003e8fa27f28fea0fffffe410a4223ff0047fff4943ffffddfffffff3fffff90429088
  | 0, 12 => 0x55d57ef3df0223ff05dffff481f501408d00007000000000000000ffffff4d2a7aa2a8aa000001000ffea91fffd60001705d80d7001f
  | 0, 13 => 0x5c176035c007fff55fffffe9dfffffff6febfaf3fffa67fffffe0ffffffffff6223fffff98f2f09c00142a0000070ffffffb44791cb
  | 0, 14 => 0xaf2bc423c3c073ffffffffffebcffffffffebfff0000006f286f60fffffffffffffea8aa043081e20fffffffffffffd5755f98f2e09c
  | 0, 15 => 0xffea91fffd7883ff0557fffe81cfffffef3dfc77fffffffffffffffa3e89fca3ff83ffaa47ffffe20ff3fcd6fe3faf3e8fa27f28d880
  | 1, 0 => 0xb2d5855fff55fffffc888002a8000005881575063cf7e1c000000000009ddc0000000000000ffd43bfffd270fffffffffff9df
  | 1, 1 => 0x820e000af2a812fe3f883e85027f28e9c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffc1fffc00000300f8007fc03ccb32186100ccbfffff80000000ffc001fffc0000000000000fc00ffffe186100cc8000079c73e0cd
  | 0, 1 => 0xf03de762c73c7c0f0001ff003ff03c01f803ff003c0f001f8fc3c00001f8e307ccbff00001f80000f03c000003f0003c0f000000000
  | 0, 2 => 0xffc001f80000003c0f00000fc0000001e71cff334000001c00fcc0ff3fc1ffe00ff3feff861840332ffffc0000000003f0f81d8ce0f2
  | 0, 3 => 0x3ffe0003fffc3c0f780000000000001ffffffffffffffe00ffc0f0fc3ff81c0f0fc0f0000000000ffffe18e307ccbfffff81f8fc3c
  | 0, 4 => 0xf03de07ec00f7c0f007e07ffc3ff3fc1f803ff0000fff8000fc3c00000001c38033c3f0862040302ffc3c1fffc00003f0ff81ff003f
  | 0, 5 => 0xf000007e3f030000000070fc0c0340de79eff3343c0f01df8fcfc000001f81c0f0fff0f07fff003cf03c1ff9cfff37fffffe3ff1f3f
  | 0, 6 => 0xfffffe07fc00fc3f0ff800000000f03c001c3f030000007e73ffcdfcbf2186100cc800f0f8000ffffcfb3e186100ccbfffff8000fc00
  | 0, 7 => 0x1e700c0307ffff8638cff32fff3e1fffc0cc8000001c00e0c0f03c1e00000003fcff07ff8fffc0f03de77eff3f43c0001dfb0000
  | 0, 8 => 0x1e71cc0337f3fc863840332f0c001f81c0000000f78000fcfd0fc3fe07e000f3fffff9c73e0cd00001e00000003c3f0ffe77e3cf
  | 0, 9 => 0xc03e001c000c3f0ffffff03ff00000071c38333fff087fff0302ffc3c1fffff0f03c0f001f80000fffc01fffc0f0000000638c1f32
  | 0, 10 => 0xf00001f9cc0000000000000fc00ffffe186100cc83f0ff81fffc3f0f03c007e000f3fcff000000000f0fc21f813ff0bfffffffff03ff
  | 0, 11 => 0xffffe18ff3fcf83c0f001881c3000000071cc0003c0f007e00fc00fffffe063000cbff0007fff03c3ffffc1fffffff00000780000000
  | 0, 12 => 0x1e71cc0003ff0ffffff003ff03c01f8000f03ffff8638c0332ffffff8e307ccbffff800000000ffffe1fffc0003fffffe3ff033f
  | 0, 13 => 0x1e01cc0037ff007ffffe0cd0f03de07e3f0f3fff007fffffc0fffffffffc0003fffff8070e00c003c3e00000f0fffffffe0703c3
  | 0, 14 => 0xf03c001c38033ffffffffffc3cffffffffe3fff0000007e00ffc0fffffff9cfff37c0f0062001f00ff3fdfffeffff4000078070e00c
  | 0, 15 => 0xffffe1fffc7ccbff0007fffe00cf03c1e71cf8337fff07ffffffcdffffe1fe33ffcbff0007ffffc00ff3fc007e3f0f3c0f007e000000
  | 1, 0 => 0x71cf8337ff007ffff0000003fe000007cc8000001c73e0c00000000003fffc3f0f8018c0032fffc3ffffc0f0ffffffffffe0cd
  | 1, 1 => 0xe0000f000007e3f003c00007e00e0c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 139 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 139 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 139 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 139 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 112
  | 7 => 207
  | 8 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9000bd564e8707aa
  | 6, 0 => 0x704a210070415f0d6cee397c6becda786bb3fdb168cf1f106813a07e6748149966590ac362ae0dc6620f702960e4173f5c7d6edb5b2ea2d65a3114a359f86a0259d4972551a12e1a4f1a0bf44f17640c4daf03a84c79acf14b11270d4900c2cb46200108460bb4224312e19342b5ae7a3fdf94d03b4c772c36d4404635f8366f3515000134efd6d634c7e5da337424b83184b5be29bb16d02716621826d2877222d9e4471f84a25d1f3d53bf1cf0102f1c461be81bf5ac191b2b4ef9185a77c6176f4d42168319af14e06d241395184713155ec41136e0810f5b65070e9ae0000e3252b80c75d76c0a6925bb0700e3e803a29b1d0380fba4015640e5000d7aba
  | 6, 1 => 0xff8178f8f9b1629bf9582b28f44ef174ef1d8f74eb57ec3de27a647edcaaeecbdc150318db52008fd942acf8d83a38c8d5b316a2d37497c9ccb90bb6c6997f02c668f456c5a16f06bfa908e4bd99b54dbc91411db3452113b2c9d40babf1cd55a9f8775ba8fa9763a4d84378a07d576a9efad4c69e0857f0988b5ee39533eaae922112ff8c01260c8a3ba5cb895203158897312787ef4b9383d01b0d7f317cb47e019d36795e54e2791b433877c76deb7720d5ef76d878d776d79a8173971ad2
  | 7, 0 => 0x413970134078192a3f9008763c273cf53981a7e737dcc7a3355814d833c4c5c03238b51c31e01fd73153caf3314a07102e1981d22cdfff612cc3c1982bf13c5f2a5c44e626471cff25f3a37b25e37efb25aae48e24ddc689245dc335233f9c362090c5c7203af5be200c9c051f870d0c1eed19921ed68e981dd8b03c1d80d8731a88367119619ca718f7081b1859c27e1852fa801613203315acb303152c5aa3152bcc5214e06d2413cbf9610da9c9430bbde6650a54947909ff9d2609f82c6209615ee008f8bf850781c4910463a45a032d96ed02835bf00216094901e6be4e01d7e0c801c528e901a9e21f018c63050140702801402a800137bf310114de3f
  | 7, 1 => 0x8bea5e2689ed5c888941b4398870eb768669e8e28359bfd382e9100581867e84800dd8067ccd608e7abe0cf77a0f381a79efcf5c79b598c778b9c1ef780f72a277640bca7660c4f2765bac31752075a775164a4774da41bc736c9ba370b157ab7066f41c6fb17db66e4464dd6c2ad2486bf9df7469843de06800646466fc4dc364eceb3f64cb427863d7ceae63cf37826346f82262dbf2dc628b70e0626872086162ab4d60b05f565e122ada5bf019505bd7b8c25b4348605ab2b4865a127f7659cb3a3557d034a0559b88e354bdfc7154603c7553faf9e853a1b5eb5081da9d4e7d85284c7350274bf761d749224acd469d5fda45b12c4745ae64b343d15723
  | 7, 2 => 0xeb644cb6ea9b8b8ee9e002d0e7ee7c13e4ab3588e3d08fdfe1dc530ee07a1317dc54d87fdaf1a1ceda1359d9d9e19269d8c94defd854d1add66b36d5d53eae14caad8994ca4a2773c7c05d65c60e059fc4fce27dc4b9451ac25f119ec22b865ec194e057beae75cfbe389abebc21cbe0b7750becb6ecfe98b41e1c1eb341fe74b1c59d02b1b367f7ae5a0ed7ad65b4cfac2d4b6ea8b67a7ca830f0c1a7806d0fa6f0c377a4eaabe4a419e321a2c2467fa285c887a180fb5fa13169269f5ef7b89e07f5a89dceacd39c9a78319c6f45449ae903249a32b88499a1eb1097caafea96626dda954f75709364db3e925dfd6d91c0b7d091b0bc158f13a8558cf730ee
  | 7, 3 => 0xff058aa8fecddf3bfdfd1678fcc0b525fbd8c38bf91d3824f63bef3ff31c8e19f2142e80f0e2ae38f0744a7cf01d488eed4fc7daecd732c1ebf2c17b
  | 8, 0 => 0xffa47019caad8994c9dcc0d1afb03a389c1e89e19629d1cc91edaff88a8e20287d9312505f44859745cf79b544996c484343b6232ebb9d352788069917d70c3014e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x320a09086000035490200
  | 6, 0 => 0xa8409000000a008800000000000200000000000000000000000003204040042908400000000000100000000010001203880000a81024000035490200000000000080000028408002081c400000188120000282421000014121080000000000000000000002001a8209000000000000400000042040004410200002a040900000810288000020082400000280e2000000c051000000000000400a40a24000035450200
  | 6, 1 => 0x2824210000000000004000000420400000000020000000000000852108000000000002000000000100024409000000a0088000000000002000480e2000000c051000001200880000a40a24000025041200002a0209000000a0488000048920400000000e10200000000008015020480000000000020002812200000a840900000001404000000000004000000000200282421000000000000000000142040004802200
  | 6, 2 => 0x8000a03880000000042040003802200000240110000000000008000000000200000000020001c011000000004840800000000020021484200000a84090000141210800000000000200044102000000000000800d514080000030144000000000001000000708100148144800002008240000000000010000000000800000484080000000002000380220000100409000004100880000050244000000000002
  | 6, 3 => 0x2407100000000000080042908400000000210200014091000000e00880000000242040010041200000140110000000038408000501c4000002812200001224810000012008800002a1024000000000002
  | 7, 0 => 0x1000000000000000122200000008510000000090800000020440000000042000000000000000000000080000000000000000000400000061000000064880000000000040000000002000000000200000050810000003840800000000040000002100000000108000000048400000000000400000000000000001080000000284000000000002000000000200000000008000000000800000000040000000002
  | 7, 1 => 0x5080000000000080000080200000000210000000050800000000000800000242040000012100000000000000000000008000000c200000000e100000004208000000018400000001c2000000006100000000000080000144400000012020000000c510000000000000000000000800000000040000000002000000000080000140400000001420000000000010000000001000000284000000004200000000a100
  | 7, 2 => 0x288800000002840000000822000000000001000006888000000048408000001c20000000c5100000006888000000008400000002020000000000010000042080000000184000000004200000008510000000090800000002840000000222000000002100000000000100000000008000018a20000000021020000000000000000484000000024200000000210000000208800000010440000001002000000081100
  | 7, 3 => 0x800000384080000004204000000210000000240800000004440000000000000000000000000000000080000000008000001c20000000000020000009080000000484000000024200000000a1020000009080000000000040000014200000000e100000000808000000000008000010020000000000020000005080000000000080000004204000000e1020000001080000003044000000000000000000a100
  | 7, 4 => 0x6088000000048400000000000400000021000000040880000000384000000000000000000e10000000000010000003840800000142000000000001000000000100000044400000001c20000000000010000000001000000000000000024200000000000100000010800000024040000000a020000000000020000000000000002004000000024200000009110000000428800000000000400000042000000002100
  | 7, 5 => 0x70800000021440000001a22000000002100000000808000000048408000000c200000000e1000000000000000000000040000000000000000a10000000000008000000000400000042000000084100000000708000000048400000000000400000121020000000000800000484000000182200000000e100000000000000000048400000000420000000d1100000000000100000040400000000c2000000084100
  | 7, 6 => 0x3840000000242040000012100000000888000000000008000000000200000000010000009080000000284000000000004000000210200000608800000000840800000202000000000002
  | 8, 0 => 0x10000000000000000000040000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_144 : ∀ i, 144 ≤ i → i < 152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 144 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 152 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 18 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 18 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 10 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 10 := S_126.noCircuit

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 1), (9, 1), (17, 1), (33, 1), (6, 2), (7, 3), (11, 3), (19, 3), (35, 3), (5, 4), (6, 4), (9, 8), (11, 10), (14, 10), (74, 10), (13, 12), (14, 12), (28, 12), (17, 16), (19, 18), (22, 18), (82, 18), (21, 20), (22, 20), (28, 20), (25, 24), (28, 24), (56, 24), (88, 24), (27, 26), (30, 26), (58, 26), (90, 26), (33, 32), (35, 34), (38, 34), (98, 34), (37, 36), (38, 36), (41, 40), (56, 40), (43, 42), (46, 42), (58, 42), (106, 42), (45, 44), (46, 44), (60, 44), (49, 48), (56, 48), (51, 50), (54, 50), (58, 50), (114, 50), (53, 52), (54, 52), (60, 52), (69, 65), (73, 65), (81, 65), (97, 65), (70, 66), (74, 66), (82, 66), (98, 66), (71, 67), (75, 67), (83, 67), (99, 67), (69, 68), (70, 68), (73, 72), (74, 72), (88, 72), (77, 76), (78, 76), (92, 76), (81, 80), (82, 80), (88, 80), (85, 84), (86, 84), (92, 84), (97, 96), (98, 96), (101, 100), (102, 100), (105, 104), (106, 104), (120, 104), (109, 108), (110, 108), (124, 108), (113, 112), (114, 112), (120, 112), (117, 116), (118, 116), (124, 116)]
def r1sG : List Nat := [5, 9, 17, 33, 6, 7, 11, 19, 35, 5, 6, 9, 11, 14, 74, 13, 14, 28, 17, 19, 22, 82, 21, 22, 28, 25, 28, 56, 88, 27, 30, 58, 90, 33, 35, 38, 98, 37, 38, 41, 56, 43, 46, 58, 106, 45, 46, 60, 49, 56, 51, 54, 58, 114, 53, 54, 60, 69, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 69, 70, 73, 74, 88, 77, 78, 92, 81, 82, 88, 85, 86, 92, 97, 98, 101, 102, 105, 106, 120, 109, 110, 124, 113, 114, 120, 117, 118, 124]
def r2sG : List Nat := [1, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 8, 10, 10, 10, 12, 12, 12, 16, 18, 18, 18, 20, 20, 20, 24, 24, 24, 24, 26, 26, 26, 26, 32, 34, 34, 34, 36, 36, 40, 40, 42, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 50, 50, 52, 52, 52, 65, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 72, 72, 72, 76, 76, 76, 80, 80, 80, 84, 84, 84, 96, 96, 100, 100, 104, 104, 104, 108, 108, 108, 112, 112, 112, 116, 116, 116]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [120316747645185]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 4
  | 7 => 21
  | 8 => 64
  | 9 => 53
  | 10 => 8
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb3e2636236bc959b18fb577f03dc647b
  | 7, 0 => 0xfc550649e704dad0c9439cb4c6095f80af4ae7fd9a6aea498bdcf2bd8902fc10797ad41069ae535362e0e14c5d6829fe51785db250fd73e24682ec6f44f535a13846089138187d2a37b9fd652b03e37a05239123
  | 8, 0 => 0xe6eaccdedf75648add18b4c9d244084bcb77d75fc89e46bcc047c27eb657ca7ab55bb435b535f77cb4098af3ac9d4b7ea3caa60aa274bd6e8c8478d9800c23b17f9eae01732059fa67f1e9da662ec624659a36205f932d3256e35ff251d1d4a051b5f06e4fd818114b073ea24a1c9ffd49e3e73d46987c0b46121bf34547ad9544ec09c84131d7c83e42ce183d6d90453b260daa3b1b967c393e297538b6f0e538853cea38460891367da97b337d9841328181fc2931f1682876bb4a21887245214c8e952079e8261f4709081eb279041af7d77319f69888155eb1051297dbf810698e560dbf61cd0c196e4e0ba3ea900b2ba71908cce1a801c0a2e7006cf1c3
  | 9, 0 => 0xf7705476e9b0e5b2df632782daac8822d8b53d35cf7e006ac13ca045bbec2fc5b72ebb25a9167427a3bc95ada3a5a005971b78fa95f617028c723bd18bf9ac1f8befe8d584554d617e29b6107a4a86af731cf74a709007b369fcbc7a69a020e968cac95766a00faf661c891c65a3f96a657e3cb1623d59bb5dcd6a3b554859df536d36bc51e8ca484c13b3364881287347aeab824747e7a844a1f9124299077f3f3c6838316461b02c07c3d52a134ad9299e18fb211ed8781c8a2ea21297dbf812034bf40a1fa6d609dadc42072f7f9a02c61e3b
  | 10, 0 => 0xb398956e4328eb013d421e4436c21e2330be63352a92cbe412859ef0120d0f3e
  | 11, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333333333333333333333333333333300ffff0000ffff0000ffff0000ffff00ffffffff00000000ffffffff00000000ff000000ff0000ffff000000ff0000fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffffff0033333300333333ffffffff00ff0000ffffffff00ff000000ff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff000033333300333333003333330033333300000000ffffffff00000000ffffffffff0000ffff0000ffff0000ffff0000ff
  | 0, 2 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffff0000003300000033ffffffffffffffff0000333300003333ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffffffffff00000000000000ffffccccccffccccccffccccccffcccccc
  | 0, 3 => 0xff00000000000000ffffffffff0000ff00ffffffff0000ff000000ffff0000ffff0000ffff0000ffff00000000ffff00ff00000000ffff00ff000000ff000000ff000000ff000000ff00ffffff00ffffff00ffffff00ffffffff00cc00ff00cc00ff00cc00ff00cc0000330033003300330033003300330033
  | 0, 4 => 0xffffffffff00ff00ffffffffff00ff00ccccffffccccffffccccffffccccffff00003333000033330000333300003333ccccffccccccffccccccffccccccffccffccffccffccffccffccffccffccffccffffffffffffffff0033003300330033ffffffccffffffccffffffccffffffcc0000ff000000ff000000ff000000ff00
  | 0, 5 => 0xff00cc00ff00cc00ff00cc00ff00cc0000ffcc0000ffcc0000ffcc0000ffccff00ff33ff00ff33ff00ff33ff00ff33ffffccccffffccccffffccccffffccccffcc0000ffcc0000ffcc0000ffcc0000ffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffff00ffff00000000ff00ffff00000000
  | 0, 6 => 0xffff000000000000ffffffff0000ff000000ffff0000ff000000ffffffffffff0000ffffffffffff0000ff00ffffff00ffffff00ffffff00ffffffffffffff000000ffffffffff00000000000033000000330000003300000033ffffffffffccccccffffffffffcccccc00ff00ff00ff000000ff00ff00ff0000
  | 0, 7 => 0xffffffff0000ffffffffffff0000ffffffffffff00ff00ffffffffff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x20308124061480c11c0614304718061440c20406
  | 7, 0, 0 => 0x2c308175c01c530304d280714c2c30813dd20c205b24071530c11da01c53190c1600714c2c304f29c55c3047580714c2c308155c5303081354715348304a01c530b0c1280714c2c308145c53102c304f738c0c11cd01cc2c304a2407
  | 7, 0, 1 => 0x54830476c07005203081018014308118061520c205f01de30b0c11c07
  | 8, 0, 0 => 0x14b0e4081740814c8cb0c206280054d048304071614d20c2040814b0c205874080054c3081680730308135d24080053102c3040714b483047740801e2c3081740714c0c11cd580814c2c3047680814c2c3047800815730304734080055c3081580714c40b0c12808
  | 8, 0, 1 => 0x1630c204d740800530b0c2062714b0c205da408013483081240714b0c11cd74080282c3081740700532364304071534120c204089c50c204d740800530b0c128072c3081760240830b0c205b240800308135d240714c2c398194081532c304774081613190c20408
  | 8, 0, 2 => 0x14c403081340814c2c3902040814c2c3081bc080053100c13407161303081340801e30b0c2040714b0c205db80816c8cb0c1740814c2c308128081538d20c204084cc0c204d240814c2c3081898814cb4b0c2040816c8eb2c304081532d20c11c08a852c30817408
  | 8, 0, 3 => 0x14c2d20c1280800c40b0c1240702a1520c2040714c2c3081c808c453102c3040814c8cb0c194080054d20c11c0714c2c30476c080050c11cd740715730b0c11c0814c0c204dc0080054830816c07a854d20c20408385303081340816c3102c3040814c2c30817c08
  | 9, 0, 0 => 0x530b0c2077020014c2c30477408d454cc2c3081024014cd8b0c20408005b0c0c204d020014c40b0c2040803514b0c205d02001742c3081740803314c2c308102053232c3081340900014c40b0c101c016130b0c2040800c2c308134902054cc8cb0c2040900014c0c11cd01c014c2c30819408
  | 9, 0, 1 => 0x15348308101ea9c530b0c204090052c3081760020014c2c3081580800530b0c205b020014c483081340800014308135d01c015730b0c2040800530b483047022a15330b0c20409d4530b0c204d02401533120c204080052c398205d02053232c3081600900530308135d0200d452d20c20408
  | 9, 0, 2 => 0x3514c0c204d020014c40b483040800530b0c205a0205b0c2c3081340903914b0c205d020014c2c39820408005b0c8cb0c10200a8530b0c2040803814c2c30810205b0c2d20c20409005b0b0c205d020586c30b0c2040900030308134901c015330308134080054cc2c30470205b0c2d90c20409
  | 9, 0, 3 => 0x4cc2c3081240800532b2c3081020030b483081240814c40b483081024585330b0c20409
  | 10, 0, 0 => 0x530b0c11c0714c8cb0c2040814c2c308134089c530b0c2040800c2c3081240715330b0c2040814c2d20c204080052c30817407
  | 11, 0, 0 => 0x530b0c20407
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 40
  | 7 => 46
  | 8 => 52
  | 9 => 58
  | 10 => 52
  | 11 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb6d5b6d403e8743443e8d141edb60db63333b5da0003f7e31bfffc000888ffffff4400008449204926223128901ff020631e38ce38c44791c8d08ba74c6292549257f82f1797782e5d7c09254925f0f22915311264df7ffffffffffe20101110204000
  | 0, 1 => 0xffffffffffcc2616620c9941ffffed806667fffffa23f00631b03db03ddd76803f007e03deff207f20889ff8901fffe008493f093f088a25ff03fe07f084492a49280790482880112283c0003fff777000000bbffff7bc927c92733312897fff020739
  | 0, 2 => 0xfe4ffe4f777ff12fffffc0f7ad800d802223b4000003f00213ffffffffff10081988102104ffffffffffe2030b31020ca0bfff0fff199bffff03fffff18d248124800044a2407fc080003ffffffffff10080888102318edb56db5fe1bedf5dffbb75f0
  | 0, 3 => 0xc44400000000000c63fffe0365557fffffa2007e52806fc06fbbb003b7f0000ffbd80007f26aaa00000177fe06b5000f000e6640000fc00000e72db7edb7fffbb5dbf803f7fffe4d824d8220896f80ff81b8201202920201a4100220044020d
  | 0, 4 => 0xffff93f2aabfffffffe07f294937e937ffdaf1fbff82e7ffec025402500b00105100004505a4dd24ddfe4bc7edde0b9fdf2dbfadbfbfcb7dffbbff77fbe5ffffffffff98440cc41910837ffebffeff6ffffeefffffefb00d800d84440076800001f842
  | 0, 5 => 0x6c0a6c0b751da00b801f80b6803740375d9001db700007f5ca4fd64fd22b897fd1ff81fd25ffb57fb5fe9ffdf5dffff75f4da40da411037d1203ff740101ffffffe7777ffffffffffe7380001b03555000000007e035ac9ff800111112fffe88000108
  | 0, 6 => 0x1bcccc0000000003fce7fc812480007fe2407fc080003fffff90cccffffffffff00c649ffc9ff77712ffffff03ff7bffff9242223fffffffe040210000a000804800008800000827ffff6daff8ffffffffddbafc3607b601998ed007e00fc018c
  | 0, 7 => 0x3fffc06fbbbffffff4400ffbdffffb607bbbfffffe88fc07bd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc03f87c3c43f8f1c1fffe1ffe0007fffe0007ffe003fffc000000ffffff0000000000000007ffe000001fe0007ffe38ce38c00381c0c003870c0000000007f80f0787780e1c7c00000000f0f000000000000f7ffffffffffe00000000000000
  | 0, 1 => 0xfffffffffff87c3c4038f1c1ffffff800007fffff807f00003f03ff03fffff803f00fe03fffe007e00001ff0001fffc000003f003f000001ff03fc07f001fffffff807f0f8788071e383c0003ffffff000000ffffffff80078007ffe00007ffe0007ff
  | 0, 2 => 0xfc0ffc0fffffe00fffff80ffff801f800007fc000007f00003ffffffffff00003100000307ffffffffffe00e1e200038e0ffff0fff0003ffff03fffff00000000000000000007f8000003ffffffffff000000000003ff80000001fe03c1e1dfe3871f0
  | 0, 3 => 0xfffc00000000000ffffffe07e0007fffff8000fe0000ffc0fffff007fff0001ffff80007e07ffe000001fffc07ff000f000fffc0000fc00000fffffffffffffffffff807fffffc0000000000000f00ff0038007e07fe0601fc3006201c4060f
  | 0, 4 => 0xffff03f0003fffffffc07f00007fe07ffff8f3ffff80effffc0ffc0ff00f0070f10001c70781f801f9fe03cff9de03bf9f003f003f3fc079ff3bfc77f3e1fffffffffff0c01880710183fffc3ffcff0ffffcefffffcf801f801f800000ff800003f800
  | 0, 5 => 0xfc00fc03fc3fe003803f803e007e007e7f8003fe70000fe7c00ffc0ff00f007ff1ff01ff07fe007e01fe1ff1e1dfffc71f000000000000780003fc700001ffffffe0007ffffffffffe0000003f03fff00000000fe03ff81ff800000000fffe00000000
  | 0, 6 => 0x3ffffc0000000007fffff8000000007fc0007f8000003fffff00000fffffffffe000001ff81ffffe00fffffe03ffffffff0000003fffffffc000000001e00180780001880000183ffffc000ff0ffffffff1c38f87e07fe00001ff007e01fc0000
  | 0, 7 => 0x3fffc0fffffffffff0001fffffffffe07ffffffffe01fc07ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 19
  | 7 => 241
  | 8 => 1085
  | 9 => 482
  | 10 => 41
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe704dad0cedc179bc9439cb4b11ad97fadaf349d9621254692afd8e78fedf6818f75f11674ee9acb71b4b2fa52b99400506160163f8dffa832a021fa27c79481243592210a06566506745405
  | 7, 0 => 0x33aebbf4330c4eb63292493c322f5d3b31b0bc0c3107c75a301cb9942f6e5f972dfac57a2df390832ce912e22cd91ff12cd06f942a2095d929a447c429a0c0cc282025f227d5d100274f7a7d259506c72544cd1022f2d34722bf328721fdaa3a214ef1d621156640201d455c1fee2bcf1eb8397b1ddb6e7a1ca61bdb1c0ee2601a58bec71a496c1a19655e28187ce000170edcb416086ba415f9d0c415021d861467bdf0145afabf12fb69c412ce83d31297dbf811d9c43b0fcd09460fc181f30e9fdc6a0e0f605a0dbf61cd0cb9d8780b3e2b490804437807dc319507bd2d1607744daf072f7f9a071e45d3061bb207053ac0ef04e8844501cdd5530179d875
  | 7, 1 => 0x6bf2c0956b7218356b1d282d6a008597691eef2c68b8d8c4662ec62465a3f96a63e0daa3621981e161564bf96106b24c6050c2a45f932d325f7204305dccca7b5c92fd615c77c0595b544cd35ab952395a26b5f15848499557b6528457274fd95603dc53550e61c45485f5e7537cd3c752efa0b952c2d7205234aa58519c2ceb5141ff1b4ff062fe4fc893494e0602ef4d76c0fa4d0f30814cafc42b4c43fd044c227e0b4c1a1c384a80de3d49c2c68048d1e9d0476a69fd4688deaf46753a0f4594eef244a8adf5445e690e444fb04742ed20c142a3bd0e42835c98400baba53f138ac13ef15a38393e297538914dd8377c5fd2373af61f35e1731e35a236ed
  | 7, 2 => 0xa9f63d5ba81eff49a6ca158ba3c30e96a35f7d75a29aaebba1a28dd7a09618e3a055e6e39f8612159d32f1009d234bbc9cc3e4839bde07429b5d18899a3899089790946295a99f1d94c8c1f494748849936bf4cb924023e290b255b08ff58df58e8f31768d254b108bcfb61e8b995ce78b2062a18b202a2c8ad3514788c3b2e088a38e4e87e67ad086f726c686f21c4b867f459e8589cb0f84554d6183bd3ef583531dce82393cc77e3049f67ce8d0dc7c060e027bf4613e7bde502d7b3ee4c27a9e4796795f0ef378e821dc78987928784c4dcd766ee0c676561cb37576bfe27347a54b73443bad70b9b5a4709007b370411ff66fb2394d6d986ac26cfc4854
  | 7, 3 => 0xff749140fef0625efd7879cffa8ea6a0fa6f18c3f966bceaf88b93dff28c6b86efe51728efa29857ef9cbb19ed60052fec24919ae9ce02cfe9c40fdce9188e5ce6d4211ae5f162d5e5dea68be3f106a8e0ee13e4e0b71ed7e0a0f255e067bd61df75648ade2c8013daf29842d94235c5d3b89051d1fda090cd9eb507caf2071fc8efb278c8ad99ddc7b81f4ec74ca155c5a1969fc4eff194c323657ac267aecec1f60014be42da0fbc001772bb08f23ebae755d9b91eaeb0b5b71b9fb2fca0e9b0cdc2bc
  | 8, 0 => 0xa352d710a1fa6d609fbe14d09d350e70993a06b09374586090319d008f6154308bb455308859941085fa94f085dbe65080d9f4107dbd04d07aaf00e07a43e710779852b073e208f0723ddb20716237a070608b206a2ee4d06374fee05e6c20505a3a6d20542e9eb053350d305174df804e8498504962504046bcec1044cc56204394ab10438f99c040f191e03e28a4103844c640339cb68032e50050326d95102ed9a7d02b1fb5e02a66cb8028a808a0281b1f5025314cc02442b3b0224381101a6d60001996b5701748d3c01679b6d011861150106104e00f377db00ef0bbb00e5487100aa0da100a9af11008608910077fe4000767e55001c5a730003a972
  | 8, 1 => 0x11f8ae3e11f216fb11ea87a411c7873311a972fc117f81a4117555c611592d331156b167114ef78111487ff7113bdf9d11293ac811117ac611060a7610b3d55810a82d02108258091040ba1b0fd6ec0a0fbacc3e0f9995af0f90e2150f8319f10f2b82400f1125f50f0ad67a0f0ad3720e8d9f620e59054f0e538a500e150fb00df4ba580df241750def52f70de857d20dc8bd960da0a32f0d858f770d6fc8200d2ca49d0d191af30d02254b0d0161750cf119bd0ce15bee0cba6e830caeb7bb0ca328a80ca057610c3cedc60c19f0ca0b6bbcdc0b4e3eea0b4c52df0b4787120b44c34c0b1486690b064e630b0609310af94dec0aae70010a59eb090a35e04f
  | 8, 2 => 0x1ae0bf181a9e64bd1a17908919d2c262199ce8281981ba301974f4611974c86119655e28195d16b61950731d193b9e7b19011df918d94f5018b2043418958e71189324151876a0ef185a936f1849b84c182d706818165a4317bd26eb1798b1e8172eb8751728fc0f1728b7d21707845717018fb716f3113216f0f84b169725471695c192167b19be165ad6cc15efb7d0154b1f00153cb91e15385c941515ac4114de84da14d38a7114cc444a148c34141475c76e145ff9561448bdb71425703a13df00a013b9828713b61b6b13aa714c139101ee130f7cec130bbf3312859ef01272f96d12570254124b0dc6122f0f4d1211372f120d0f3e12034bf411f9ec9f
  | 8, 3 => 0x269acc562688649526631cd425f584c625de164a25be38c92569af1d255ab9722548b50b252154a625018efc24d0719424be6e732482eed6243c76be23b841122375de3a22eff41322bf328722bb9cf5229bb08d2284c031227bab03227764612276d2722271ac23226da1172235a05b21e8260b21e3c9382194af7321816231217822f52157c0af211ed878209f6777208d22ff205d475d204abf4e2025e13320246add1fad51811f35bb351f1562f81ee4d0121ee3b6ec1ed9f2441ecb5e7b1ec652da1ebdba2a1eb9aa4f1ea42c081ea229b41e24776d1e0f69441cc0d60a1c93ded31c3b05ca1c24eefd1c1b4f211b9c564c1b6e66521b0e0fc11ae6b3b8
  | 8, 4 => 0x2f7523242f33ac002f2885072f1f24732f1ae24d2f0a392d2ee2ae692ecb02cc2ea2529b2e89143c2e85d6ed2e2983f72dfcd5272dce05882dc00c042d4a697c2cc6e2e92cc663a72c9301a62c7935dd2c55eaab2c4e53372c3862ee2c310c902c28967e2c07c3d52c06cf112b8a547b2b2807ac2b244c1f2afdd83b2aee41bd2acfb8622a9e17932a99258b2a92cbe42a739f632a4fbadf2a4c134a2a21db2a2a0e58d129d4b427299e18fb292ade1a2905058928e7b38828d8012928c3d7bd28a01160289f0a3028978ae72880d8792870d190286f23d62859338d2858136c2816f93f279b2ef3279a1762278aba132713a50326e19d0326bdb87f26bbc1f1
  | 8, 5 => 0x395d73d23944bbf9391d395e38da85b038d432d038c41c5538a4d7263887afc3388016183834abc038330e2738253325381e0801381af6dd37a4aa3637845ca5376a22ca373a6180371d1ad936e38bed36c21e233604066636007f8135a851e935718c67356aef55354b02ed34c5555e34a10bc734a0bc0334925e9b346ac265343d60ba33f2a0d933eb3ad733e9b08b339326b4338dc312338b18793375fca53361d3243335a31032fa11ae32eae60d32d5460532ca1e9532a999903267a4f332676f62325bc543322599f13217d94d316bd38c30be633530bda6f830bd60ee3095854a3058653e304a7ab630004b782fcabea92fae93b12fa0fd042f85e84d
  | 8, 6 => 0x436fc26a433442cd4328eb0142edcab542c67711424f315b4224b94a421b85c541dadffb41a11519417663bc41664d78410cda6740f4e07c40ec8dca40e3a0b840d9e8c540d75da5405153114016ac374005ab383ff6d58c3fe0b5a33f98f0883f8c8f403f3c68383efb83123eea2bed3e79d15b3e672d483e44f82b3dfbb09a3d47cfde3d421e443d38dac53cdfad383cbe5d1c3c73a8d83c6ecd973c6a62593c2f1a643be74c3e3bd0c4f83bc197943bb9c1273bacf93d3ba96f373b9f9aa73b9ca4763b6409d33b4b3a1e3b47e6193b4473873afeb9bc3afd21073a98b1d63a827eba3a6b17233a6aa80a3a17f23539c0071339bf63b839a92b6a3968a07d
  | 8, 7 => 0x4d9291fe4d7b36354d55797c4d45470c4d1c112b4cc744954cafc42b4c6498654c3e5eb94c2dabf34c1e404b4c16b64b4bcfaf014bc7e6684baa08594b7de2204b6f7b424b109e074ab519e14aa1fa574a84fed14a80de3d4a2d9ab64a14968649dd75b7499c06d449696f114952fee94920daaf48bfacc848973ccf48812873486c255348471d16481f881c48123a784751655747505e27474e9950473979a447280f41470a4a7446defc3546cc60ce46b0a280466ef9cd459c2118458a3fb04545d3e04541ab4e453568bc4522ee5d44d40fdd44a7bd1844a1f912446036eb443d733f443d6aaf44224b9d43f336fa43d2189d43a1abf94388d7ec43714b33
  | 8, 8 => 0x58dc4c4458d734b158ce98ce5867447e57e94371577ca613573690e156cb869056a2895a5650cbc3564d19305572b934557150ab54f0e9b754cad82554c1723e54a2dfa354829a5f54698409540ce8f8530d6af852dd63b152c605a552c359f952ae115252aca03952a405ec527dd906523f17095200b3cb51e8ca4851e6f70751e5e18751e3307851d1bb955195774651878a6d51775db451629b5d5113255051088bd95103621c50e7646950a20622509b08bc500b931d4feea6c74fdeff2c4fc893494f6eb4e54f6793c44f509e1c4f48ff044f3403454f2384fe4efaac524ef849024eae19b04e774c7a4df3c5e74dd5efd54dd25cf14dac73674d9cb7bb
  | 8, 9 => 0x676cc09d6744022a67415b7866d5e8eb66ced04c666a0b2b661fac086600f2db65e9ea25658c5804657e3cb165527378651c096d64c024f4645d460b6446c4d2643345bf642acdb963f9018c63e0daa3634b38fe62e30e3e62d620ca62d39f946221c37a6220f6ad620744d961e1922961d36afe61bb06bf61b3368761aa194f61863d23616d6114611607f160ccd9bc60a941d75fb6e66e5f94f4af5f6e880f5f02a7085ec672d85ec5b7d25e4f8fc95e2b36a95e126bd55e125d635dc5d2c75d3a81815d1514aa5ca070cf5c0329e95bcadaad5b475b8a5abdc3fc5ab1a4e25aa20e075a7b0de15a333c745a2ffb245a1478e95a144a07593ab94f58ede9f0
  | 8, 10 => 0x7641e407763f24fa75f3fcb975e19f857504857974b5c2a47425870773d0e8ea7374da94734f3cbf72efddde71c402e471af30ea71885ba170f8300870e92e5d70d69343709a1e3f708c04e07083289770130d8a6fc0cdf46fb9dfd06ea3ec826e95016d6dfffe9a6d72c4f06cea0b4c6ce79e5c6cca7d866cb48a7d6c7230226c6934286c4bbee16c2c8a2c6c22a3816b55d5be6ad6048a6aa3311a6a8de81e6a85b0c76a839b396a66ef7a6a60d2ac6a5014066a4ff9d26a38dd1f6a0a87f969dba08069adb68b69a020e96995de4c69867cec6960e3206953a59e69387b26690adbeb6902abc568fe7a1e68d55b1c68cac957688a04c768632e7667972ddc
  | 8, 11 => 0x87e6fa1287dbf54687d43dc887b1826e87acd975878bfb7787587a17872309d586cc8d3c85f2af6f85a1d1aa85838c2c856042b4852d470584df62d384789ef984045247840328a0834166e88305e74b82c0c5fa82968992828e586b825d549e81d2b0638149fbe380f8674380e0d971807131077fbf80aa7f9cd77f7f0cf0417f05c51d7ef2b5c57ee8dd347e0786417dcd53cd7d5830bc7d35f7fb7cefc4f97cdd12f17cc3bfcc7c9303807c7c8b577bf4613e7bbf7ea07b5fd13a7b2dc0e07b28fe817b2695bc7a449cf57a0a4ad879cb05a479033be978e14f1b786b35bf77f6f1fa77ef16b077554271772465757719301f76cedd8776b5030676857488
  | 8, 12 => 0x974608a8971b78fa971950f696ffa27396bfb22596285a3795f6170295ec733495e5f16c9564491b955be3c99509418695026e2694c5958d94525da093e6063793e2dbc593df6925936fd01f9344848292ab83f99298e7be92879c8292470a119221fbf89207a084911291e3910531ce90f222a490edb0f290df504e8fe04d5c8f245da38f1981998e95a3e88e4fedaf8e1a28d78db4e7fb8d80a80b8d5f16d88cfa5a658cc315638c9f2d378c78705b8b93d2788b7cdcd08b25305b8b0e25998aa7fe358a7b5dbe8a252f078a15d92e8a0729b5894f1a3e89344f87890c766688d8a6ff88c9b857888ba6478871653388443f05882948c7880aa15987fdc0d2
  | 8, 13 => 0xa9b4411ea99f03a4a98d8308a9167427a913dd10a894094ea8918ee2a83f2433a762c960a730582ca7202a54a6d0d83aa69df949a6958aa0a666b31ba640f662a5fb80a8a57f0154a54897d8a50fd294a4486263a3d0c700a3c36c90a3bc95ada3a13f9ca3675538a34d406da31b528da2d4b0bba2aef402a2055f3fa1a08513a0fea9a6a0fc3605a0cdf1f5a09c87b9a0992110a06aca849fe16abc9fc0f1fd9fb7e55f9f6e110c9f48ae869ed214809ecb776e9ec06b699d1d06a49d001db39cf3aecd9c843ddd9c5b88fc9b359ceb9af0d8159aa7494399c635e299c520cd98e870e798a45b29989797fb986a86399867e70797f9a12b97b935c99766664d
  | 8, 14 => 0xbe42da0fbe32a82ebdaf4e8cbdae4a0bbd8a7ebebd763a97bd069d3abcf51866bc60c0f0bb65c3acbb454f8ebb08f23eba893e80ba74623aba396563b93f8745b90d98abb87c35b6b7ff7969b77b3e00b7553d35b732e50ab68e6e44b5e9ea1cb5e1b362b4eeaf15b4b636c1b4916ad1b4758903b42f103ab3991696b398956eb270e6dfb1c2a083b1660003b152c164b10b30c8b0f252d6b0a46ceeb08b0c3bb070bec2b05b3f7fb04ba015b00eb67daff9f849af8b844eaf471de7af1fc094af0f828cae9e93d2ae5378fcadfe7e58adc873f6adc0bf04ad6f2622acd46178ac46d6c1abae4f50aa732235aa677d94aa62da9aaa52ff16aa0aa254a9e7db59
  | 8, 15 => 0xd9ec8cf9d9b7aa5bd949cd39d94235c5d92a0cd6d9060321d8ada5c1d7de32abd7b2c1ecd77ad912d5194942d4c12940d487e079d478da1bd4561955d44c304bd43ee6d4d409c4a5d3fef69cd3b89051d3a65349d21db2c2d188227dd163f6d4d130594ccffc94f5cfe927c0cfd5d9cdcf8ef6decf007eb0cedac1f7cecb9c12cd50aec4ccc9d68fccbc65d0cb99df01cb96720fcac2a941ca2b9790c98feebec98f998bc92a6370c89b5cd5c89038dac80a2275c7b9c0f1c73a644dc731a479c728f41ac71534b2c60e7506c5311d1ec3d37593c2b9b1f5c2b00d77c22c3f22c1e3c30cc13ca045c0a9fdf9bfd69af8bfa2450abf3977b2bed081dabe86a35e
  | 8, 16 => 0xfe6d5796fe62f63ffd93c85ffd739b06fcaee976fc1c4d2efbf7f5e8fb4b41a5fb4567f8fa6f18c3fa59e08ef9da88bff9aa16bbf91ce716f8e54c67f88b93dff8538ea7f84c6383f614bd3df545afeff4e537f6f376e7f6f2b21da2f2941209f1fe9712eefd1815edfc610aedd78346ed28782eec8cd316ec12d02feae61bb9e9b0e5b2e8d9930de808b0d0e7c93245e79af0f8e6d333c5e6cd738ee6454784e5fb28e3e5afd28ee550a5d2e49dd1f0e485ba91e3ad83a9e3a70bf5e24a62c9e1dcd941e17d0813e0d65756df479141df42279edf0f0f1fdee0d486ddcd319fddb1437cdbb166eadb21e688da25dc46d9f0f000
  | 9, 0 => 0x13b6b7da13857118133efebf12afea60126a08af121dabb81201c57111f56dd811aa665d118e5e791112b4a910fb98ac10b71541100673930fed338f0f0eb80d0e4252850e0fad290df7229e0d9ea45b0cf079e20cdb76c20c9e75990c7b48040c5d09e50c0f84510c0d30c80c0377fc0bfe0a830b2be7ec0b0609310af4115b0ade4b3c0a944c7d0a7b81a90a311e9e09d344ce09ba04ca09362f25085b85c80833f081081055e1071ea43a0711a0aa069910f8068a02260642e70005d2733204abe7cb0487c30203fcdc1603f40f8503ec7811039fa6b5030b9f2e01dbcf0801db85a701c16855019055c0011ae94c00ebb03300e34df10085bda400274461
  | 9, 1 => 0x2a39d64229c14690299d586a292cd5a02918a11228e43b1e27b71d742792145526eccf7d26c574dd26a5cc46267cf7162629e4ba254a64ef25195b0f25050bbd247054db24582c84232c4b1423013e4f22a83ace22800a9a224ab55921da1d342158ba2d214de56120d44a1520beff89209f6777206ccf5c1f1ecd9e1e995aee1e9031351e68924f1d4925861d1de21f1d0757211cf51ab41ca348d61b7a5e6c1afe2ed51a69146e1a3eff681a0a50b219cec22119532120194af0fa194ad9ae191da05119056fde18d249fc1895a0001881c59218377b4417ef77eb17beeb92179e92531737156216f31e52168f19c1160a2e8115c9f8f414f1ed4f143d7d1d
  | 9, 2 => 0x454ab35b4407590243fc7b9e42f3fa984291700b42470336422c0cf84210a9cf416b83fa4127055140c7abbd40bb7374404f1c0b404bf1993f5b22933ee9460a3e8e344a3e70b6583d99bdd93d8758e13d442b193d421e443d08ab7c3ce4cc763c73fa773b975d6c3b8d1b9e3ac24054394fb8b43800191237b4ecbb378e462f37839df336703f8935b090af35acf7f835758c3a34c5f951348e7efb34241de43415ef49326090e2321af598320ae77e31df732031ce1ffe315806a230f8a7683044a8382f749ad82f30908e2e8161812ddbcebc2d85324f2d5200f02cdfb4db2cd39c3a2b7b79682b7606152b6edaf12b4e1fdd2b0027cc2a8bda8b2a709c15
  | 9, 3 => 0x6197dc4760ed3f185fe8db155f4e23435f4393855f0070025ec4e5225e76f40d5e46c38d5e11e0ef5e10b92b5d220a4f5c09abb45b3db6ed5b351e825b2f269c5add225359287c4758d9d41758d4d8b158cafe2e58bc5bc658afec955843cc1457071c3856f672fe5677e956562090c7555817c95401933953af9a6d534858a152cfc8ef52c7434052c2d7205259d3f651bf7e8d5146eedb4fb656414f47666b4f3dc68f4f39edd34f1cdfd54ef8d9b44ec859be4e7655754d654bd94d1f0d0a4ccc08244c9babef4c976bcf4c7f976f4c439c554b7de22049d0dfe6498e808248dac755479eb2bf4729fcca46f51a2c46b54ddb462e36a145af4082455186bb
  | 9, 4 => 0x80761e007fd0a08c7f719db57f4e6f717f2f86cc7e221e9c7d64fb7a7c7bfde17bf5a68f7be224367bad41987a73dcc57a42ef3b79eed83c79a5093b796de2c77784d7d4775fe21d769239d87656ba3b76104223759d1920741349ff73f2d5747374bfbf73424b767247a0e3723112c271d394d5719cf3e271811ce67135a93b70c988ba709f29e06ff842d26fe334a96f575aa36ed6baff6def1a866d7021b16cb8407e6ba066106b70b38d6b5585956a90f41269ccab816990f250698e487f67c38335670c27f96656b4966633c4bb6591c777658d4dec6589e6d06531cb0c65042af063e0daa3639c5e32632cf8986325c53d6322c2e66256236e61aab76f
  | 9, 5 => 0xa38f0294a2dc573ea22ad984a1227608a0953c5ea0588d7ca01ea3699fe9c0cb9fc89ce69f7083209f4f019a9d7dd3be9d5b548d9bff42339b8332a39b6fd2399af4a6149a1ae87b99e605dd9944ebcf984fc932971576b3964c4d8f93ef512a93c5d46693ba6e8c92b76c1d92251e76916cbbed90f4bfb190bdf7528e01bacd8d8d8c8c8d6e6b038d61daae8cb9dfe38c2076f38af104c38a91868289aa20d68978759b895fa7d788f05b9888abd623878bfb7787463d0f869920c38679d8ee863e8dca85d45b7a85618e7785096e7584c56d72847d64f584666be083f2153f8378db1a82bd2cd382ac50fc82912c538262ca9e8245fc6c8137bedb80f86743
  | 9, 6 => 0xdd9f0674dd5b127fdc69614cdb9cc1d4da449192da272f0eda139f3ed9379031d92ff8bdd92f797bd8a178c2d8242d6bd63dc9fbd5712a83d56e1b5dd303e22ad11e1c44cfc39cc5cee4c0d7ce4b81e8cdfdc547cd087d4bcb4cccc0c88e04d1c87dfbd2c77828bdc74fc98cc4fea445c401c7bcc2626d80c21a021ac097c0f1c03a141fbfb875e4be98e935be309d07bd63fd8fbd1587e2bc847626bb20f5dbbaf6b536b94a71c2b865ba70b82aea57b63c66bbb4a5a064b1b0637badac1f9dac0707d9abb7412caba72f48ab8dad2dab0ab3ffaae29b29aa55408caa2703f5a82ce72ba8249728a7451c10a68bbc41a57b97f7a5743e0ea523e742a47ea171
  | 9, 7 => 0xfdcbb131fc481500fc277d7bfc0a1026fbd7cab9fa5cdbbbfa3b72c5f7e6f7f4f6028035f5d284e5f5ac3368f4d2faeef3481209f2ac349bf227f756f13d25b1f110d2ecf0c94cbfef56e089eddf7990edc5463eed407379ec7a960eec49cb77e92b4938e6330a7ce499b796e29772c6e2699555e1daa23be08b28c6e052c65fdffc3c88de94ef80
  | 10, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fd292fa8ecd3d5fe9cd087d4bc56e85b2be137c31b2f317faac905a35aa83b7faa4a39454a11191f49222e770904481bd85e9baae7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4bb8176e475dbbe83f2081f13dd5d1c1343d60ba31caa44b2efa42272a8b3470227957f719d9378515d5932113753dcd11f2fca40f8bd8ba0ebf39420c51f0e90a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x5874c8068c94030000000000002870c9068c8403874c8068c94030000000000004874c8068c9400870c9068c8403874c8068c9403870c9068c8400870c9068c840300000000000058750c0690d40100000000000058710d0690c401874c8068c9400874c8068c9400870c9068c8400870c9068c8400
  | 7, 0 => 0xe0480a303001892310d300001c5260c53030011d3600a300000000000e106000982640e3000010c0690d3010000e0480a30300000000000050000000000005000c136081300000982640e3030001e604c8300001c13200a300000c9604c8300000c536085303001c53200a303000005440a2090011d2600e3000011d3600a3000011d2600e3000011d2600e303001d506885303001c5320123030015c4640e301000020280e300000c9614c8303000000008c10900000324c82060011d3600a303000c9068c8303001c5460c5301
  | 7, 1 => 0x1d5068c130000000000000040000000000002001cd414123010010d6150c301000982640e303001d5068c1300000c9604c8300000c536085303000c8048c9300001d5068c5303001c53200a30300000324c8209001c5340123010010d430063010000036412208000c536105301001d15340e301001c54300e3010000000000005000c8048c93030011c2640e303001c13608130000000068c5201000000000000200085260c53030001e614c8303000c8048c93030000603812301001892310d300001c1320123000011d3600a300
  | 7, 2 => 0x320c92060000003812208001c136081300001c53200a3030018d34151301000c536105301000000000e1060000000000005000003200a206000000380a2060011c3640a3000011c3640a300001c5430163010011d2600e3030011c3640a3030018d3415130100000000000050015d4600e301000003601220800000324c82060011d2600e303000006540e206000d83640a30000085260c53030001e6148c303000d83640a30000000000c8106000c932006303001c52300e3030000000000007000000000000a0011c3640a303
  | 7, 3 => 0xc932002300000003208d206001184640e301000000000000a000c9068c8300000c9320063030000000000002000020280e30000000000000000010d6150c3010000000000005000020280e3000011d3600a3000011d2600e3000010c3150d301000060280e3030018d34151301000c9604c83000000000000005000c9068c83000010d6150c308000c8068c93000000000000002000c9068c83000000000000005000c8068c9303000123140e301000000010d102000c9614c83030000000000001000982640e303000006540a206
  | 7, 4 => 0x10d6150c301001c5320123030011d3600a300000c9320063030000000000004001892310d3030000e0480a3000011d3600a3030010d0690c301000000280e209000c8048c93000000000000007000060280e303001c5460c53010011c2640e300000006540a206000c8048c9300000004310d208001892310d3030000e6150c3010011c2640e30000081260c1300001c13200a3000001e604c8300000c8068c93030000e0480a3000001e604c8300000c8068c9300000006150c2080000e0480a300000c8068c9303001c53200a303
  | 7, 5 => 0x434d0208000c9320063030010c0590d301001892310d303001c13200a300000c5361053010001e6150c301001c5430163010011d2600e300000000010d10a000060280e303000c8068c93000011d2600e300000120580e301001d5068c53030000000000009000c9614c83030000000000005000006540a206000c8068c9303000000000000a000c9068c83030010c6150d3010000000000005000003601220800000324c820900000000000040000000000005001c132012300000004310d208000002540e209001892310d300
  | 7, 6 => 0xc9614c8303000c8048c93030001e604c83000010c5650d3010001e614c8303000c9068c83030010d6150c30100000000c81090000e0480a3000000e0480a303001c536085303001c5460c53010015d6150c301001892310d300000c9604c83000015d360123010000000000002000c9614c8303001c532012303000c9068c8300001892310d3030011d3600a303000c9068c8303001c532012303001c136081300001d5068c1300001c53608530300000000000050000000000007000c8048c9303000004640e208000c932002300
  | 7, 7 => 0x434d02080001e614c8303000c932002300000c932002300001c5360853030001e6150c3010000000000006000020280e300001892310d300000020280e300001c132012300000c8068c93000000000000004000c8068c93000000000000005000c8048c93000000000000004
  | 8, 0 => 0xa00000068c5201000006150c201000004640a2060000034012201000004640e20300000028c920000000018122080000000000008000003140e203000000380a200000000480e200000004310d20100000048c92000000036412208000000000000a000000000000a000000000000a000002300e20000000430c5201000000000a1060000000000005000000480e203000003141220100000464c5201000000000e106000002600e2030000000012108000005650d201000002640e200000003140e2010000000000002
  | 8, 1 => 0x4000000480a200000006210d203000005340e20100000068c5203000001640a203000000000000400000464c82030000041412201000003640a20000000320c920300000018122010000032109203000004640e200000003201220300000464c9200000005650d201000000000e10800000604c8200000000000e106000000480e208000000000000500000320c92060000063109203000004640e2010000000000008000000080e20000000000d01080000053412201000004310d20800000320122060000000012108
  | 8, 2 => 0x80a200000000690d203000003640a2030000032002200000000000000700000000000010000000000000000000080e200000000480e200000001641220100000414c52010000036105201000004340e200000000180a2030000000000003000004340a200000000180e203000000000e106000000381220100000000d0108000000580e2010000005812201000000180e203000003210920000000000c910600000068c820000000604c82000000000012108000000480e2080000032006203000000000e108000000180e203
  | 8, 3 => 0x36085203000004310d208000004340e203000003200a2000000000000008000000000e109000002640e203000000080e200000000000000a000000280e200000003640a200000003600a203000003640a200000000690920000000000121080000016412201000004640a200000000280e203000004340a200000000180e20300000320c92000000036012208000000694d2010000000000002000000280e20300000068c92030000000000002000000000e109000003200a203000002310d2030000000000004000000280e203
  | 8, 4 => 0x5650d20100000260c5203000000000e106000000388d200000002600e2000000006885203000000280e2000000000000005000001640e2030000000000002000000000000500000000d0108000003600a20000000058122010000000000005000000001210800000614c8203000000080e200000000380a203000000000000500000000000000000000000007000003201220300000000d01080000056412201000001641220800000068c920000000048c9203000002600e203000000480e20000000000c91060000000000006
  | 8, 5 => 0x38122010000000012108000002308d2030000006909203000002140e203000000388d200000000480e203000003150d201000006148c20300000604c82000000000000000000003140a20300000320c9203000003140e2030000000000002000000180e201000001640e2030000006881200000005440e20100000614c8203000000000000800000464c92000000001812201000000380a200000000000e10800000340d12010000000000007000000190d2080000001812201000003040a200000004640a2000000006905201
  | 8, 6 => 0x260c5203000000480a20000000000d0108000000080a200000000480e200000000180e2030000000000007000003201220000000320c9200000000480e200000000000a109000004640e200000006210d200000000080a20000000000c8109000000000e106000000000e109000002600e2000000000000005000000000000000000320c9203000000480e200000004340e20300000000c8109000003201220000000320c9200000000480a203000000480e200000000381220100000320c9203000000380a203000000390d208
  | 8, 7 => 0x28c9203000004310d201000000280e20600000008c92000000041412201000004600e201000000000000000000260c1200000000690c201000000480e20600000000000010000036012201000000388d20600000048d1201000000280e203000000000a106000000000000200000000c810600000604c820000000018c9203000000000000500000320c9200000000000e108000000000e106000006210d200000004640e20100000000c9106000004301620100000000d01080000000000004000000580e2010000000012108
  | 8, 8 => 0x4600e2010000000000007000006150c20100000048c92000000036081200000004640a20000000604c82000000031412208000003401220100000028c9200000000000000a00000614c8203000000480a2060000032006203000000000000000000614c8203000002300e203000000380a20000000068c920000000000000000000016412201000000180e2030000032002200000000180a203000004240e20000000068c9203000000480e203000001640a20300000631092030000036081200000004640a2000000000000004
  | 8, 9 => 0x3600a203000000480a203000002308d203000000690d20300000000c810900000000d1108000001640a203000000010c108000000000e1090000041412208000002040e2000000000000003000000480e2000000000000004000000480e20000000068c9203000003200a203000000480a203000000180e203000000180e2030000000000005000000280e203000003200a200000000380a200000003640a20300000000c8106000000000000200000068c8203000000000000300000058122010000056412201000000580e201
  | 8, 10 => 0x6000003640a20600000464c8200000000480a200000000180e201000000480e20100000320c92000000006885203000000010d108000000380a203000000000000400000464c9203000006148c203000004240a203000002040e2000000000000005000000480a2030000000000004000006150d201000002040e20000000000c8109000000480a200000005650d2010000003812201000000000000a000000280e203000002600e203000000480a200000000000e1060000001812201000000000e109000002310d203
  | 8, 11 => 0x12108000000000a109000000480e200000005440e2010000036412201000000080a200000000080a2000000006909203000000480e203000002310d20000000048c920000000320c9200000004310d201000004640e200000003040e200000000388d200000002300e20300000320c920300000320c9200000000008c109000004240a200000004240a200000000380a2060000000000007000000080a200000000180a2030000000000002000004141220100000048c920000000614c82030000000000002000003140e203
  | 8, 12 => 0x5000000480a2000000000000008000004340e2000000000000003000000640a200000002600e200000000000000600000604c8200000000000e10600000460c52010000006909200000000080e200000004640e200000004310d201000000000a106000000000a106000000000000800000000000060000000000006000002308d203000003640a20000000000c9106000000694d201000003040e20000000604c920000000000000050000000000005000001640e203000000480a203000000000a10900000000c8106
  | 8, 13 => 0x48c9206000000590d201000002040a200000000480a20300000464c9200000000690d20100000320c920000000048d12010000003812201000004640a200000000080a200000003600a200000000000e10600000018c920300000320c9206000000381220100000604c8200000000000a106000000480e20100000000c9109000000640a20000000068c1200000000480a200000000280e20000000464c920300000000d0108000006150c201000000080e200000004310d201000004640a203000003600a2000000001812201
  | 8, 14 => 0x4340a20000000058122010000031412201000000480e2060000032012203000000480a20000000604c8200000000000000a00000000c91090000000000001000000180a203000000480e200000006150c208000004340a2030000000000005000000190d2010000000000008000000180e203000004140e201000000010d10800000028c9203000004240a200000000080e200000000080a20000000320c9206000000580e2010000000000005000002308d200000004340e206000000380a20000000068c12000000000000004
  | 8, 15 => 0x4240e203000000280e203000003640a203000003641220100000000000030000000000002000000000e106000004640a203000000640a200000001640e20300000000000020000031485203000004310d201000000000000a000000480e203000000480a200000000180e2030000063151201000006150d201000000000e10900000320c92000000000000008000000000000a00000320062030000000012108000000180e203000000390d2010000000000002000000280e2030000043016201000000000a106000000280e200
  | 8, 16 => 0x2640e203000000010d108000006048c2000000000000000000004640e203000002600e203000000180a203000004140e201000000388d203000004240a203000000640a200000003600a203000000080a200000000000000300000464c8200000000180a20300000604c8200000000580e201000000640e2000000030481200000004600e20100000604c9200000000480a203000000000a106000005440e201000003600a20000000068c9203000003200a203000000480e206000000180e201000000000a106000000480e200
  | 8, 17 => 0xe108000000000e109000000008c10600000320c9203000002600e2060000000000008000000000e1080000000000005000003200a200000000080e2000000000000008000000280e200000000480e2030000000000003000000480e201000004640e2000000006885203000004340a200000000480a20600000320c920300000460c520100000320c920300000604c92000000032002200000000008c106000000000000a000003140e203000000000e106000000580e20100000320c9203000000640e200000000480a203
  | 8, 18 => 0x3640a203000000000000800000320c9200000000590d201000006414d201000004310d201000000580e201000000010c108000000580e201000000080e20000000614c820300000464c8200000000000a106000000280e200000006310920000000464c92030000000000006000000000a106000004640a2030000000000001000000000a10600000614c8203000000181220800000314122010000000000001000002310d200000000080e200000000280e200000004310d208000000690d200000006150c201000000180e208
  | 8, 19 => 0xe108000004340e2000000000000005000000480a203000002640e2000000032109203000000000e10600000028c92030000000000002000000180e2010000000000002000000000000500000320c9200000003640a20000000068c82030000056412201000000010d1080000000000008000000010d108000000000000000000464c52010000000000004000000000a109000000000e10800000018c92030000000000003000004310d20100000464c8200000000001210800000000c9106000000000000600000604c8200
  | 8, 20 => 0x380a200000003640a203000000480a2030000006905201000000280e203000004340e20000000000000020000000000005000000000000a0000036012201000001640e203000002640e200000000000e1080000031485203000000480e20300000000d0108000000000000600000614c820300000000000050000032109203000000180e203000003140e201000003640a20300000604c82000000023006203000000180a20300000320c92000000001812201000000000000a000000080e200000000000000500000068c8200
  | 8, 21 => 0x320c9203000003140a2030000000012108000000080a200000002640e203000000000000400000000c8109000003140e203000000000000200000000000050000054412201000000001210800000614d0208000003040e2000000000000006000000000000000000000c8109000000000e109000000180e20100000000000090000000000002000004640e20300000048c920300000320c9203000000000000a000000480a203000000480e200000003200a20300000604c820000000604c820000000038122010000000000008
  | 8, 22 => 0x4300e20100000464c9203000000080e200000000480a200000004640a203000000280e200000000000a106000001640e2010000000012108000000480a200000000690d2000000000000006000006150c20100000000c8106000006150d20100000008c9200000004340a200000004300620100000000000010000000000001000000000e10900000260c1200000000480a20000000048c9200000003600a203000004340a20300000320c920000000000121080000000000003000000000a10600000000000070000000000006
  | 8, 23 => 0x614c8203000000000000500000320122030000006881200000000280e203000000000000600000604c820000000320c9203000000380a2030000000000004000003140e2010000005812201000000000000500000008c9200000002310d200000000690d200000006150c201000000000000100000320c9206000004310d201000006150c20100000068c82030000000000008000006150c201000000080e20000000604c8200000000000e106000000000000600000000c8106000003640a203000000000000a00000028c9200
  | 8, 24 => 0x7000000640e200000003640a200000004140e2010000000000004000000000000200000614d0201000006210d2000000000000006000001640a203000000000000a0000056412201000001640e2030000031485203000003200a20600000320122000000000000001000005650c201000006210d203000004640e200000000480a203000000380a20600000204c120000000028c9200000004340e20000000000000040000000000001000002310d20000000320c92000000000000002000000690d2000000000000002
  | 8, 25 => 0x100000000d1108000000380a200000000000e109000006150c201000004340a203000000000e10800000000000060000032006203000006150c201000003608120000000018c9203000000180a20300000000d0108000004240a203000000280e200000000000a106000000380a203000005441220100000464c8203000000640e20000000320c920300000414c5201000000000000100000360852030000003812201000003600a2030000000000008000002140a203000004640e203000000480e2000000000000005
  | 8, 26 => 0x80e200000004300e2080000000000006000002600e203000005650c20100000614c820300000048c9203000000000000200000068c52030000032002200000000000000200000320c920000000320c9203000000000e1060000043006208000002040e200000004310d2010000032002200000000000e108000000180e208000005650d2010000000000004000002140e203000003200a20300000028c920300000000000060000000000000000003600a203000000000000a00000000000080000000000005000000008c109
  | 8, 27 => 0x3000000480e203000003600a200000004640e20000000614c8203000000000e109000000180e20800000000c810600000068c920000000000c8106000006454d201000002600e200000006150c20800000614c9203000000280e200000003640a200000003600a200000003201220000000000000060000043006201000000480e20300000068c920000000068c8203000000000e106000000000000a000000080e200000003200a20000000048c9200000000280e200000003640a20000000320c9200000000000e106
  | 8, 28 => 0x800000604c8200000004640e20300000320c92000000034151201000000000e1060000006951201000000000e1080000003812208000003608520300000000000060000000000003000000000000400000320c9203000000480e206000005650c201000000380a2000000000000003000000280e2030000001812201000000180e20100000320c9200000000000000500000058122010000003812201000000000e10800000214c520300000614c8203000002600e200000005340e201000002640e20300000464c9200
  | 8, 29 => 0x604c8200000000000e109000000000000500000604c920000000000c910600000614c8203000000008c106000000000000100000000000010000000000008000001641220100000614c8203000002140e20300000614c9203000004240e20600000320c920300000000d01080000000000006000002140e20300000008c9200000004340a203000004310d20100000000c8109000000480a20000000000000070000000000000000000280e20000000008c9200000000000a109000000640e20000000000c8109000000080a200
  | 8, 30 => 0x600000464c8200000003040e2000000043006201000000000000100000320c9200000003200620300000464c82030000000000000000003040e2000000000000002000006150c201000006148c203000000000e1080000032012203000000280e20900000341512010000000000006000000190d20100000000000070000000000008000000688c203000000590d20100000604c8200000003201220300000604c820000000614c8203000000280e20000000320c9200000000280e20300000000000020000063109203
  | 8, 31 => 0x4310d20100000320c9206000000000000500000614c82030000056412201000000000000000000614c920300000464c920000000604c820000000614c8203000000180e201000000180a203000000000000200000614c8203000000280e20000000464c92000000000000001000006150c201000004310d208000006150c201000006150c20100000320c9209000003608520300000604c8200000006148c203000000690d20100000320122000000000000004000006150d2010000003812201000004640e201000000280e206
  | 8, 32 => 0x604c8200000000000000300000604c8200000000008c10600000320c9203000000000000100000464c820300000068c920000000000c9109000000000000800000000c81060000005812201000000480e20000000320c92000000000000005000000000e108000000000e108000000190d201000004340a200000000180e2010000000000003000003048120000000048c920300000320c9200000000000000800000000c9109000000000e109000006150c201000000000e1060000000000002000006150c20100000048c9203
  | 8, 33 => 0x604c820000000320c9203000000640e200000000280e20300000068c8200000006150c2080000000000000000000280e20600000008c920000000614c8203000001640e20300000614c9203000000381220800000068c820000000000c8109000000000000600000048c9200000004301620100000614c8203000000000000200000614c8203000000280e20300000614c820300000018c9203000000690c201000000000e108000000010c108000006150c201000006150c201
  | 9, 0 => 0x10d1030000000000006000000000e10000000001051010000000085103000000010d1030000000000008000000000e1010000000000006000000000a103000000010910600000000c8100000000000e100000000000a10000000000c1100000000010d101000000014d10100000000c9100000000010c1010000000000005000000000a103000000000000800000000c8100000000000e100000000014d101000000008510300000001091030000000012106000000010d10000000000000000000000105101000000000a103
  | 9, 1 => 0x10d10300000000000060000000012103000000000610800000000c91030000000000004000000014d1010000000006101000000000a100000000010d10600000000c51010000000000008000000010910000000000000090000000000008000000000e10000000000c510100000000c91030000000085103000000000a1060000000000007000000010d100000000000e100000000000000a000000008510300000000c1100000000000000600000000c91030000000016101000000000e101000000001210800000000c8100
  | 9, 2 => 0xc110000000000c51010000000000008000000008110000000000c110000000000061010000000085103000000000210000000000c1100000000001210300000001091030000000081100000000000e103000000008c103000000000a10300000000c81000000000012101000000000a109000000000e1000000000012103000000000e10100000000c8103000000000e101000000000e1030000000000001000000000a100000000000e103000000000e108000000000000900000000000010000000000009000000008d103
  | 9, 3 => 0xc8100000000000e100000000014d101000000001210000000000c8103000000000e1010000000000006000000010d100000000000a103000000010d103000000008510300000000c5103000000000a1000000000012100000000000a10300000000061010000000105101000000010d103000000000e10000000000c9100000000000000300000001511010000000002100000000014d10100000000000090000000012101000000000e101000000000a103000000000a106000000010910300000000c91000000000109103
  | 9, 4 => 0x121000000000012103000000000a100000000000e1000000000000000000000000000a00000000c8103000000000e100000000000e103000000000e101000000000e10000000000c51010000000151101000000000a10000000000c9100000000000000800000000c9103000000000e10300000001091000000000006101000000010d1000000000000006000000000000500000000c11000000000085103000000010d10000000000c910000000000000010000000109100000000008510300000000000070000000012100
  | 9, 5 => 0xa103000000000a100000000000e100000000000a103000000010d10300000000c9100000000000000500000000000090000000006103000000000000600000000c81000000000109103000000000e10000000000000060000000000006000000010c10100000000000010000000012101000000000e103000000010910000000000c9106000000000a100000000010d10100000001051080000000109103000000008110000000000121010000000081100000000000000800000000c110000000000811000000000000006
  | 9, 6 => 0xe100000000001210300000000000010000000000008000000008c100000000000e10000000000c8100000000000a103000000000e1000000000105101000000000e100000000014d101000000000000800000001091000000000000008000000000a106000000010910000000000c9103000000000e10300000000c1100000000010d106000000000e108000000015110100000001091000000000085103000000000610800000001051010000000000006000000010d10300000000c810300000000c11000000000000003
  | 9, 7 => 0xc8100000000000a106000000000a103000000000000700000000021000000000012100000000010d10000000000061030000000012101000000000e106000000000e1010000000016101000000000610300000000c510800000000c810300000000000090000000081100000000010c101000000000e10800000000c91000000000109103000000008c1060000000012101000000000e1060000000002100000000010d101000000000e1090000000000008000000010c1010000000012108000000000e10000000000c8100
  | 9, 8 => 0x8d1060000000000006000000001210000000000000030000000000002000000000a1000000000012100000000000e10100000000c810000000000c5103000000008510300000000c91000000000000002000000008d100000000000610100000000c910300000000c9100000000000a10000000000121010000000016101000000010d1030000000002100000000000a103000000008510300000001091000000000000000000000000e1000000000002100000000014d101000000000a100000000000a1030000000006103
  | 9, 9 => 0x90000000012100000000010910300000000000080000000105108000000000a103000000014d101000000000a1000000000000008000000010c10100000000c810600000000000030000000006103000000000e10000000000c910000000000121030000000109100000000000e10100000000000060000000000001000000000a10300000000c510300000000c81090000000109100000000000000600000000c910300000001091030000000006103000000010510800000000d01080000000012100000000010d101
  | 9, 10 => 0x210000000000d010100000000c1100000000000e10300000000c91090000000012100000000000e10600000000d110800000000c11000000000000006000000001210800000000c5103000000000000600000000c81000000000105101000000000000900000000c51030000000109100000000000e101000000000000300000000c910000000000000000000000105101000000010c101000000000a106000000000e103000000010d100000000000e1010000000081100000000000a10300000000c8100000000000e106
  | 9, 11 => 0xa00000000c91030000000016101000000000a103000000000e10000000000c8103000000014d1010000000109106000000000e1030000000012100000000000a1030000000012103000000000e103000000010d10100000000121010000000006103000000000a1030000000016101000000001210600000000c9100000000000000800000000061030000000012108000000010d101000000010510100000000c9106000000000e101000000000e101000000000a10000000001091000000000002100000000010d108
  | 9, 12 => 0xc9106000000000e103000000010d10800000000c810000000000c81030000000000006000000010d101000000010d10000000000c8103000000000610300000000c9103000000000e101000000014d101000000010510100000000c8100000000010d10600000000021000000000105101000000001610100000000c91000000000081100000000001210100000000c8103000000001210100000000c810600000000021000000000012103000000010c10800000000d11010000000109100000000000a100000000000e100
  | 9, 13 => 0x10c101000000014d10100000000121000000000012103000000000a10000000000c9100000000010c101000000000000500000000c810300000000121030000000000000000000000000800000000c910000000000c9103000000001210600000000c9103000000008c1030000000000004000000000000800000000000050000000016101000000000210000000000021000000000012103000000010c10100000000c510300000000000080000000006101000000000e10000000000c910300000000c810000000000c8103
  | 9, 14 => 0xc9100000000010c108000000001610100000000c81030000000006101000000001210000000000c8103000000010d101000000010d10100000000c81030000000006103000000000a10300000000c910000000000c91030000000000000000000000210000000000121030000000002100000000010c101000000000000600000000c81000000000012100000000008d10300000000c810600000000c5103000000000e108000000000e1060000000002100000000010d10100000000121000000000006101000000000e103
  | 9, 15 => 0x61030000000006103
  | 10, 0 => 0x3000000000000100000000000000000000000000000000000000000000000000010000000000003000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000300000000000030000000000001000000000000000000000000060000000000001000000000000100000000000030000000000003000000000000100000000000000000000000000000000000000300000000000000000000000003000000000000300000000000010000000000008
  | 10, 1 => 0x300000000000060000000000008000000000000300000000000000000000000001000000000000600000000000090000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 10 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 10 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 10 s ws hint
  | 4 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 5 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 7 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 8 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 9 => checkCutEntry dom_93 roots_93 8 s ws hint
  | 10 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
private theorem z8 : ∀ i, 0 ≤ i → i < 64 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 8 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 12 := by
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

theorem low_127 : Lower dom_127 roots_127 goal_127 12 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (88615194457749481594622550585185567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 12]⟩, ⟨.not, [17]⟩], 18⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_97337__k12_aux

theorem PEqualNP.Outside.V_meta_97337__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (88615194457749481594622550585185567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (88615194457749481594622550585185567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97337__k12_aux.upper, PEqualNP.Outside.V_meta_97337__k12_aux.lower⟩
