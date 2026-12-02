import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127125__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xd8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8d8
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xfa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xccccccccf0f0f0f0ccccccccf0f0f0f0ccccccccf0f0f0f0ccccccccf0f0f0f0
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xff00ff00f0f0f0f0ff00ff00f0f0f0f0ff00ff00f0f0f0f0ff00ff00f0f0f0f0
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfad8fad8fad8fad8fad8fad8fad8fad8fad8fad8fad8fad8fad8fad8fad8fad8
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x5050d8d85050d8d85050d8d85050d8d85050d8d85050d8d85050d8d85050d8d8
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x7700aa887700aa887700aa887700aa887700aa887700aa887700aa887700aa88
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xff50fa50ff50fa50ff50fa50ff50fa50ff50fa50ff50fa50ff50fa50ff50fa50
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xccccccccd8d8d8d8ccccccccd8d8d8d8ccccccccd8d8d8d8ccccccccd8d8d8d8
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xff00ff00fa50fa50ff00ff00fa50fa50ff00ff00fa50fa50ff00ff00fa50fa50
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xffccffccf0f0f0f0ffccffccf0f0f0f0ffccffccf0f0f0f0ffccffccf0f0f0f0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xccccf0f0f0f00000ccccf0f0f0f00000ccccf0f0f0f00000ccccf0f0f0f0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3300ffccff0000003300ffccff0000003300ffccff0000003300ffccff000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff00ff00fff0f0f0ff00ff00fff0f0f0ff00ff00fff0f0f0ff00ff00fff0f0f0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x7750fad87750fad87750fad87750fad87750fad87750fad87750fad87750fad8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xffccffccfad8fad8ffccffccfad8fad8ffccffccfad8fad8ffccffccfad8fad8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcccc5050d8d80000cccc5050d8d80000cccc5050d8d80000cccc5050d8d8
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x3300ffcc7700aa883300ffcc7700aa883300ffcc7700aa883300ffcc7700aa88
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xff00ff00ff50fa50ff00ff00ff50fa50ff00ff00ff50fa50ff00ff00ff50fa50
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3300ffccfff0f0f03300ffccfff0f0f03300ffccfff0f0f03300ffccfff0f0f0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3300ffcc7750fad83300ffcc7750fad83300ffcc7750fad83300ffcc7750fad8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (2, 3), (2, 6), (5, 4), (5, 7)]
def r1sG : List Nat := [0, 1, 2, 2, 5, 5]
def r2sG : List Nat := [4, 3, 3, 6, 4, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519117124612]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

def isoMv_13 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_13 : Lower dom_13 roots_13 goal_13 4 :=
  lower_iso isoMv_13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_44 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_44 : Lower dom_44 roots_44 goal_44 4 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_13

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (2, 3), (2, 6), (19, 3), (5, 4), (5, 7), (23, 7), (16, 20), (18, 22), (21, 20), (23, 22)]
def r1sG : List Nat := [0, 1, 2, 2, 19, 5, 5, 23, 16, 18, 21, 23]
def r2sG : List Nat := [4, 3, 3, 6, 3, 4, 7, 7, 20, 22, 20, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937825796]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x16c327d6
  | 4, 0 => 0xc57cd5f7a7c90e058a1670c087f6a35c59834f45
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f550055ff0000fa00facc00ccff0033f000f0aa00aa
  | 0, 1 => 0x880088330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x5109451084530745136454304
  | 5, 0, 0 => 0x51304
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31f30df90cf2a9cff3ce0cf2
  | 0, 1 => 0x890563
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x16f29f00fffadef21fe90d6
  | 0, 1 => 0xd6521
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd3bc31ecb98739f5947df13970ab5b18435130c2
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (2, 3), (19, 3), (8, 9), (8, 24), (10, 11), (10, 26), (27, 11), (16, 24), (17, 25), (18, 26), (27, 25), (27, 26)]
def r1sG : List Nat := [1, 1, 2, 19, 8, 8, 10, 10, 27, 16, 17, 18, 27, 27]
def r2sG : List Nat := [3, 9, 3, 3, 9, 24, 11, 26, 11, 24, 25, 26, 25, 26]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [29803231249155]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 35
  | 5 => 22
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5c9b384a
  | 4, 0 => 0xfe59022bf27bfa63ee4ae814d8d7dd0cd8b08dced5474334ccc6f723cb9141e8c8c35970c1bc9e2abb0ec59dae28ec0e9d277db19ad1e5af989f25a892b669208a3b784086753f206a5fbd6e69921f46662eab1f64b2e1505bbd968e53f91fdd49f520c8432b029239a061353734731c3366eadc2543baa621b3afde205d852e0d9cccbc06d8a0f202a78ea3
  | 5, 0 => 0xfe59022be0c836d4dfc18511de06fcd5c60a764c9dfa85c59d824dfa9d277db17ce430df7ca810b76a603d986a5fbd6e662eab1f5ca6efbe551e2d114dec476039a06135256ff9442543baa61a9db4f60650cdc405d02eb9
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c00f000ff000f00a0a0a0a0000f0ff0f0000f000a008080808
  | 0, 1 => 0xd0d0d0df0a0f0aa000a005050505f0f0f00f000000f0a0000a080a08
  | 0, 2 => 0xc0c000030303037070707f0f0a0af080f08f0c0f0cc000c00e0e0e0e
  | 0, 3 => 0xf0c0000a0a00002020202c0c0808c080c08f0f0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x114954114804a08a0414c80414a244116004115ec429c834138ed4110064114ec45a8e44494e44114e84390c34290034
  | 4, 0, 1 => 0xe94e44104e44a14fc41149b4112c6411744429d834115e44117244114e44292c34c16e4414ce44115a0411596411c864
  | 4, 0, 2 => 0x11496411d8641140c4
  | 5, 0, 0 => 0xc08a72280453910453938a229c865114e46280472190022900822a8e45148a72288a7891405390682714e45008a7622c45391445391aa229c805
  | 5, 0, 1 => 0x2292c94114e45114e41a88a7b9144581c8a229c965
  | 6, 0, 0 => 0x114e44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe730e0fc7c350b03dff08c403108
  | 0, 1 => 0xeff35fbc400af4ffe3100d423108
  | 0, 2 => 0xe4206333bdff0bc7e39fcc703dcf
  | 0, 3 => 0xe423508100f908c723fcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa73400dffc955f057fea0ffc814d
  | 0, 1 => 0xafb7fff554aaa0ffcbea0fa8155f
  | 0, 2 => 0xa201632facbffffffffffa703ddf
  | 0, 3 => 0xfa81400504a9cda737fed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 35 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 35 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33330000, 8, 24)] (by decide +kernel) (by decide +kernel) low_13

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa000000aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_38

def isoMv_45 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_iso isoMv_45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 7 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (1, 9), (2, 3), (2, 6), (19, 3), (5, 4), (5, 7), (5, 13), (23, 7), (8, 9), (8, 12), (8, 24), (10, 11), (10, 14), (10, 26), (27, 11), (31, 15), (16, 20), (16, 24), (17, 25), (18, 22), (18, 26), (21, 20), (21, 29), (23, 22), (27, 25), (27, 26), (31, 29), (31, 30)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 19, 5, 5, 5, 23, 8, 8, 8, 10, 10, 10, 27, 31, 16, 16, 17, 18, 18, 21, 21, 23, 27, 27, 31, 31]
def r2sG : List Nat := [4, 3, 9, 3, 6, 3, 4, 7, 13, 7, 9, 12, 24, 11, 14, 26, 11, 15, 20, 24, 25, 22, 26, 20, 29, 22, 25, 26, 29, 30]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [34218524804100]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 6
  | 5 => 116
  | 6 => 117
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x76fa8ac46cc5d22263ec75bd5b0863fb0c03887f080a0a08
  | 5, 0 => 0x8d1fcca98c3f6a348ba1c152898bde10852379a084c85a9584a3f5e680a2d5e27ff596d37c7bdd4679ec51b076a966e375611ce66e9c8e10633c2e8e5a0f8ad3588f81a6580113c7579ca5d753f9558e51f0bffc4c73025f4afc8dcb4ac2208648164e5b46b5a48543a1f71141948e293cf96d5539bf9f2638283fc136ddf49735bcb75b3564b4b1316394b62fb772442d24ee4e2b4eb6922b33796e2ae9b58329511f4628febe8f27293f9c26b54792214d178020a768e81e6229a51d85073f1c3abc151b8521741b197ed917433cb016c05c340fd2868e0f6e4dad0a65eb8108a901fd08674b1906a9defe040dee2b03bef123031fa4e002d39cd5003132df
  | 5, 1 => 0xf9f76ba1f82f9f22f8176fe7f7e4b590f4cb152bf333b5c6f1c88927f0c9f530efc2b2ffe95f6109e87c6c5ee77635b0e490b4b8dd417d0eda0a5fd2d96d9faad8f9ff5ed34f66c9ce80680bcb031d2cc9a6a0eec8c29860c59abff7c5716186bf71e84cbe56c6dcbd3be33bbb3ca8e4bb184435bad52a9bba55a6e1b7959930b637cec5b5c0b1dcb3dd2f89b2f02b95b291230bb068492ca3555282a2e153739f13820f98eddf8998c828e89785e30f970c960a9492f514940575639083d922900455688fb6aa818efd13378e71b398
  | 6, 0 => 0x85a091e58508766b82dce69480f7dc488033d1dc8001494d7f95d5887f482aa17d809bfb7b72526d7a04c1c1778f0ba975ff193a752947177365a0166d5a53075e2e0e3058c2679455e50f0853b9c92351f741c54e94281c4c6898454bc946cb4ad7f59e47bdfd5c472e25f743f457c839fbe7e939a987323759a6f035fac7ee3414ebf13333773130b117c6309e3f362e9865bf2d2c60c42bf9d69a2b00d0ed29511f4627b9bfe1266f74b7254fff4b254e377b251e677321c99be51e69702e1e525b981e50a10f1dc87bea1b578f6c1a513b9d15fb06b413f52d3d113bf86710de97a00df3a9c509c6edc509ad2c9f0752e6ef042f0bce0325436800dfd255
  | 6, 1 => 0xffae031bfeffcdcdfcbd77d4fafeadd2f9f76ba1f53d8cc4f414f67ff40e2006f2b12500efc2b2ffef9e4e50eba9b53be77635b0e73aa1c6e6a1530fe05b7550dd7da8b0dc6c9a6dd96ae784d8f0e129d8d3f1efd4201d1ecdfe2061cbd2908acb14aa94c9fd0066c88b7f7ec7d1708fc509e33dc48a5f83bf3b2fcbbe11e82bbb6d5d4fbb3a0fd0ba9d01ceba91efa4b932a058b1b3caabaf59c7e4af19960ba9e72701a86bf23ea322982ba25fa3a0a096d74ea043ca679ee86353992a284c924424438fcc7f99894af979887f5fa9863508a8
  | 7, 0 => 0xea902df2e39fa026b98e8086b762f0afb41bdfa3aacb8ff092b4184b8fd54a877f5dffb962f720363385d7e82f84b7ed258c480e202fbf561e29e5df14e17f6b0d59fc0a09e2bbbd
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8d8d8d8dffff0000aaaaaaaa72727272ff00ff00f0f0f0f0ccccccccaaaa5555
  | 0, 1 => 0xffaa0000f8f8f8f800ff00fffafafafaddddddddd8d8d8d85555555599999999
  | 0, 2 => 0xff00aa00cdcdcdcdfefefefec8c8c8c8ff88ff888888888805050505cccc8888
  | 0, 3 => 0x37373737aaaa000000005555f0f0fafa333333330000ffffcc88cc88ccccdddd
  | 0, 4 => 0xccccc8c8ffffcccccccc0000ffff222233332222f2f2f2f20000ffaaffcc0000
  | 0, 5 => 0x44444444ffaaffaaaa88aa88fffa000032323232ff00fa00eeeeeeeeffc8ffc8
  | 0, 6 => 0x555500001111111107070707ffff005577777777ffff0033222222220000ffcc
  | 0, 7 => 0x5050f0f33223322ccddccddfafaf0f0ccc8ccc8fffffafafafa0000ffff5555
  | 0, 8 => 0x330033ddddccccfaf8faf8ffffaaaa00ff00aaff00ff5500770077dddd0000
  | 0, 9 => 0xffeeffeeffffeeeefffafffaffffffccffffff000000aaaaffccffccffffffaa
  | 0, 10 => 0xeeeeaaaa00550055ff55ff55
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0c50540c0c50940c0c10840c0c28740c0c284406080804
  | 5, 0, 0 => 0xc0c11912a181823015431304484a861c1490d50c5c10112a18b822015430c0a486a86063058550c0c6160aa181952815431304044a86061491150c0c11012a3c18c0215430e02146a8606305895
  | 5, 0, 1 => 0xc4c60524a18b820a49431718042aa4060808550c0c70112a181820a8d43034414da8304042a150c0c11212a80182022543031814fa830404f1d50c4c6010aa0ce010a69430318402a830424d9a5
  | 5, 0, 2 => 0xc0c10b24a1970202b5530318942a860424d8d5580c6010aa1818c0aad432a18042a8604a490d50ca06140aa1818c4e15500318042a86063890954c0c12512a1818c2425418c0a6cd2860630c855
  | 5, 0, 3 => 0x680c1010aa197031849430338042a86041598d50c0ca0522a0c10b126941810a44d2b2060808550c0d10562a0c105626941820215828606085af5040448d34a18605363543030a6c8a83185029a5
  | 5, 0, 4 => 0xca06010aa181bc022552030414da86061493550c0c63b0aa1818c126d5d0372042ab806080b750c0c1126ca18b820a6d41052434d286185028d5180428d34a1818c524941821614d28606042b55
  | 5, 0, 5 => 0x6085c00aa181960a45430202160a86042c28d506085c012a0c112126943030215fa86042c48d50c042911aa1818c2825418c0224d286068808550c0c1057ca181827a15430304cc4a86041588d5
  | 5, 0, 6 => 0xc089091aa0829b1a6943038a042a86180448d50c0c10b12b1018c0279478304044a8606082b15060a00112a1818212c543020a4a0a86044028d5063029234a181010b0d430318159a8684080855
  | 5, 0, 7 => 0xc0c10b0aa181828c25520304158a8606302b15
  | 6, 0, 0 => 0xcb81820a4981820214d4a60c0c62902158349060808960cb818c02158303040490960c0c1014a25832e0608c85600189820215400606088055880c1014a158313060829260c0c1010a75a406060808560c0c1290225830304042c76
  | 6, 0, 1 => 0xc0c10112bd802006080855981818202158303180429260c0c6014a15a206060829b60d2570202158303041449b60018182242540030414d9a50018182321540060630089500189820a49430304042b660c0c1290a49a586060829b6
  | 6, 0, 2 => 0x1810536354303040449a60d3c1820215a706060808560d3418c0215a203040429a6060808512698006063829250c08085363583030414db1600981824a154006063029250d241820a49a4a006080856001818e0215434906300856
  | 6, 0, 3 => 0xc0c1013c25a206040428d60c080851235830304a429b60d40182021583032a30085600080851a694006060949250cb81820a6da203040429e60c0c1010b459c06060808560d4018202258303040449b60c0c6010a699c0606080896
  | 6, 0, 4 => 0xc0c6012815a206060808964c181010a358003040449a5881818220158006063029b506094810a69a586060808960c0c6010a799703040429a60d241820a6d8303042c28960c0c6010a6d830304042ca60018182126d430304044b76
  | 6, 0, 5 => 0xc0c1010ac5a206060829260c0c10524259d0606300856881818c02158003041491a50c0c6010a2580060630a055000c6010a6965860608292600181820acd62062e080856961818c0215800606f00855920c1010a69830318e40856
  | 6, 0, 6 => 0xc4c1820215830304042ad64c1818c0215800f06080855001818216254006060429150c080852435800606082b150c0c15202158303042c085600181011235570f060808560c0c10b0225930606080896011018202794302520428d6
  | 6, 0, 7 => 0x32e060808960018105243543031804291600186010a35400606085855
  | 7, 0, 0 => 0x88181820215830304042896000c1010a6965860608085600181820a6d4303040429e60c0c1010a6d8303040429a600181820a494006063008550d2418202158303040429260c0c1014a158006060808950c0c1290215832e06080856
  | 7, 0, 1 => 0x181010a35530606080856
  | 8, 0, 0 => 0x606080855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf9bff8e7fff0220fe4c0f9819001c6f00ff00338203c0f98f88e3f93fe39
  | 0, 1 => 0xfe4c0883f8303e00ff00ffff9303e6f9bff8e7e03022001b3f067e0f1e21
  | 0, 2 => 0xf00c0003e6ffe39ffcf8ffbe030220f80ff883e03022001b3f067e630220
  | 0, 3 => 0x7f3f77ff9302200003f06738203c60670771c000fddff80f8883e63fe39
  | 0, 4 => 0xf98c0883fffe238f98c0883fff03e60670071b39203c60003f71be630220
  | 0, 5 => 0x1838063f93ffe6f80c0883f9302200640071bc030000ffcf8ffbe03fe20
  | 0, 6 => 0x1b0000000c1c0101f3f07ffff023907f3f77ffff03e706400718000fc18
  | 0, 7 => 0x1b3f07c1901dc6f9bf88e7f9303e0f80f8883fff03e6fe4c0883ffffe39
  | 0, 8 => 0x670071fe6fe238fe0c0f83fff03e60ff00f9bc03fc1907f0077fe6f0220
  | 0, 9 => 0xffcffffbfffe3fefe4fff9bffffe38fffff88000001c6f98ff8e3fffffe6
  | 0, 10 => 0x3ff303e601b00067c6ffc19
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x212ecaabffc9000544c9ebb7b44d55f56ff4133a64bd1a98f8ae95104851
  | 0, 1 => 0xf56240033a76bfb0a900bef7b76fffabbfebee2a76afbabb3614408f3aeb
  | 0, 2 => 0xf56ed412a6bf2baffdfbffe22362baf56ffeb800322aa21224002a63a2aa
  | 0, 3 => 0x777275155100000000121473a76fff567075140036fffa10f8aaaa63eafb
  | 0, 4 => 0xa98f8aebffff2baa9820003ffc9504567054137b64fd5000dbebbf789000
  | 0, 5 => 0xa9830043d5bffae544c9ebbffc900056503517d5bfd04fdcf9efbf7bffbe
  | 0, 6 => 0xabb2400008c184131625013ffc9051fff37557ffc9041544014100036fbe
  | 0, 7 => 0x2126d0b95181d04ab9f8bef7b64bd1a98f8aebfffffffded00003ffcd851
  | 0, 8 => 0x2100106aeff2badeddbffffffb7ae0a900aabd5bfd550a900146aec9000
  | 0, 9 => 0xfdeffefbffff7befffffffffffffbefffff41000327aefdeffefbfffffae
  | 0, 10 => 0x3f73a7ae0a900147ffffd55
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 83 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 83 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 83 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 83 then wireAt i else 0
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
  | 5 => 151
  | 6 => 227
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x612db62360f5265c5fd3e9205928d05d5493a54353178fc150d5d60f4fa2a9644c8ec1674bc946cb4b6449454b5ff34a4975745048fdad4348868f9448795b6a47a3170c460e4bb543f457c841f0a5383d91a65e39857f7238dedaf238b69def381e4343347d1d463385d7e833752c432f84b7ed2e3ae20c2de98aa12da2906d2d36d6a52a4864a4266f74b725500662254e377b2467f93223ecc35e23aea36823485e0421fbe7551f3073e81f16380d1ae126f51979eac61837d44a14fbbb4614e17f6b14c83fdd144dd237137692ce12a81bdc1137735110de97a00df3a9c50c3ac91509d43ae408beeedb087b1dd7080a72740720c4db05bc3f2403113123
  | 5, 1 => 0xd655570ed09a5bf8cf0ca1a9ccded240cc5f4e86c9783218c9061393c7fb08ebc7ce52e1c44a9845c41e0c58c305114ec1754e5abe2b1ae5be11e82bbb751c4dbaecf2ccba53df11ba1b872dba15dfa3b9cddc46b8b44afeb5fabc6cb41bdfa3b4132c90b33dadedb0b83a2ab0b0bd70afda47beae8e567cae7f925cad0c88b2ad05ae7faaf7872ea90b68b7a6d1576fa5e43f36a46ad70ea2f9515ba2ec10eb9ff625819ff28ba39f2bcbd99ece0e1298b3bfd5978b9984974c83a694f7133792b4184b8e4c5ba88d17cb048616f7b3847c77de81b3d79c7477aaea742cc2f3712d821571108a346db928d66c37d5ca684073cb664f053e63d6d0eb623f7186
  | 5, 2 => 0xfead6d16fe8fd6fcfa0a61aaf9b4d14ff89799d0f763577ef45b1e5af39ad299f1e96a9cef28994deec56d5aed608104ea902df2e7580b59e56995aee4f3e0abe46cd8a6e3a94c15e2d8e6bde2c264d5e0ceee61dec144dadacfbdf2
  | 6, 0 => 0x4879f06f47dfadaf451f4b6f44686d62431deb01428d03544188c1e540a5016c3fd137863e4f75373e49a4933c94afaa3b1e5a1b38732e3937f60e72377f2b04361801e6340a509433d80d6532d3405c329985ba2fe39c9c2eb518e42e71161b2cde55712c56ab272c4f21532b5c14482b2489912a7c12ed2610100d25bdec562515df9724daf21d23aea3682200a8ef21c6893b20f514d6205f4d0c1f16380d1e3bac671e2ba0b81e2551cb1d7d0e8f1b2ce8521979eac61949af151773a969162a946a151f25271495c9761463a74f13195c251288ee2a11f81ee9116b79041070a54c0ae759fb0a03e2b5090f6918055409fa03732ac5019d2ee6001d64ce
  | 6, 1 => 0x97069dbb9546424993cd9f949398e02492967d7791c7c61d90b3b74b9069c14a8f5b40ab8d14c11b8ce78f5387cc21bc840e858a839f2b3c81788a917f5dffb97d2e058d7cfbddfb7cab4ef278a547bc776eabe07766c011770f4e3f764585d575ad1971736c0bfb7308fdf9712a8d656f92c96d6f89a1c16ec079dc6e0b898d6bf2120f6b17bd386b0c2b6b6add4a646ad94e756abc33316972d9fb65d90366656abff2648bc13a63f4caac62f7203662c36fa26029e0ea6026fdc56011f9b35b4f406c5ab570fb58e6f25c58af97845865448157f58c90579c512c573d80645606e488522a38b64f6731104c67d2ee4c17dab44bb75dea4975830c49206b6a
  | 6, 2 => 0xd8c959ced850eaa1d8344ba8d6950074d55cb1a2d36f260fd33acc35ceef2316ce52c4facd39c9f0cba2ea2ccb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9b67325c522e6d0c4ba6a74c459b9f3c27848fac13b0927bfe4b3a3bf2b6f74bce62531bbfea7efbbfb5c0abaa62ab4b9e3b15eb9ac9224b799c159b762f0afb74dab72b6ae09a1b53566ecb331484eb32f8d75b2b1ba1eb23d38a1b1ed5575b066581eae3c18a6ae08a91fade2fa2fabb91998aabbcf99aa9dcc29a99b710ca84eabcda5235726a444ea62a252f922a18c6593a0d53b089ff48b659fd341cf9f9ebb499e13164a9d7cd1db9d5a4f729d4bf3ff989ce8d797d8addb97bb74b5
  | 6, 3 => 0xfed8b612fd9f3052fc4bc64afa9d9133f9818a2df80f4001f7eebdabf7c77553f7af5776f6d8a425f62828bdf609668af51082ecf414322bf1e8a254f1063df3eea19148ee9983a6ee3af611ee22fab7ed2257f0ecfb3426eba23326eb523aecea5995a1ea4742a9e9a3dbc4e64622aee5514195e4063d6fe35ec2f1e20eb7c4df5da2f6de666465de17f42a
  | 7, 0 => 0xe269044ad5d7a2ceceef2316c3e14ac6a78f08149dcd98c6974979bd599be9b2569c8b90564c935634b0cb8f2c35619121a8620b1f16380d090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3014402020188058a62100b40852010301c40304204806086090080040101200144024000880400070803408120128804402911008040000002800c01000800c4020000000404051008000210148804402020388058260100800000040908040200018400000108000000000000802000000000c00000011000e201
  | 1 => 0x60880800c510000180202003104040020880800811010001c2020021440400648808000a1010018a202000184040062080104402010501c402d1008804004088000004100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5130c149140e04f38e34c04b2820892070411811440c2040
  | 5, 1 => 0x9a481042051098481385059081606057051593011382595
  | 5, 2 => 0x4418420880838114c27c17936ce78805d44c20171054259b
  | 5, 3 => 0x4109808316108e15e0900423828d390a223382891046283
  | 5, 4 => 0x254c20474531203510a394c34a8480c2848
  | 6, 0 => 0xa1138ca0438e1919d898c98c30410204804606608e102111
  | 6, 1 => 0x62d86c386b1820106b10122661805504e048451ad1a85969
  | 6, 2 => 0x51615a18bce20556ba0406a218aee20138298430c301183
  | 6, 3 => 0x866045081391a0c99106bba6104982ac2104c2ba2ab44118
  | 6, 4 => 0xbeb0914440c19e10a860111519808144e0a612bacc384450
  | 6, 5 => 0xd83021081281261663af9a65441440ab10111833198c10c
  | 6, 6 => 0x68084ba860e441c4c12bacc4680abad10c8869303461384
  | 6, 7 => 0xc081
  | 7, 0 => 0xe10438e10e38e38438e38e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 4 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 116 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 116 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 117 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_46

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_54

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 2, 3)] (by decide +kernel) (by decide +kernel) low_58

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 4, 5)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (1, 3), (1, 9), (2, 3), (2, 6), (2, 34), (19, 3), (5, 4), (36, 4), (5, 7), (5, 13), (23, 7), (8, 9), (8, 12), (8, 24), (8, 40), (10, 11), (10, 14), (10, 26), (10, 42), (27, 11), (31, 15), (16, 20), (16, 24), (17, 25), (18, 22), (18, 26), (21, 20), (52, 20), (21, 29), (23, 22), (54, 22), (27, 25), (27, 26), (58, 26), (31, 29), (31, 30), (62, 30), (32, 34), (32, 40), (33, 35), (33, 41), (50, 34), (51, 35), (36, 38), (36, 44), (37, 39), (37, 45), (54, 38), (55, 39), (58, 42), (59, 43), (62, 46), (63, 47), (48, 56), (49, 57), (52, 60), (53, 61), (58, 56), (59, 57), (62, 60), (63, 61)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 2, 19, 5, 36, 5, 5, 23, 8, 8, 8, 8, 10, 10, 10, 10, 27, 31, 16, 16, 17, 18, 18, 21, 52, 21, 23, 54, 27, 27, 58, 31, 31, 62, 32, 32, 33, 33, 50, 51, 36, 36, 37, 37, 54, 55, 58, 59, 62, 63, 48, 49, 52, 53, 58, 59, 62, 63]
def r2sG : List Nat := [4, 3, 9, 3, 6, 34, 3, 4, 4, 7, 13, 7, 9, 12, 24, 40, 11, 14, 26, 42, 11, 15, 20, 24, 25, 22, 26, 20, 20, 29, 22, 22, 25, 26, 26, 29, 30, 30, 34, 40, 35, 41, 34, 35, 38, 44, 39, 45, 38, 39, 42, 43, 46, 47, 56, 57, 60, 61, 56, 57, 60, 61]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [58545002906377]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 2
  | 4 => 107
  | 5 => 1738
  | 6 => 2550
  | 7 => 844
  | 8 => 193
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaa3d7d4ba1516daa
  | 4, 0 => 0x9b9b009099d3464293c6528a908496888e18c7f68deedc218cf7320389cbb6668840bd39873c89cb849113d9837e109680a01ccb7bfaabae797a36e2760173c973af7c70719038e8712ae30770edc26f6f62ad9a6b2a115663aefd985f274e605c46ab325a664af2538a0cc75248831e4fd775684be29d394bd2e8934aa9690647440e8b424ef6c541c9833141615c493d7866033b56072a3a47fdd5382042af31c8b1042d09acfb2948cacf2377a29522edc8b3229e131220096a251e48001f1d91e5fb1d19408a1af28801164893951476ec5b139191870fecedc20daedf45092ff2ac0880a6c60789c8f70659943805fd171e03fe9b70038ae07801574e8a
  | 4, 1 => 0xfc2b1597fa4895dff034f8b0f02f93d5ee4edc26eb89cb41ea761283e9c6e8f3e8604aaae6a4e384e0c46f57e02db6f0df6426bbdd2eb8e4da4c72e0d8ebd98cd87a1145d45ac7e9d3ca09a3d2ba29c2d1046623d04c1e6cce59356ece10ff80cc917b20cc1d071dcb0485d7c70411afc6d6c77fc6848768c2a57944be0c1a24bbd494ecb3e6aea6b17ac08eb16883d9aee53f16ac7b39eca0677bd89edc8e5a9d51e91f9beb48fb9bc1b344
  | 5, 0 => 0x819883c07b6279f079c423a076787c6072ebf210729168a071803cb06c9c38906ac9072069d47b30694b8100683192406795dbd06609c0706486bce063b4c0906378307062636ce061f122a05fc0fa205c88e4105ae944805749074055df5b80538d39104dea6bb0483a7ce045196380413b2ef03fe9b7003fb2f4403f6343b03f0d9a903e69bcb03d1137303bab54c034f8582032e2ac40317779d02f87c2202ed309202dfce7e02adf530028689770256ddc102020c2801d90e7201caa5b801c4b0f401bd825b019e105f0191a12e0121234e0118c95800fdfed900e8cffa00dd671800cc89ca00b5076f00800e8800790fb2003e0350003566ac00108251
  | 5, 1 => 0x120d79ec11c8d24411b746c0117e9f1511770dd0111439eb10df14fe10a16cd2108bc1611080544a106db80e105054df1048f03d104590ef0feba42f0f7d61960f7a9ad00f773fef0efccdee0ef75c090ef066a80ededc050edc71150edb14210ed6fe910ec6077f0e9af4340e8c51fd0e78848e0e6ab3960e221c5e0e1307f30e0110d00dbb41ac0d74e42b0d4bdef70d4a04b40d0df5fb0cfd3fd50cadf8070c00c36c0bf576dc0be7b8ef0bda4d470bc8ce770bab13830ba928690b1cfe660b1ad8a10b16e0a00b13d7a80ad23fa40ab731280a4367e80a3549a20a06f2ca09fa183409d0f17a09b0e0300929cd7e0903a85608c93f60087f2843086be225
  | 5, 2 => 0x1a3d592e1a3bc8be1a38c7951a3486fc1a2bfbef1a1ab6e71a1a34d31a13045619f4676a19e8c82e19be5cf219b3cd0919a8d03b19a3b26e19a0c5f9198b3cbe1985e30719856b88190c5bcf18fd385318f6ada318c5ff6b18bf7fbb186faace183bf0361822f296179a7a0c175f3631175b7529174b5eeb17092b4716b5607d16b4040e166f327a1669be251661c1fb15bd9a7415b7920415a6c7e01598176b1595c327156b5b10152d3ca8151fa4331504e48614e475a114bb34ce149a38121426fe7f13c6851913ba493913b134a41375b47013549ec9134e434d13232bc51320f8a712f1fa5712e905f212a46c7a12a29d5512983ae31219dcb012151d28
  | 5, 3 => 0x233cea69230ac0b7230a6ae622f1d4c022e0a97f22c3122522a122532270c85422637182226037c222333e65220fe28121fc9ecd21a6d012217896cc210a64b1210447f420f2006b20cd6f9420c39c3f20bd04a220bb18b22081a2a5207ad0f4205a568d202ca78a1f5eea0e1f439ccb1f31c26e1f20cc851f1a80001ef12afc1ed5a9d51ed12b9f1ec260d31ea4c5de1e3ee18d1e360a8d1df3bd8a1def22311de4c1861dbfbcd41dbe25e31d604dcf1d59bed21cea916a1cd5d9891cd3537b1c6880fd1c38b7b41be2058a1bdd9cba1bdc59451bb689051bb624e61ba117ea1b8637381b7d1fef1b4293861b37d63f1b0cae3c1b0656da1af2218d1a8e315d
  | 5, 4 => 0x2deb85272de678f02d9bc6cc2d8f68092d76e7192d3deeb82d25e6492d1ad20b2c978c122c332e8b2bef7c2b2be0d3b42bb61fd02b86243c2ac4ab4e2aa747872a9bc9c82a7eb25a2a7553a32a6c60742a3897fa29f8845d29cf8e9c299893882978057c2962c9ad2942024a292246f6291c3d9728f3c70d28d2b90e28a586cb28678973285c694f282c0dd627d9853827d380e427b2cf7a27b0b546277b8ad72759769b271006c827078d5b26fda28a26df38be26c064af262f853025b60c3b259d064c25888afa257296f425719a3e2539bac4251de9dd24ec5de524d954da24a2852c248e85d12437132c23ef9fa723deae8223bf2e47239f8c062384edb1
  | 5, 5 => 0x394a86593941d5c439145e1038e6672b38c33ff538a10a673870b0b738614eab38375a1b380f1fb337f7086f37adac48378cf104378c24be3766042f375387ee3712c390370b682136e0a7c836af0e8736911f88366afaa2364e67ac3629825235fda22335f82b2135b6b10035b4892c359a856c356e7b1234ba084c34997a983434c689340aa28e33c8558b33bca1a8339ed3fc3367474532fe34d632fc382e32ceb72f329897e33292e0a732521ad832497b5032331d1931dbaf5231b442363197774431840c4e317d3a853161f80c31497d03311c251330b6d76330919ccd30861b1b2fd1d7f72fae333e2f966e442f8150522e916c552e4442cf2e1c2d17
  | 5, 6 => 0x41592912410d85b040f17faa40e0513c40bf45ae40ba1cd3406a8536405c44bf4035995f40058b343ff417c43fdf515d3fbb74b33fac2ed03f8053fc3eef32ab3edba8323ec654ac3eba5cc03ea5edcd3ea5798d3e6948613e2112733e168fb53df5e4ec3de034603dd9270f3dd362ab3d635d343d1e89223cf4bc993ce5f2243cc872ea3cb84d123c9a043e3c8f26583c7bbc643c6f150e3c6a9ad63c1328313bf32a443bcc05403bc1dd343bb3e9933b838f843b55a4843b3b887a3aebda5a3aa48e243a745c7d3a728c6f3a6b250e3a069e6039deef7139d8b3d239ce276539ae119239ab6428399938dd399259b1397a19a139761a44396ac550394d8c14
  | 5, 7 => 0x4ca737c64c961d514c7201e74c6705194c1c8fbc4c16798b4bebac7a4be6b7934bdaee084ba9a31e4b60395e4b4cf7104b2c1ef14abba84b4aa101d14a9169614a3eb37b4a0949d64a092f1149fff82949fa531849e8050549d02326494a946f48d34fe34887e2fc486063f048460a2247f9e15447b0e4d5475fd5054744ede247440e8b4736cd6247283174466f6982464bbba2461120d3460ff3b245ff0aeb457b4f4845311c19451f1b0d44db1a3444bc6cc1449192024473a117443e3e65440b80c74402d1e343e5c31943570ec342deff8142c7f4eb42c024eb42a9d90d42a932d642a262a2424d7138423a15e341d4996241c7094941bbc587419426e4
  | 5, 8 => 0x55c4771f555211b8554a5cb85521a66054b04f9f54abde6654761943546d95b654196a5353fb6f7853f4d24a53d24b9b53cf3f4953c85c3d53b7729453a4d5fc5381d11d53617715533fd783533905d25311671252f998cf52edbdf752d460f4529c678a52928685525742e25254978551c1ae3651973e8a518cc8f1518095b15170a2e751584b8151581a58512fd809510c3bd650c1b76a5072116d50400fb8500d18d350074bef4f52aa5b4f3761e34f2f9cf34eea53434ec455d24e9e86754e787e524e74bde34e6e8db04e470fa74e40ae614de93bbc4dc734bf4d6eda424d6bcd9f4d4c3da34d3c6c0f4d2345904ce1f7da4cd078994cbc93764caa0a6b
  | 5, 9 => 0x5ee187fc5e7454ae5e6ae99a5e69a2585e4ad8505e1511a05e04fa1f5e008f6b5dbb456e5da52a705d92cc825d24057c5d03258c5cfb47d35cf47f4e5cf42aa95cb82d605cb6b93b5cabb2f15ca462595c4de8755c2053a35bda4f925bcab17a5b8f43375b70f0a95b4e91005ac77c3c5ac235825a91b5c25a881bae5a86c7975a734f405a7152af5a4c3aba59c62c675970581f594d6aeb594886ca593b07fe58fccf4458e3830858d066e158a61226589edae9588ad1c9587441195830cbd25830307a58239d0e578d1f6d574f53ca570682f856f5480a56ef676d56a451c4569671c5568413d75666eee3563b315b56159cea55e5bb6955dfc08255c89fc4
  | 5, 10 => 0x689269bd687d9fc568708b95686d0eaf686c8550685e38f0682abec167ed8a6467bddaef67af158a67ad8d7d67783d2a676d534a675a4c3a66e0d3d76657aa796615a9ce65fb0f2d65c550c165c4714865a552d4655115856519edd164fbfa0764be8acc64ac8d9e6498edd3648341bd64802568647032f26411380f63aefd98638454fb63523383634c75956334ec54632f56b562bc147e6276a4c861e7434a61dc0d2e61d35adc61c41a0a619737f5616d4ea26169788b614e43d0614198be60cd4f0f608e2e2660450ba3601bf7d46006f96c6003adba5febee535fceeb195f7388535f639d685f412c485f4037d55f38a1405f3625245f06f1235ef9ff09
  | 5, 11 => 0x707d26b7707aefee706480097028432970274bdb7021921270072e876f98fc966f5df6286f5935486f58391c6f48f3166f2a3ff36f0736e56f01c52f6ef76b196eda19186ed15d0f6ecc67df6eb1681d6ea007926e7750916e768ae36e72cf896e6977e36e5390096e4dc5296e14c3896dfe228a6df9bd586dea7fef6ddb9c206daf48216da08c246d8c3d766d709ff36d62c3026d5de12c6ced6e2d6ccc61b86cc4d33e6cbfa34a6c8481db6c7be7146c13cbaf6be9d71f6b893e806b8537296b63b87c6b5f3f456b4f05676ac6c8ae6a9e83816a897c186a4b25e26a4a599c6a402bef69e253db69b0e02b6994d11b698033ff693f8d6068bbd70168bb4ef1
  | 5, 12 => 0x7a0c8f1479ec6f0279c6185b79c3d9d679b187ef793b8a1d791513f878ea5ef378cf55b178b8c70b7858aba37838389b78199fe9780e4a9b77cb72c477ab1598778705b4777ae777775f609277123a2977047d6c76fd69a276db35a376d2f00576cc816776a82fac76917c85764a87b1763282867615ef9075c52a077570fa627563165c755d945f750cdb35750ba616749ed7f5749d722d7492ce40746c99d77459ad5d7447b7a073fc68a873b80838738fdd6f732aa6057308f9de72f4bd1072c3c0127292db1b7262dc9c7211033471aa0e607178919e717055e471670e3d7163db387158178d71297ff0711088a970a6e24c708841077082cfc47082272b
  | 5, 13 => 0x83f852258383f57c836e0f6d82b1bc30827a98868276d2d682500393820db27682083e218202db1481df04f9817c8a0d817c5a338152e7fe8136b3308132d5978121574680f50fea80eee91380d5c29480d50d9480a7709a808381688078f4fb805e14198032d6fa80320d1a8023cca3800301917fc57e7b7fc26ade7f9cfdef7f8ead777f7e63747f162f3f7f0c1c417edada4c7ebf78a37eb3e81e7e927c7d7e73816a7e6fee807e2718977d8167d97d6752407d4463107d11866a7d080aae7c5fa40f7c5f56c27c45d4c47bfaabae7bf783bf7be7fcb07b7b71777b73c6117b6bd8b27b1399127b128fd57afc90ec7a9535ce7a8e659a7a7a10e77a57d9be
  | 5, 14 => 0x8c2e8cfd8c261cde8c0688ba8bde016f8bab1a808ba462108ba1b7e68b95fe9e8b4d7a0d8b3c5f988b029af48aee65588ae5c4778acc4db58ab081178aa469b28a6ab5ad8a6613e08a29adf38a196be78a16d1368a03d7a3897aa0458976298f8954a6a38954006c893ff03d89048ebc88f83ece88c3d62c88b351ee8882abfd8869ba5d8862cca3882d927f882c12b087d737b087923a13876a13448756dd5d8737d13187344e2186b3545186b058ca869d30ad8645d05285fcdb2a85f2852585bd1345859a00418568a0998568527b8550bb63855047238542d72c8531446e850f24688500b990849bb84f84905b028483f4a5844afdcf844376ae840e2aca
  | 5, 15 => 0x9613d39f95dce39995da6a8995c432ca95a74866959524999549540b94ec183794eb7bf794bc793f949f8354947202559471390a946e020a943e501f9427ad6994155687938c26179381206d937efa789367610c9303475592c14721927e97ab927b75a092714ad3926841c49261a8d89233eec3922d275891fd5554917edce79133fc5e90b74f9a90a1ad1a90790a8890635f4e9051d2d190303ee88fd5809a8fd439588fbc2fc18fb25f878f8e1fa38f6b643e8f1a323f8f003c208ec45a8d8eb7e23c8e88e6588e39449b8e0e978b8e0a241b8de76b338d81f1cd8d46508c8d21433a8ce76ce68c928fbf8c89d70a8c7aecfa8c7267c28c710f2e8c5998ae
  | 5, 16 => 0x9e5b98389e5100859e3b8cef9df2a8f39df09ad49dd8f02f9da4baf99d8744589d65285a9d228c4a9d19bfee9cf20a649ceba6a09ce923349cdcce959ca70bc69c6f15099c6dcbf59c1f8bb39c17a7a39c0875199bcad4399b7057f39b600a819b38788d9b1c6dce9b18634c9b147c1d9b0e10769afc7db89acac04a9a4fa3929a3a69979a2b88289a281c8999ad8c3199a73606999a539599794300994bfecc992b8a22989553e19883859f987a311e984b6ad7983af53e9834f42d980eebff9808352797ebcda197d3b249979cdbb897815158976ac27c9759fc2697501d9f9749dd7c972ff33a96e7695896b6ef5196b1aae0963932e0962921cc96273813
  | 5, 17 => 0xa736a690a6fb862ea6e43e30a6bb76e2a6aadc65a6763d16a6378349a6307e96a626c111a61559a0a5e63920a5e36ed6a5c48437a5c38038a58e6378a589b30aa56ca761a5510ff9a542b5eca50d93aca4e21ea5a4cad0daa4c381eba4b864b0a4a49898a4a12cdea478919ba44d2433a425431ba3ffcea7a396d724a39672f0a33b5b95a310732ca2dcbcf7a28333dca2807eb7a271363aa263e521a2636a0da26290d4a22f9f84a22682d7a2176a26a1d2f094a1ad2d5da107ac6da09feb31a094d6f3a0640972a05ec102a04c8031a04938f3a036fedfa01a57b89ffec7b19f7dd8289f7b34779f43acd89f3a1bf29f28986d9f1635809e7afa5f9e7945b2
  | 5, 18 => 0xb18e22c9b18e1b0fb17dad81b1721cfcb171ff3cb15f4ff2b12b43cbb0b10bc8b064a99ab025871eb0122113b011d4d3aff851c8af68d58eaf5d665daf2dee7baf1dd8edaebef2fdae47b2d2ae154d0dae1547e5ae0a503fade96c69add91467ad732664ad658945ad536aacad4bdf35ad4113caace448a8acd8ab71accf3dcaacca289aacc790fcacba5249ac7d1815ac43edf2abe156e8abb8b30baba893d1ab93b074ab920ec4ab373fbfab263cd2aabcabcdaa8db2a7aa8bf8b8aa86baeaaa5aacb0aa453a92a9fa11eea9db0db4a9c2b24aa9abc995a9996a81a977a70ba9589adfa9237766a8835ee5a866b3f5a852fe3ea820350ea812b4a8a7b4696e
  | 5, 19 => 0xba24f77eba178c3fb9ffa3deb9fc1595b9f2a5ffb9d58997b9d370e7b9a1cbcab96f9049b96e8da8b96a3187b965b4bbb961193bb93b9059b8989330b857f711b84390ddb7f891d8b7d5d27fb7d04dcfb7bcbe0cb7b5fa6ab7b51b19b759ed2db704ad72b7023237b6d6f163b6d2e5b7b6cc5fa8b6c4f186b679df88b64c1488b6480145b5e8ee7ab5dc0f11b5ca75abb5ba012db5a7c9d2b570bb94b56386ffb553806fb5056502b4e26467b4e1e71ab4dc50f8b4cbe754b4c672ffb4569242b43a8f11b428c1acb3e48a1eb3d9500cb3d649a7b39dc849b3306425b323e0d7b2be9945b2bd43aeb28d5750b283b359b20ea662b204dec6b1faeeccb1ae73ae
  | 5, 20 => 0xc594bd0cc586a504c5666e43c50d4632c4e1636bc48bea16c469cc9ec45d1226c4449222c3cc3fd8c3c21d0ac3b9f251c3b97fd1c3a8b8f9c2d1ee2dc27a649fc256b8a5c24c5481c24561efc22a68f2c21f34c2c216a648c202d42ec1d626f3c1c1148fc0ecf8b1c0d68389c099e9eac074235ec05c5585c0179fd4bff05b26bfd74ebebf907e73bf17cd8cbef0417abedcba03bea3fc54be9818cbbe5a0461be4f7404be3bad6cbe353d12bd5b1247bd3c4a1bbd33792dbd2eda24bd2645ddbcf83110bcf18861bcd2bf0bbc94d3ffbc3500e8bc345e6dbc2453e3bc074b6abbe2fb86bbb673acbbab98cfbba5cbebba956c8eba62d5ceba5fe49eba286718
  | 5, 21 => 0xcf675e56cf3ab38eced36c50cebd867ece681e64ce5a947ace4b800fce481ef7ce3a33d6ce133b0bcdd1abffcdc8e691cd9c9446cd689990cd0dd870cd0c7b0dcd028a6bcce67023cc8b864ccc32a747cc04d6b1cbee7108cbeda4c2cb752dc3cb2b74a5cb0c792aca5f2227ca52c3e2ca47a947ca1792d3c9f29d56c9ebb50cc9e9584cc9e0f3cbc994ac7dc96fdfbec96adfdfc94bdc41c925661cc924d608c8fbd10fc8ed9469c8d2087dc8520058c82b34e0c7e30673c7aa0715c76571cfc7598befc72f6de8c72cd33bc705d362c7048260c70411afc6ff13d1c6f460abc6ec3f18c6b9603ec673634ec62df7ccc62595eac611cf3cc5c90e1bc5b5296c
  | 5, 22 => 0xd9d4d94fd9a1a9f5d99d5cf2d95b78f7d9428e8ed91c1869d8f31206d8c6bb2ed8a822ead897e88dd893277cd82adc3fd8165173d7b8795fd76a8162d764639cd6fdb9d6d6ca9258d6be0385d6aef13cd6a23641d65475c6d6361966d615e711d5f69db2d5edf43ed5bdde6fd5ab09b6d4edd462d4dfdb46d4de0d5cd4c8d18dd4a25bc0d459ceedd450ce6dd44753f7d4214a56d40b8eabd40973e4d4086acfd3bf108bd3ac3a7ed34de03ed31bdcc4d31502b8d2cb2e30d2c6e0b9d288cf05d1f62b34d1c4dd38d1b1d866d1829992d1375b57d1178d1ad0fb8442d0f99c2fd0d12acad0b8cc66d0aecfb2d074a835d0341ec7cfe0c128cfbfb541cf9dc5ff
  | 5, 23 => 0xe2717001e2616f55e24abbc0e246afa8e21bf28ce20ad817e2086472e1c7ca11e1ac23cae1961c72e1801f27e16eb0e8e16597b4e15b355fe131f89de125a368e11fe27ee104c063e100eb0de0fc145be0f390cee0e5372de0af45b0e0ae8ddbe06380c5e02f9519e02ad114e023be23e0140815dfe6379cde675facde04c9bcddaf8330dda9c02fdd9236eedd61bce7dd4be785dd3235e9dd2c47b8dcf69789dceeefcedcc930abdc85d3d8dc39272bdc35dbe9dc26c93ddc24d675dc20a727dc1cdf43dc16cfbddc158cc6dbb5980bdb8e0172db8275e8db5f8718db5e169bdb4a50eadb4a055bdb24818ddac6c473dac6a979da72a0d7da40db40da13baaa
  | 5, 24 => 0xea25f723ea05754eea026d81e9d911f4e9d750f7e9bb40c2e9b11646e98a49d5e9735179e94fd197e9381466e93763b2e91f67dce91990c2e90d5e6ae8f074c5e8e2e30ce8d8f26ae8d79947e865feb0e85951a7e84a491ce82f8886e80b3e40e803a7e2e801592ce7fdd7cbe7730718e75bd33ce73fa489e6f40689e6f38594e675d04ce6014adde5ee48f5e5e41fd9e5d2ee84e5b75bcae5adc104e592db8ee58d5a86e55661f9e544ae95e52d3d92e5247c40e5241348e4fbce1be4713596e4707592e46ca88ce45e0babe43c5cb3e42817c3e41d84d0e3f72b9fe39cd7fae388bc34e3879c2be3264c52e318998be2d9fe56e2d055f1e2cac8aae2ac5714
  | 5, 25 => 0xf1e4504ef1aa3b68f177df0af1564da9f155aaadf1318880f0e15728f0bb3699f08fcd20f0853c0ff067f5faf05d0974f056e2e2f0475103f0461c5df02274a1f0116fc5efed0f02ef860254ef3e6fe1eeefb7d6eee99bb2eecb02a4ee81cad5ee80b534ee7cbaebee69cdadee6400c9ee5f3704ee597172ee0f3ab6ee04858deddae41cedd15e0fedb220e2ed664478ed48720bed45030ced210aaceca8c044ec91b07eec738d90ec32cbf3ec23e999ec1774f7ebf08f8aebbe9c58eb9dc131eb884f83eb6e4f81eb4ba300eb320400eb2ce0eaeaf7f1c9eadc7627eabddda4eab72a76eaa52ce1ea9654d6ea776e8aea4b8de6ea3d2191ea2d2ddaea2c5c8c
  | 5, 26 => 0xfcf5b533fcce0554fca78d2afc2f0a48fbced34efbcece26fb9767b4fb69ec38fb17eed3fadeef51fab8b23bfab68eb3fa81173dfa2c85f2fa26d0c5fa17c0cdf9bd48aff9aa73f6f99af8cbf95c342cf90e0da2f90cadedf8d0041af8c73236f8bfcafff89d1501f899c6c7f841e664f840412bf815afccf81432f1f80f8f2af7fd313cf7de327af74cc3c6f71b4704f702c700f6ebaad5f6c997a4f68fff4cf68051e8f67e0e60f66869edf5f62365f5d8bc11f59d8882f59cf65bf54d9aaaf4f28068f4c0157bf451d1eaf42f4b69f42103e0f3dc8563f389cbc2f37d0679f33acb9bf32ce271f2ae9004f2a2d978f2a2be7ef27d082cf206aa74f1ea8948
  | 5, 27 => 0xffd9b1c5ffcaafebffb13c3bff49bb2aff3e409fff1d7a74fe18ac7cfe12602ffdd5f12dfd16789f
  | 6, 0 => 0x63b4c090620a88205f932aa05eb4fbb05cd798d0586464405775a3c055552ec05493664052069f604ae0146049ebd7e049b73b5049ac5ac04916606042f31ce042dd0c90427253903fe10b503ead69d03e69bcb03e5b02403d2e93f03ac2f4403a447fa035eb856034f85820336a742031bdeb103082fdf02eb029002ba0c7702b88b2c0294236f0289bd91027003820263396802632b71021ff7a8021a9b68021979c70211553801ecb0da01dde62401842903016e59ec016c8bc00166ac8a015b7fa20131d96a012926e3011b1694010bde45010b11ff00e2a7cc00c9a85600c0557400bef81100bdb27600b6bf3e00b5076f0073d8e3000922430007cb2d
  | 6, 1 => 0xcbb5ad30ca58f0a0c4d766a0c071ff60c04c0da0bde39740bcc5e790bb745ba0bb5c11e0ba42bbb0b9a38620b8e1a250b877a310b80a1bb0b7b378b0b7269780b6a47640b5a5c640b5386a30b4d01d40b19e0970b17b01a0b16e0a00aee68510aab69370aa184240a9baf5a0a976c2d0a616e400a3697b40a2361930a1fc1dc09f09a3d09e8966a09d85cb509c8c52209c2082f09847875096db1790956a12009200de308f28b6508a3faa9087b446b08583f8c0819883c07ebea7807e4a72f07c39faa07b9f92d0773b52f07563ff407470bfa073df71b071ec6cd0718a0f4071683d806e38aef06e24a7506ce59c806cc72c706a60dc9066f3d1b06403f1d
  | 6, 2 => 0x12e225e012c71acc12b2e46612b2c5d212a29d55129632dc1292989e12903a68127734461273f07c12653fec126371f2125a7fc7125701f1124c7aa412456d53121a17331187bcd71162bc5c11335c80112e7fa7112e7a8710f25a76109e4c6e1095543f109297e2108f9943108c9b1e108261371072d6bd100d92fd0ff13cfb0feba42f0fe61d250fe0e11e0fe0269a0fd946410fd46e720fb7e2620f8d77450f7f871d0f34f2ec0f085e6c0eed31fc0eaa77a60ea8687c0e7714730e5140de0e3746140e251ddb0e107f430e0bff000dd5a7640dc26b870dbaddb50da9d9cb0da9c33c0da2053a0d3c2a670d213aee0cf790250cded6470cce956d0cc5389f
  | 6, 3 => 0x1952323e192c3b9f18bbc91c189cf0f9189552f718878fc01883f95218721d1a185c238d1829766b182829781824192317fbb4c31797ec531773a03b1772969c173f3a9c173c0ad4173a0f09171c4ba81715791a171077d816f4d5d016bc04ff16bbaf47168c7b5a1685fcbf168442871673e28e16550af5163b80b71631adbc16150a9215fd38c415c16f2b15a778b415955744158ffd58158f8ce1158b354715096e8c14f569fb14f22f4b14e475a114c1fde514b87be714966dec148ed251148a4d9914420c2a1430fa3d1426d2741407490013dd4e1813cb503d13c6851913b2dcf5138427ad137093c6136fd193136908ce1349a41413146443130b30ba
  | 6, 4 => 0x202215df20041afd1ff86cbb1fdcd4ee1fc7ff7d1fa40ba21f73713f1f6b182e1f16d3251ec7cffd1eaa6ecd1e9bf49c1e76ad001e228aff1e00c0001df506841defe1c61ddf88b91dd874271dc7290a1d8ad3371d895c3d1d4383a71d437d1e1d25ce7d1d23c33d1cefa8bb1cbfdb6e1cbbeaec1cb250661cb09ea61caa6c561ca40fef1ca2f1c91c9e8aa01c9439be1c8a164b1c79a8531c7788ba1c68627e1bd9d4f21b805cff1b73329b1b628d671b5109e91b2970cf1afbb0761ada08e81ad8bfe41ac38b781ac08b121aae00e91aad32781aa6838d1a9dbc1b1a98a11d1a621bd21a4875391a2829dc19a0c5f9197a1df0196ca7cb195c3283195a79f8
  | 6, 5 => 0x262e85fc2624a9bf2615608e25b9277825b3a06e258565ab25800b3c256fb2a8256f718f251ebc412512effe251052dc250be439250a7c3f250827b124d954da24d5e1b524a84be024a5eef4242cf5822407356d2402d8e523f7880623deae8223cf626f239f8c062396bf5e238860fe2387c74b236c5027235ad8c0234a1d2e232ca7f3230c133722e59d12229c18b6228d80b72281e1b822790d9521febd0121f9486221f0477221da7ba121c1b7ba21c1026a21adeb97219eb09b219ccc532195658e218455272160e0e021077ee620f7801020dd0a7f20d8513a20cd6f9420adc36c208ae14d2078ec80206a7103206932a3205b3d482055704f20442d82
  | 6, 6 => 0x2e48a9d42dd94dc92dd59dc32dc520552dafce662da7931d2d9c19cd2d9a332d2d674a4c2d656f9c2d4d75cf2d3a6af32d22584c2cc747292c9e12ea2c8ece1a2c7a51652c79af3a2c65d56a2bd7711d2b7ab58a2aff40ca2ad993412acdc4082ac599042ac4dd8e2aa32fd12a98c5392a8edad72a7eb25a2a3402ce2a3270252a1cd4a729f455bd29f2112629eca77d29e266ff297d75932936d7e32913783028ff4ae528edd67728e4a9cf28cdf82428cda42228cafc2e28949bd12893247a286bae48285e44bb285c694f283db369281b7353277a93ba2776c0fb275354f4274cf4c22739023726e771a326e38c0b26b3139626a33f962674db862656b6f1
  | 6, 7 => 0x36a3e502368468e8366a724d361ced3435e6234235d644d135b4892c358ed7ad35784155356b89d734e4566e34d3a05234b07bdd34a81761348fe41c347f06ce346507b13449d9c13445c054342ac09e341068bb33df397f33dd86df33aa067633896be9337d2cef3374f41c32f9519032c616a232896e35327ae4c0326a46623257dd843248766f3237b82c32278bb231eb729131e3512231c4dd3331c1d5c7316539653159de7330c32eab30bd879f30a1a2193099463f307235f82ffd3a732fe7c2422fc010772fb59de92fa395fb2f9d65282f8b01312f8150522f4a3dd82f3939502f0df2ea2ef6c5b22e9becb52e97c44c2e62d6402e5cd12c2e4d9c45
  | 6, 8 => 0x3d699e153d635d343d5c20413d59e4383d4f2bbb3d36f5793ccc59643cc207ee3c88f5ba3c86fa003c79b9243c36d9093c1c42523c19d3c13bedadb23bea88933be6efd13bdd15e13bcc05403ba8dbb93b9c17f83b8d81643b835edd3b7f3dcd3b6df5ba3b66c6523b65c2663b49d93e3b3979493aec3f8a3aa6d8233a71dbc63a662cc03a5f070d3a19459b3a1474d23a057cbf3a02b04939d8b3d239cd38783993d504397ff691397b0b453947bfb138f5515338db9f453894a9e0389123bf3881a01038539bfa383eca7d37cfda1b37cc404a37b8bbd937a7feea379d326d3794bf693789c6cc377c4b01376d32503747292936cfe6de36b9c2fb36ae0c80
  | 6, 9 => 0x43f7427f43f1915e43d818c143ca3c6c43aca92f43a29d3a438574f743673a8343465f5c42cbc7db42c47ad142ac7fa342a9d90d42a932d64294fe544292a350428986ae4278848342694c34425dbd86424d71384246344541f511d741d9ea7941d4996241d434a641c584f741bd063e416590cf4159b47141477d9d40fe5bfb40f2bfef40bfbc0e40a3933f4093dc42407e47224071ac7e4060750b405720a040420def400a51a340058b343ffe4e413fea57f03fd0aa273fa5fc253f9bf6fb3f9b02bc3f8cca4b3f187a743ef2d9693eef32ab3ec2f5b83ebc05113ea5798d3e987f773e3c30303e2c42153dd9270f3dd525003d92eb933d890ad23d6bcd8d
  | 6, 10 => 0x49ef41bf49e9865649da808649d8a20b49c7879649afcb724996292b4990573b497c16ed490df90748e345654892d700487d65b54850d55148414f554840d441480b69cf4802432547fc23b347ec82ba47d97b8347cc96e247c00a9247b3725c47a6801e47a5b9b6479af25847824ec0474a6e6e4747b942471b85d24702cc8646e63f8146db83fd46d375ab46c8ffe846c7e526469b82f64689851b467801ba466b01db4665616a4605bd5c45e8306645e2f8af45ca985a45c79a2c45c0ba8e45993484457b4f48457282a04544c336452b69ee45298ad4451cdad044f465a744c43e7644919202448ba29e447fa3b14473a117446fd695446276e34432d14e
  | 6, 11 => 0x50c0811750bb0e4850b9e25a50631baa504483b2503b6fb04fe7b7bb4fe1e6824fc10f024fb3962e4f6906094f6387e54f3d11c04f2f9cf34f1beee64f1b39054efc7ad04ed955c34ec5936f4ec455d24e9e86754e79ce2c4e6f3e194e64c6c34e40ae614e18c8c24e1274dd4db3ae014db1a4074dae10614d983dc64d815a3c4d3fb8824d0bc2944cbc93764cb556834cb40f414cafb5574c961d514c916fbf4c30e38d4c2de5154c2227d24bf3a1e04bbe2a414b9730154b8d8ab04b79fdfa4b712f8e4b5387d54b511dd94b42bf6f4b418f1c4b3f36494afddbef4ab5fc0c4a8d12364a63373e4a5621314a248d044a21af7e4a1c3b294a0985ec4a0787f9
  | 6, 12 => 0x564852af563c94bf560683e055eadcd155e8c07f55dbe4be55c14aa755b13a0555abc56655ab14bc5595918a55737f6e556f00985543ca77552b40c05526f70d5523079954eda38e54eb554954d671f854bcf1df5498b07f54909d12549012e754761943546d95b6545615cb54507a915432454554038dd454026e9b53a4d5fc539d99095384f0be533926ec533206a753211267531089025308f7b552bddf0c52b60d1d526240805252aa7252486fc0524864255229cc8652129cc951d5080351b796f6519bd3b9518a2697517f593d5162a7b3515987d0515624f15150a7a0514f44bb51420cd2513e31415139788b510c3bd650d3f64250d01cae50c3df1a
  | 6, 13 => 0x5c22d13f5c1e32d55c0f7d515c0ee6535bf038145bd340a55bab5dd55ba712265b89310c5b8259ad5b7b5e145b7084c65b6cbe9d5b5b8b7b5b52d0af5b25794c5b12467f5b09353b5aff71c65a9e3a045a8cb9685a7113595a5433755a013c0d59fff5fc59c4c5c859af1d7059a67dbf59a5367d5987f745594878015941a5d4592392a2592201dc591ea3b359100d8258d1394558d066e158c90d7758ab35d3587fa844587077e9587044d45839a4fe5811723b57df728657dcf11f57d02cc957cd24ff57c3ca0b57a21cab579789b8579107b557906c445763e9635724ee1856e6deca56dd00fe56cb3e6556cada1f56a1c26456984da55662aff8564bca6b
  | 6, 14 => 0x6177e790615a2193614cb03161294957611fadbb611b060a6101fdce60f9915560f342cf60dd557260ae891c609eb8fa608355336080b97f603d291c6030ba87601ec62d601cf8336007a7625fd709355fbff49f5fa1f92f5f9c1f975f92eca85f92c0e05f8f87615f89ee215f4d4fb55f4143185f39ae605f38a1405f3514945f327ae55ed08fd45ec5a7e85eb1ab515ea81ca65e7080795e312f5e5e27d0a75e18ad7c5dd4a8675db052785d9f24815d8b20e05d7eaf355d79d68c5d74acdc5d7168a35d16d4c85d153c8b5d0442645cf0a5035cd04fcf5cb9cd675cb895245ca0537b5c98eec45c922fd15c8536125c8372d05c72789f5c54af215c2c4be4
  | 6, 15 => 0x68710e47686c85506865485d6864011b685c62c16829beb567f18e6867e58bb3679d24076793cbd56787b39f6719276e6703f532670297cf66b0b1da66a1798b665c841766399f3d661cc366660497dc65c6d43565a5a96865a564d365527eec654793206536895264d7201e64d3d46c64bc150564ba474864b8c358648a15e264801545646d7a1764545c286451da8264518f5364376e95641e5b2263d7aa8263c5cd4863b956d86381314a637ec0a4637254e4633db21f633d7e35633c97d26311a51262ecd49d62b624f7628f32c9627aaf2f62766ab66263a09a624ff42d624ecc15621cb298620d5afd61f6bfd3619df36a618202ab617c959b617a60e9
  | 6, 16 => 0x6f197a7d6f0f8eeb6f0912516ef446a26ea8488b6e619e266e23f7446e217df16e1526266e11434d6de4d85e6db7f9c36d80a4696d7ebbe86d55c13c6d2f4b176d25acba6d135a6b6cb462136cac40ee6c940c996c904a596c7eebc76c6cb2176c4505086c32be686c13cbaf6bc30d026bbdbd946bb643c86b97893b6b96096e6b8ecdf06b68b3936b6314d36b430a396b423d6e6b3fd4ee6b3dc9ca6b1379bf6b0190566af9a62d6a95d68b6a4e4dde6a4a690c6a4791226a439c8c6a108d3669fb8ab269ef30c169e8dcdc6994e8b1698cbe59698a16006988c1d56967ef7a6957ab136930660c68dc043b68d42eea68c193c768c0ca946885b5756876d6f0
  | 6, 17 => 0x76687cfd765efca776283328761955f4759c5bb57599c6ae758df2527579864d75180dd3750ba61674f869db74eb781e74b8905774b86ff97492ce407458461f743e03c2743d967974100cfd73e4a6e873b8083873b0cb4573a9c4c573952ab37387ad6b737911e6733c7c00732239607312352b72f6944c72d1c5ad72c3c01272a1afaf726431037250f6197225ac5d71b93b7071b10e477192b164718ba41371842c44717fd7fc716c97e7714ff615714dfd6771456897713f0b627110f4e770f196bd70c2b79170a08800709359de704c59d970473fb0703011f1702fe602702192126fe1d3656f8f92e56f8f4eae6f7401086f72b9c66f7149496f322b69
  | 6, 18 => 0x7bde0f617bc749027b98ce3b7b965c9e7b7ea6967b70639d7b67cc727b34cbc47b06b8427af5cdcd7a87ca917a57992b7a49c07e7a1f58677a147d8b7a05ee2079f5215779c270b679c1016479b8b46179b187ef79a90936798ba116797a086f79734cfa796d11797960eb837953fc9579458d90793636987928636079249eb678e285c278daaa6378bcd93778b96a7778abbf0678a70c8978961021785cb6127859dacf784c3d107848e09e783220b5782e10e778261e1b782415f17802f8147802b93477ebf66677d3956877c6a01377b8512d77a832207764ba517742abb7773ed8f876b5775d76b059067698b52176917c857674a203767473c1766ade0d
  | 6, 19 => 0x82510e9282510379823030ac822e2c7382273ae7820dbc2981b38a8e8179b1c38169c1c081613f4980f4db0280e811c080ac15c180a7ee88809f82ac807e28e98071e2df806b1b23805f46178059b4ca8043ecc3803357617fec5b2b7fe465b77fde107f7fc726cc7fa61ee47f8ab11f7f7ac8547f54522f7f3dbb337edd21e07ec93b7c7eb85f8f7eadf9be7e93e57f7e8ddc907e5164627e4587c47e3dda1d7e39e05e7e38991c7e2a96617e2838357e01f1ee7dbbc6da7d9d667b7d64f44e7d4b32947d48a62f7d329a8a7d23a8257d216c1c7cc7baca7cab14607c944b617c8ad4b27c87ded67c76c4617c7365467c507d9e7bf887267bf351457be519d3
  | 6, 20 => 0x88a6f55d88722a138869499a885cc1dd8853dc468853c6688834368e881a62448806e27a8804582e87e8cc5e87c7f4e587b40a9e879f99268794a6d68754dabf87344e218718a56d870f4126870e406e86fc647286da5a2786adc76586ac15d3869b4ba786630ada864edc58864c80e586493a1a85fda39685d1f2b185ae080085aa8093859ad32c8570b8118555ec438542d72c853a0a84850324a48501c1bf84973293848299b2846c5f5e844776468423f88e8419e80d8417bcae83fc661f83bf95d783b9c8f38394638683922b2083857d0c8335e4d5832ec2678304e5a282ea07e482e9dee782a7bae1828e08c0827a98868276d2d6825f1875825ec51f
  | 6, 21 => 0x8f6d88f78f59a7208f3adc5f8f34eff78f1310d98f12e3ff8f003c208e841d0e8e63936a8e25cc448e1d789f8dfc145c8de3ae2a8dd03aee8db022d38da71b228da600d78d5b03908d5a94438d48fe218d33e58a8d22d5238d1b98308d102f008d0c5c418cffe7ef8cf422d88cd2e0628cbf70eb8c810a2e8c710f2e8c64b29d8c588f2a8c5163068be0d9888bd61a128b8f8ff18b8f6e238b85b2258b855fab8b76470f8b2a10208b1cf4988b11f13b8b0c87d58acd01dc8a8afa5e8a7d57238a4f3c938a3da4658a3c88518a3409df8a02f0a889fe9fc189e0fe8f89dd77db89d7b27b8956828389480e8e893d79a78929039089217d9c88dfb87488c24339
  | 6, 22 => 0x96c127de96b6ef51966e918296374535961b3c17960a5b9295f481e995e0297195d6397795ce0bc495c4f01095b0486395a1d6179592d5b99588d28b95861d23954d67a7954775829520781595183f429514dd0c949f835494934136948c5673943ff44593cd0712937271a3935c87be935be14d934c78a2934569ac9342046592e4f7e992a33050928b532292714ad3926f1d2092642855922302f29215f9849214032a91fd555491d73a3891b150549198dd9f918e655b916dc2729167b61b91635b9d91577106913b3199912eb557912da8cc912a2f97912729e090ea7a8d90840bcd903c5ac6901743c78fffba868fe941508fc277428f893c118f780245
  | 6, 23 => 0x9cf20a649ced3d6e9cdcce959cdcc46f9cd705c19ccec2149ca4c6509c6dcbf59c5c079b9c484ade9c48144c9c4022159c3ddd7a9c1f8bb39c1acb319c1a042e9c19ce2e9bf2b0289b9c3e249b9808b79b86423e9b6ac39c9b600a819b2aba2e9adfe49a9ad0bd1f9aad3c319a9fb57c9a3a69979a36f06a9a2800529a2666e899fef11099e7c64899d0bbd999cbdffd99c0ccad99aeb9ae9986193a996e05a398faaa1598f7d41b98e57d3998e3665398c426c5984730289846a14f9826e59d98040c5797f1adad97e4462197de80e497c0385a97b70b0c97810dd797784a4c97484ac0974202a0973952ad971b8c7b970794da96fef29996e7695896c5ad18
  | 6, 24 => 0xa3184626a3171b09a310732ca3062525a30168d3a2ee1ae0a2e5a925a2ca5f5ca2c66d2ca2b9b3e9a2ae26e2a2a916e1a2a67a1aa28c961ca25842f7a2372768a2354f0ca2306655a21c5db9a180e892a1713b2ba170deb3a1568b96a1320312a1301571a1123ceda1107283a10d92e1a0df7484a0afbacda09feb31a09834aba094d6f3a086cdd6a00387ada0021dd29fec736a9fdd214e9fda0e439fbe46319f44abe29f27ebe59f1591d79f0ce93b9f05d4e79f052a669efd2f5e9efaee5e9ec2651a9e9817b89e7945b29e5cfa9d9e5100859e36399d9e2a45269dfd1bbd9de424289dd638289dd465c39dc412de9dad6da79d81d11e9d7e42259d4ccd16
  | 6, 25 => 0xa9406f56a93daaeda92e3b53a9101163a8f7edf0a8e898a6a8d3517ca89dcab0a894ae69a8682023a83ece1ca82cd041a8183920a7fa34a4a7ed8f3ba7bac24ea78d7362a746862aa7425a73a735bc25a72c0160a721ded9a71a85e1a6fb2c15a691385aa68472cfa6763d16a664bc14a660cb1ca631237ca620ac9aa61f0dcea604acbca5f98da4a5eb0a59a5d8e1cba5d06a09a5c38038a5b7668ea594dc84a586aa3aa50a9491a4dbfcf4a4c381eba4a357f0a49885b2a46f1301a46e134ea451a057a44d2433a44860a1a4479d29a435ee76a43329dca430dc4ba4196266a38a729da3838c33a36e5a17a36ac046a36a79c8a369de70a34b2111a32886d9
  | 6, 26 => 0xae42f9c0ae3f2e9dae3cdb74ae1547e5ae0689b0adf7511cade521acada5ab28ad9391d3ad7b1720ad786a75ad6b3165ad5f584aad2726ecad256910ad1f8e7dad1d4920ad009796acf334a1acd77b16acd495f8acc790fcac27991bac1f2061ac1e9b7aac0b28a7ac03c26eabf96c57abeab59fabcef540ab98df41ab7dcbacab5655d4ab464acbab3982b8ab1b3780ab18514eab148d7eaaffb8f9aaf628f2aaf282fdaaf155fcaadcf30aaabfc4a8aab740d5aaaa2b44aaa25faaaa94aae9aa856d09aa756c5daa5b70fbaa5aacb0aa59d9bcaa503a75aa450cdcaa00e095a9fd0dd6a9e4ff8aa9c86c94a9b34f3da99a4a89a977a70ba9706a18a9448790
  | 6, 27 => 0xb473e1ceb471bf6cb462c759b4458a1bb43421bbb42b71ffb41033acb3ff8692b3e48a1eb3d649a7b3be2801b396a059b38776d5b3785329b3662366b351f258b349280cb346174ab2f1f47ab2eced97b2d9bd0fb2a70968b245c322b2405994b1a473c3b1a4313cb191df51b186b062b15f3a8ab153c587b143e43bb13364e4b11d6af0b10f9940b0f6e014b0eea741b0c4036eb0c026ccb0bb5accb05e484db042bbe8b03ee8f2b01834b6b002faa2afef6592afc9bbb3afc40d6baf68aec5af5c1f6aaf56ff49af50bba1af4566b8af3c3557af3b88ecaf361bdcaf30c589af2dee7baef487feaec2524baeae506fae9b342dae956074ae80f5c0ae47b2d2
  | 6, 28 => 0xba4eb1abba350878ba2df4c1ba2214e5ba0e705cb9f84d56b9cd7604b9b748beb9b0f4d9b985c9a2b9608504b95fe0a3b95f1ab3b95cfd97b94d4241b94274e6b9240e02b90bcfb0b90ab5c3b8f55430b8c0efc2b8a03c6cb88b85a4b875a517b839c745b836cc51b83671a9b8125fecb7fd633bb7ca4118b79805c3b78e27f7b75f9ed4b74fdb94b7292ae9b71d9d94b70e74a9b6e9ec4db6e13f6bb6c924d8b66bf82eb665b7f4b64085c4b63bfba5b631f100b62dbf13b624dd49b62337beb5f27ad1b5d761efb5d10af6b58a59beb573d18fb56a5bf8b563e399b51a96e9b5177aa2b507f590b4d6ceedb4d03750b4c95273b494d553b4888f6db4878a98
  | 6, 29 => 0xbf698867bf40466fbf3c1905bf255006beffcc38beff8627bed7a6e8beca96a3bebbc997beaa8556be93f029be818184be7e54abbe3d7762be3a5839be1d5901be016842bdf2c5b8bdef0555bde6b227bddb2976bdd02619bd938e23bd7cf4a0bd43df8bbd41ef3bbd35b60fbd2f1408bd2c7c32bd1dd939bd067d70bcf984a9bcf61bd5bcf3ca8dbceff6abbcedc4b7bcd02cebbcb4e67bbc945240bc8b8688bc729c44bc65cef2bc586256bc3500e8bc27f7a2bc06436cbbf76a9dbbd23005bb9c8d19bb807817bb718004bb53be44bb27f85cbb1af6bbbb178ad4bae3513abadb91bcbad3975dbacc42f9baba6ee2bab9b901ba93bdd9ba6e7fb7ba5588e5
  | 6, 30 => 0xc8066788c80346bfc7cfd456c78eb810c7790bc4c74a8b51c744c3cac731777cc730d6e9c72cd0a6c726df57c70e5e51c68f334dc688de15c652d9b0c63e27c3c63cba00c6054e7ac5dac246c5a00a09c5963c37c581679fc540e25fc52f7fb1c5289f9fc4f95e25c4e6b841c4e025d0c4d9ccd5c4c081d8c45eba77c4379f7cc3ebddaac3d824fac399378ac345edbec33bb915c32c83aac321c159c31de142c2fd6cb9c2ccaf43c2be5130c26f42c5c251f1e3c226a059c210bcf6c1fcf4a9c1ea4a67c1c1148fc19e2d29c193ca3ac18e7c6bc13cad6cc10d8094c0706ea9c043408ec01e0528c019386ebff21a68bfefca65bfe10a01bfcd067bbf907e73
  | 6, 31 => 0xcec08d7aceb7c0d2ceb0250ece5f0eebce44771cce29ebe2ce022096cdfae3a3cdbc5e7ccd4cd099cd4bdab9cd3466fecd300841cd2f9a87cd2082a7ccf3d2efcce32014ccaec2b4cc85ee86cc7a2dc7cc776963cc2c3a81cc04d6b1cbe6e647cbdca3d7cbd8d118cbcf3a83cbbb782fcbac8f55cba6275ecb90fde8cb6f499dcb698810cb5e749bcb2e075dcb172cf4cb0c792acae81a32cadd2e66cadb4726cac4861bca77561aca3de552ca052c49c9e5a2d5c9e0f3cbc9cd09dbc9afb338c9adb81ac959c56ac9373f14c929a0dcc923bcf7c908269ec8cd3afac8c68c7bc8a74058c86fbf77c86e7d41c8520058c8395656c8247f59c823c728c810f89b
  | 6, 32 => 0xd44ab1afd44753f7d418bde2d40f8e43d4077c29d3bf108bd39ef06ed354596dd330f46bd3240fa2d2fd708bd2eb5c82d2db1571d2bb4800d29bea0ed296ef98d27d268dd237eb58d236a504d225e59fd21263a4d20e153cd1ea8ad6d1ea8561d1e620c3d1e4ee82d1c4dd38d1abdf40d1835528d15eb901d13a4b98d11c5a50d117a55ed0f924d2d0f70d68d0e7e4b5d0e6131cd0a91505d0946d06d08f4173d0828011d070eebfd04e0195d04005fcd02b7db3d019eaf5d0189eb6cff9b240cfd5ee91cfcc4b32cfca24a7cfc7426acf84cc07cf7e7822cf6a3cfccf4ebb28cf3d796fcf2836e1cf1fb146cf1a3c79cefe56f3cef9b299ceeaf591cec6f921
  | 6, 33 => 0xd9ecd1fbd9ea363ed9e013b7d9c7ea7dd9a6433ad9a5a843d994161bd96a9170d9471ae9d91ad755d902e431d8c2e19ad8a694ead8a5b6e7d86154c6d85c1dead858c283d82b7001d81fc6d7d80e2933d8023e9cd7ffa137d7fae14ad7f167c2d7e5ff2fd7e554f7d7ce24b7d7a84f20d78b3cf7d7618cfed748eff4d7277818d6f15ebad6e6f156d6e0bd6ad6db03ddd6be74aed6aef13cd678ea30d65ac396d64d82aed647fce5d6361966d6345687d62c8ef5d628f524d6150dd8d5f96e06d5f29d29d5a3de03d59a0aaed599709fd556a444d54526f1d541e6a8d52a00c4d51677d5d5113cddd4fb849ed4dc4080d4c4b9f1d4c00fe5d4a52a31d45f4a90
  | 6, 34 => 0xe0e5b378e0d7e614e0addab3e0a2a180e051c6b1e0369f53e002ac0ddffb2e7cdfc3e8a7df712a66df5f42cddf5520c9df0696cadeddbd64ded8b9d6dea50001dea484eddea1d2fbde7045a9de6b05f0de0dedffddf7b796ddef7615ddeed611ddde7be4ddc42c59ddaf8adadda9277ddd7c02a3dd5c3b59dd32d7bedd22ac40dd085a78dce707a3dca0da9adc9b15aadc85ce80dc5b7298dc35dbe9dc1a9d27dc0a3d49dc05655edbd511f7dbc531acdba93946db644c8adb4dca22db39b33cdb031e01dae67905dae01b3fdad981bedad66dfedab57ef2daada919da8e0521da78f72cda673d60da64f1fcda54bcaada422e9eda1dbc5dda1d3f39d9f75cc7
  | 6, 35 => 0xe7e69ebfe7e18693e7d8cbc7e79e8ce5e740b4d1e72ad02de70ee399e7046d14e6f77a07e6bdbb70e6b343f1e68a5b9be66cf8b8e63b23f0e6102736e5db9448e5c7a0ece5c6bfb0e5bb07d4e59fb145e597f1ede55a0f6de544ae95e5357646e4d454fbe4d17c4ee4c41aa5e48105bee475ac74e469e1cce45b5933e444e540e402d7f3e3efeeace3e76344e3e19d53e3ca860de3b0ccdfe38fbfb8e38b1ccfe3798faae3603612e31e152ee30fad7ee3097c4de3033a4de3009076e2db15eee27f4e37e2717001e237351de21353d8e1f576c4e1f4fbb0e1e6ba3ae1db10cee1c7ca11e1bccd43e173aaa7e13d3f71e12bf7e4e1139bd3e105e7b0e0fb8aa6
  | 6, 36 => 0xedac3c25ed99c69aed8693fced838acded78a3c0ed77eddfed2f4065ed0f8134ecdf7d78eccca53aecae40b3ec82f6f7ec527198ec4b1034ec099b1febf287b9ebb7a52febac6923eb9bc453eb884f83eb678df7eb645621eb485eceeb40a4fbeb1e67eeeaf9cda9ead13d55eab72a76ea908c02ea776e8aea4dfd98ea4a4083ea2ccdd9ea22caabea1834f8ea12ba09ea0c94c0ea04447ae9ee78a9e9e03c17e9dd118ce9d75a4de9d6df39e9c1e89fe99f2c62e989def3e937f1fce9277b12e9264e93e9153832e905fd73e8ec0d9ce8d79947e8c52584e8c22821e8ba7294e8959fade894e16be88ecdfce88e3588e84a4b45e82c9d01e813337ce7eefd9a
  | 6, 37 => 0xf31a23d1f3009692f2f02f89f2afd28df2af957ef2a2be7ef262e38af25e47baf24ccf4df24c4761f20c8165f20832f5f1fa4de3f1e7ba16f1e270baf1bd35a4f1bcf48bf149008ff1460b27f1395328f11b4d6bf0f6ec5af0e8934ff0e15728f0def936f0da1a35f0d88a80f0d24235f0b62f25f0a72741f0716d42f0160380f0033eeaeff05cefefed6a2eefdde428efdc0e17efda74a6efd2474aefc169fcefafc5bbefabf995efaabb73ef86f950ef489846ef34f97cef1a81ffef169734ef12d323eefd548ceefa77a1eef6234ceef53d53eedb03b3eed56830eed29433ee62bc11ee0f3ab6ee07fdc3ee06b681edef8e8eedea4f4fedceb22eedccac6f
  | 6, 38 => 0xfa5b45bdfa4ceceefa416deffa3df4dbfa28dc7cfa2320bff9fd5162f99f794ef91bc74cf904be68f8ff721bf8faeedef8eb95e6f83057d3f81b5e63f80f8f2af804b866f7dbcd5df79e5aaef790e489f77fa145f77eb6b6f7428963f741802cf73ab489f7243221f6f0b2cdf6d21c5df6b17431f6adc838f69d77b8f67de800f66edb01f63f9422f63da55ff6081557f5f09b6bf5e1bc0ef5cdae37f5ba4636f58ac95bf57f7e8bf57cab39f5322ccbf524d58ef522a388f51b1700f4db4431f4bd6e73f4bc2fe3f4a87f45f49d7fcdf468f64ff45b9ef5f450ecc4f42f2a82f3cbb572f3ca1cd8f3b568bef391afa2f3884b97f3803ce8f36674e1f3528a9a
  | 6, 39 => 0xfff26a80ffcc60a3ffc03445ffb9b1f3ffa0ee0cffa021c6ff13999eff03a0e9feeaf89efee08219fe8d6f61fe88c1d6fe79ad0dfe720d3afe697c08fe645c3cfe2a9154fe1ca979fe119f2bfdec3c3bfdeb9604fddb5fe3fdbc80e3fda2b7ccfd8c0d01fd6d3bb3fd01db99fce6c93bfce5611dfcd7e320fcce0554fcc8af93fcae592cfc716b9efc6b06c3fc54ba6efc530e6cfc1cd521fbe7d5bafbcde12efbcbeda6fbc24838fb6417d3fb5fa56ffb3f111bfb2bf853fb28d49bfaf611a6fadb83cffacf2d79fab68399faa6ddaffa9b1f41fa6ad376
  | 7, 0 => 0x129e49aa129ab3da1288b0461277344612733e02122ebf77122391de121d82f411a73b9511583cb910ee96651073336b0fcc143d0fb7e2620f5bb64a0f250b2c0f16c98e0f0047260e92bf430e8bfec20e19ba640db766cd0daeef0b0da2053a0d58c03e0ce919930c3025590c26e5a30c0b3f870bc0a6370b520ba60acc9fe20a616e400a0eeb5709e8966a09059dae0892442a0819883c07b9f92d07b89345072330e40706d67106e75de206d68ca6065e23b30625b32a0614be9f05eb4fbb05e9220805dba0bf05b2eac5059d07da059050c905775a3c05385a3004a8ba3f03fe10b503f1a7740379bf6e03077950019f51af00959d18006c546800252651
  | 7, 1 => 0x2215391522138d7a220099e721d6d25821c1b7ba21ba7ac721b93385216e363e2114453f20e5364d1ff0e4ee1faf05b31fa504bd1f3e23d61f3027461efadbd21edca2741ec8714f1eac4aad1dfcbd871dd547af1dbf11c41daf8ff81da98e921d48e0fa1cea6f001c8a164b1c6ff48b1c43c6ed1bb8d3041bb11aaa1b8c2bb11b249c4c1b2273d41acb72991a7038741a244824196d84d819522e49194a6ef119324a8918f72b9918e7f34a18a28870189eabce17a5f1d1177d03111714a0de16a0d74d168926c01673e5761658711a161b607615c7ab0914d1b9a314d0907e14bf486f14aa1a5914061e1d13fda56313e9ada913c0beb913ad7a421324cfcd
  | 7, 2 => 0x35ee48ef35d968a535cbf6cb359ae37e355d125c350e8d4334ab675934647388338b1457333ed29032f5b1f632c69f3432b61ded3279d12032308baf32248a3e31c427d7319e1308318e383a3126ec0d3097de2130808258304e447930058b703003045b2fc428862f1694d72ef18e1f2e4d9c452e0dc2c12de3d37c2db947482dac67432d8138512cce44502c9e12ea2c00b9c62b77bc8c2aa32fd12a63f1352a21580529c37b11299c0539293d465f28e2b7d1286eace727bf8f0326de0b2926c4ba4d26847d8125c537292540db7a25183f6c24dd052924d2027f24cdca6f24976fd8246a0b8a2468ac2923b0b507238f8472237b121b2339765422340de7
  | 7, 3 => 0x47d94f784794a183474faf6846ecefbd46b73ed84665616a46551a594615eef645d63c9845bd00e64587ac7f44c58ca5447f5f9c4392a39e4292793b41be98b941be7c0441842d454174e88b41598a9840eea76b40aa0d2940a1669c4074396f406dd7d7403aa2ec3ffff36e3fe0c39e3fd9664c3fcfecc43f63836e3f56a8bf3f52d6003f4202783e3db9eb3e3948983df392da3dafb1673d79ff1c3d23c2ac3cf4fcd73c83af333bcc05403b9724333b2632333b08bcf83ab84ba93a99cd023a7a6f103a75749a3a16705a3a046aa139c4a5c538a9849938879a073872f208386dc6753861051337f723b83778c91837635109375cfd243736e7043622fc1e
  | 7, 4 => 0x5a8e578f5a8547db5a81ab8e5a35aca95a2b544f59d8d2e559ced9c559b4dd155985b6505941a5d458c718515885ac435838359957b0cc4c578a7e9756f51c3656d3c25556981a1655b13a0555784b9c556f0098555728c2555672e15547e2925536d22b548cc5b5547fec985465340354617bf9534612f95330f1a05325ee4352afc257520b52db51bb968e51623e0a50e4827550d64041507fc9de5070bee5506d52fe501adf824fc4cdd24fb750c94f5a005b4f43fe3e4f233e2e4ee58fe24e68e09d4e607ded4cb2d9fd4be15cf54bce73ae4afc9a304ae518464ac2f4dc4a8043e749c78796499b524548f220d548bbeb9048304bb34812b94047d9b37e
  | 7, 5 => 0x718ba41370d1106770827fab7036c48e702c36286fcebf566fa452ee6fa224ac6f60fcd06f35dbe16eb916036e18a9c46dc6f1d66db7f9c36c4726e46b82571f6b7ebd4e6af9a62d6ac987926a6c3fff6a41b07369bc6b2668d4ec0a68ac31b3689eda76681784b5673be8ed66b1c6fe667a9b7a6658320f663a0fca661cc36665ea353065bf0f5665b9e4e56595ce26657452cb647004a364541f1d63aa72a8639a3f46635612ff62adb27b628562b1623d1e90618202ab616256835f20052e5eb0a15f5e7bfcba5e56623b5e4b423d5e312f5e5de69a595dc4456b5da6d2c15d9ccf935d37c61c5ca0537b5c8704475c7c04cf5c0ee6535ba8a1da5b7034a4
  | 7, 6 => 0x84582d558440ab6b82ef8ec482ce6bea82cdb60982aef7d4829f10148285088f8277261f82226d6481cb45c681c4f1e181662b058130b740810ac0a180bca8b18050a21c80489a557f7788cf7f1dbf9e7f1a8fd67f18940b7ef53c737e6b005c7e62c7897e15b4427d6e825a7d3b8d177d2e93f17c13839a7bee0c607b65ef607b1d4d4b7aedba1779cfcc94799aad6a79733792796641d97941415e790cff8978d0df7878cf57d47885a8aa786b20207860e6397822539977ce0d6e765bafda762fc5e07603a2dd75ef4dd575a78edb758c677d745d5a227430c42673e5a4f8739446207383272b734d7fc0732b86d673055304728009267202eaa171fe46de
  | 7, 7 => 0x93cf753793ba2466937271a393593a8c934204659316d39792e1b2a892dce44392ba3cd092a41e06921287d0913d9de4913c732f91113deb90f893cb90f1fd3290b6bf689071a97c9035efd49024f5a3901c386b8fa2b5188f1787398ec5f6a58e50b7088e0d0afe8e032ec18d9225708cf422d88ce6acb38cd47ee08c86d0e28c8473f68c6419e08c2e91118bec22028bd60d088b66e6008aadd6e98a8f7e028a7a9db88a6c83058a679dc589fe476f89217d9c88d6051288b6d63c8870d3d1886f6ee38869664f88495df98833f55187e29fff875753008750160d87499d30858e2c22856958398531d641852202208501c1bf849e6070846c5f5e84689b4d
  | 7, 8 => 0xac9502c6ac6f563bac6a27a0ac40fbe5abd01660ab173755aaaa4cddaa570985aa4b3225a83a0522a7c8dcf2a76b4f4da6fd0c04a6eef904a6c01200a6b30297a68442b1a603731da5d82961a59a487da536a948a3d68340a3cc32b4a3700268a361c72aa317fe4ba1183afea0ba2447a06fa8c1a0124b229fb245289f758a069ef4ba729ee928789e48f74f9e48538f9dfb72369dae07b69cc1d45f9c869c639c7347989c6e691e9c5eaeb79c0945a09beeedbd9b83e4359b6972a29b5bb1f19b53791e9a67f3379965a4699938637598fa102497e9eb99979e95799733ae4e9728c2da96db890996c42216969f6fe896161d9e957a9ecf94dd61dc93e3378b
  | 7, 9 => 0xbf6ef146bf382f29beff56c5beafa7cabe7f004dbde508e2bd937b93bd68b299bcdbb9d4bc0f3ee1bb7a71e9bb6687a2bac7edd0bac1be2aba9c640eba682879ba604469ba312f74ba1587deb9fbb71eb97a58bbb95cfd97b931eeefb8f55430b8ec8788b8a2641cb89f0619b6e13f6bb62d158ab62337beb611efafb6038b96b5e0a977b5c0392db5902909b4e36552b4a41dabb4245fe3b41d9827b3785329b36c0fb2b34fb490b320141eb306cf33b265a15eb2003480b1b90588b156b655b130f0d7b0ec7e09b0d62529b0d3e920b00b2754b002faa2af850520af62df85af22e0a1aed88a5baeba08ffaeb1faadae7a07f8ada61f2ead62b9ddad09eef0
  | 7, 10 => 0xd36d52f2d31e59f0d2afac62d24a94bcd222218ed1ea8561d1dcc22ad146747cd10eeb0ed08f4173d0478ff9d00843b7cfc77716cf6a3cfcceea89aecee27a34ce8f36dcce833a23ce0e5590cda55937cd9a434ccd2082a7cce3b5cecc5e9a47cbf9ad2ccbe243fecb50d9e6cace097fc9fb379ac9a20a5bc98088c8c962c567c95b1a9dc93b4f8fc8f98b0cc8d2f519c8cabc46c861da35c7b58e37c7807e31c74da2b5c71fc81ac7183362c7179df1c6fef5a6c6af14d6c623c7d7c515d8a1c4f95e25c4f3c18dc4dcac9bc4cf2a05c463bb14c374f446c360deafc33155b1c2e7ba3dc232b877c1de7afec1cdfe94c04efcebc02f5b6bc0238c32bfa30e40
  | 7, 11 => 0xe6e37a8ae68c3a13e61c5f1fe6076223e59a4bdce54fc6e7e4cfe7f4e4a63fcce3768a6fe2ee05f0e2d452cfe2664f93e1e47322e1c6e0afe0f019e1e0cfc624e0a94fffdfb21a6adfabe95bdf96d62fdf3048b0df12f792df08d2d8de8ede08de7669ecde49630fddf7daf6dd580b4fdcfe8a6edcfcddf5dcbebcdcdcaa6af4dc50ed73dc3acf7cdbf14b20dbdf4d45db73afb5db5796e8db00be62dabb5efed9ac6732d98f9349d96dde47d9475988d917aaddd87f3467d825c4b2d8219005d7ffa137d7fa1a2dd7e86b7ad7cbdf6ad76dd3b0d71c5b74d685c00bd5eea9f2d5e9a46cd5cedabdd5c7341ad4e29275d49179d0d42a5678d418bde2d394c8ca
  | 7, 12 => 0xf98485b0f97762a1f935f608f8e1fcb5f811377bf7b50785f7568747f6afe9bdf670ce34f642186cf621bfc9f6045146f5d91d5df4fa1d32f47ae225f3eff4fef3181e9ef2bbae60f2466d2df230d1aff22dc195f21c2967f1c42c57f1bbfcddf1b6377df1b3e546f1350785f1177512f0def936f0be3d76f0a898d9f096a57ef0857a5ff047ce9cf0251948ef335fc1ef12d323eecd73bfed7ff308ed32b949eced51e2ece046c1ec4ae460ec027d90ebdaeb21ebcca2c4eb9e1ad9eb7cbe1ceb5968e2eb40a4fbeae36aa4ea3d9d77ea33f14dea12ba09e9ee78a9e9a8c438e95836c5e916609de8d36004e8683f40e80ee584e7b808aae7b20396e72ad02d
  | 7, 13 => 0xffdeb785feb40a8ffea4321afdd4e51afdb7a94dfd7f86dffc59bd5cfc350b2efc20fa45fa16cb62fa0187f4f98fd556
  | 8, 0 => 0x4f6b50084d2e4be94cae6cf64b550f71497a280d485c975d470ecdb246e757da4629b14a449d41de4488eff643cfd022414c63494125de8a40f62fdf400015073fd89f2f3dad5fbf3cc117773c44c12e3a2919be399dccbf386dc675382614fb3661bf253578c84e33c0c900315f0dca30b17a1b30a941482cf45da32b53794829ac83962781934226dddbc7268e2ccc257200952547379b24ba3ed62358f6eb21f40ce021da3c201dc5370d1dbf2e791cc1ea541c02e4e51ae554351a44266017416487147387c80fed4c800ecd7e060e9187990e62c7b30de1f81f0db6ae6307f0d0240790ca2a07540f0806d33f740626d891058c8cb80451cc9a031cba00
  | 8, 1 => 0x97e4107297a2ad8896f519d9958aec4595347faf94acc9529242763791ffdd079176c26f914f4c97911bcb6190c13cd38e37c4df8cac4f7188f2ca41878389bf86bb2776868acfaf85db428985b3ccb1859d96c684689b4d84233be9838f9fac82d5bb32824ebd768130b34b8128f3f380d5b09b7e67abc27a7938dc7a51c30479fc07f67985c097773a3b4c739f2b3970e422b06ee55b736e3ca8b56e04382c6d7b8cdc6d6ed5cb6d16df326c5c019d6bd02c766874221a684ad96a65962e4f655e0be16438425e63ff7f4760c081b75f938c875e4f53365db7a25f5a9a33625a24f22f5a0f56b158cabc7058871ddb5849ecdc555e780a5046c4424fed6a86
  | 8, 2 => 0xfdf4a2a0fbadfa39faca1af5fabb6945f8efc2edf8abdb29f8037aa5f3caa704f28c5bebf24622c7f1dccc71ef2e9b0fece046c1ec4ae460eace13c6eaacf0eceaac3b0be9d5b4c2e9a9cac8e9a376e3e50d18f3e3cc9162dd8613dddb2c04c2d71460e3d714442ed5f72ec6d24ac501cff609b7cf1a6defce904c00cdff4cc3cdc8ba32cd52d7cdcb78c448c634e73dc629c73fc58557c3c5164b1ec1ad5ec7c016ba9bbe769f18bd15572db940c30cb7f96484b6c414e4b25ec8e9afc6009eaea0371badf473f8ab7128a0aa70fe3da99d0106a9536d8da888922ba7de7870a7420870a61c3eeda558841ea304b735a26b93079f574e1a9d3b975e99fe8269
  | 8, 3 => 0xff123350
  | 9, 0 => 0xf9554771f92dd199f61649e1eab44034d43a869fc0a94172c02871deb749d50ab158ad0fb03b1c5fa423463077cbd18262a89ff73ef2c93017a485a0167ebc1d01b1c9c7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f03333333333333333ffff0000ffff0000ff00ff00ff50fa50cccccccc88888888ffffffffaaaaaaaafff0f0f0fff0f0f0ccff0033ccff0033
  | 0, 1 => 0xcc33cc33cc33cc33ccccccccccddccddff0000ffff0000ffff00ff00ff00ff00cccccccc8d8d8d8dffccffccff88aa88cccc0000cccc0000ff00ff00aa55aa55
  | 0, 2 => 0xccccccccd8d8d8d80000ffff0000ffff0000000055555555ffffffff00000000aaaaaaaaaaaaaaaacccccccc9999999900ff00ff00ff00fffffffffffafafafa
  | 0, 3 => 0x3333cccc3333ccccffff0000aaaa5555cccccccccccc8888ffff0000fffa5050cccccccccccccccc3333333372727272cccc3333cccc33330f0f0f0f0f0f0f0f
  | 0, 4 => 0xffccffccaa88aa88ff000000ff000000ff00ff00ff00ff55ffccffccffccffcccccccccccc88cc88ff00ff00fa50fa50ccccccccc9c9c9c9ffccffccff88ff88
  | 0, 5 => 0xffff0000ffff0055ffff0033ffff0077ccffccff88ff88ffffffff00ffffff00ff000000ff505050ff00ff00fa05fa05cccc0000dddd0000ffffffffffaaaaaa
  | 0, 6 => 0xff0000ffff0000aaffff0000fafa0505cccc000088880000ff00ff00ff00aa00ffff0033ffff00330000ffff0505fafaffccffccffd8ffd80033003300330033
  | 0, 7 => 0xffff0000ffaa0000ffff0000ffff5555000000005550505033333333272727270000ffff5555aaaa33333333666666660000cccc5555dddd000f0f0f000f0f0f
  | 0, 8 => 0x3300330077007700fcfcfcfcf8f8f8f83333333336363636cccc00008d8d0000ccccccccccccdddd0000000050505050ffff3333ffff7272fffff0f0fafaf0f0
  | 0, 9 => 0xccccccccdddddddd0033003300770077cc00cccccc00cccccc33cc3388778877ccff003388ff0077ffcc0000ffcc0000fffffffffffafafaffff3333ffff2222
  | 0, 10 => 0xfffff0f0fffaf0f0ffffffffeeeeeeeeff00ff00ff00ee00ff003300ff00330000ff00ff00ff00aafffff0f0aaaaa0a0ff00ff00aa00aa000000000000550055
  | 0, 11 => 0xffffffffbbbbaaaacccccccc88dd88dd0000ffff0000ffaafffffffffffafffaffccffccfac8fac8ffff0000fffa00003333333322222222ffccff00ff88ff00
  | 0, 12 => 0x55550000fff0fff0faf0faf0f0f0ffffa0a0aaaacccccccccdcdcdcdccccccccddccddccfff0f0f0aaa0a0a0ffff3333ffff3232c0c00000d0d05050
  | 0, 13 => 0x30f030f070f070fffff0000aaaa0000ccffccccccffccccf0f00000f0f05050cccc0000dddd5555ffffffffffeeffeef000f000f050f050fcfcfffff8f8fafa
  | 0, 14 => 0xffff0003ffff0003fffcfffcfaf8faf8f0f0fffff0f0fafa3333333337373737ffccffccffc8ffc80000000055005500ff000000ff5555550000000044444444
  | 0, 15 => 0x3333333333332222f0fcf0fcf0f8f0f800ff00ff00ff55ff0c0c0c0c0d0d0d0d33333333332233220000ffcc0000ffccfff0fff0fff0faf0ffffccccffffc8c8
  | 1, 0 => 0x33003300370037fcfcfcfca8a8a8a8ffff0000ffee00003333333377777777f3f3f3f3f3f3f3f33333333332323232fffffff0fafafaf00303030307070707
  | 1, 1 => 0xfffffcfcfafaf8f83333333333323332ccccffccccccffcccc00cc00cc00cc000000000000005555ccccccccddddccccf3f3f3f3f2f2f2f2ccccccccc8c8c8c8
  | 1, 2 => 0xccccccccccc8ccc80000000005050505fffcfffcaaa8aaa8fffffffffaaafaaaff00ffccff00ffcc0f000f000f050f050000cccc0000ddddffffffffffffaaaa
  | 1, 3 => 0xff33ff33ff33ff333300330033003300fffffff0aaaaaaa0fcfcf0f0f8f8f0f0ccccccccccccc8c803030303030303030000333300003333fff0fff0aaa0aaa0
  | 1, 4 => 0x54545454ffffffffeeaaeeaaff00ff00ff00fa00ffffffffffaaffaaff00ff00ee00ee00f0c0f0c0f0d0f0d0fff3fff3faf2faf2f0fff0fff0faf0fa
  | 1, 5 => 0xffff0000ffff0011ff00ff00af05af05ffccff00ffccff00ffffccccffff8888cccc0000ddcc0000ffffffffaaabaaabffccffccffddffddcc00cc00dd00dd00
  | 1, 6 => 0x3333333322223333ccccccccccc8c8c8cccccccc8888dddd3333333333333232ffffff00aaaaaa00ffffccccffffccccffcc0000ffdd0000ff003300ff002200
  | 1, 7 => 0xccccccccdddddcdccccccccccdcdccccffffffffaeaeaeaeff00ff00fa00fa003333ffff2222ffff00000f0f05050f0fc0c0c0c0d0d0d0d0ffccffccffccaa88
  | 1, 8 => 0xccc0ccc0ccc0ccc0ffff3333aaaa22220000ffff5555ffffffccccccffcccccccccccccccc888888cccccccccccccc88cccccccccccccdcdcccccccc8888cccc
  | 1, 9 => 0xffcc0000ff8800000000000011111111fff0fff0fff0fff0ffff0000fafa000000ff00ff00ff05ff00ff00ff00ff00fa3030303070707070ffffffffaaaaeeee
  | 1, 10 => 0xf3f3fffff2f2fafafffff0f0fffff0f0ffff0000afaf05050033ffff0033ffff000f000f555f555f3333000033330000fcfc0000fdfd0000ffffff00fafafa00
  | 1, 11 => 0x3333333333337777fffffffffffffafaffff0033ffff0022f0f0c0c0f0f0d0d0fffffffffefefefefff00000fff0000000000f0f00000f0fffcc0000ffc80000
  | 1, 12 => 0xff00ff00aa00aaff000000ff050505fff0fff0eee0eee0000000ff000000ffcc00cc0088008800ff00ff00ff00ff11ccffccffc8ffc8ff0000cccc0000cccc
  | 1, 13 => 0xffffffccffffaa88ffccffcceecceeccffff0000fafa50500000f0f05050f0f0ccccccccc8c8cccc3333000022220000ffffffffaaaaffaaf0000000f0505050
  | 1, 14 => 0xffcc0000ff88ffff00ffffff00aa00ff000000ff0000ffccf0c0ffccf0c0ffffff00ffaaff00ff00ff00ff55ff55ff00ffffff00ffaa0000ff000000ff00
  | 1, 15 => 0xfffcfffceeeceeec000000ff000000aacc00cc00dd55dd55fffc0000fffc00000000000000050005ffffffffbbbbbbbbfcfcfcfcfcfcfcfc0303030357575757
  | 2, 0 => 0x3333ffff3333ffff00000000555055500000000055445544003300ff007700ffff00ffffff00ffff0000ffff0000fffa00000f0f00050f0fffff3333ffff3333
  | 2, 1 => 0xff00ff00ff00fe00f3f3f3f3a2a2a2a2ff00f000ff00f000ffffffffaaaaffff0000ffff0000aaaa00ffccff00ffccfffffffffffefefafaffffffffafafaaaa
  | 2, 2 => 0x3333333322332233ffffffffababababcccc0000c8c80000ccccffffccccffff33333333337733770000ffff0055ffff000f000f050f050f0000000000555555
  | 2, 3 => 0x5050000fffcfffcfff8fff8fc00fc00f800f800333333333333332233333333333337373333333333222222fffff3f3fafaf2f20000000055555050
  | 2, 4 => 0xf3f0f3f0f2f0f2f03300333333003333000f000f000f000ff0f0f0fff0f0f0fafcf0fcf0a8a0a8a0fffcfffcffa8ffa8fffffffffeaafeaaffff0000ffff0505
  | 2, 5 => 0x333333337733773300000000040404040f0f00000f0f05050000ffff5050fafaffffffffffaafaaaffffffffbbaabbaaffffffffafaaafaaccffcccc88aa8888
  | 2, 6 => 0xccccccccdddd8888ccccccccccddddddff00ff00ff00ff05ffffffffeeeeaaaaccffccffccffccfffff0fffffaf0fafaffc0ffc0ffc0ffc0cc00cc00c800c800
  | 2, 7 => 0xffffff00fffaff00fffffffffefafefacccccccccccdcccdf0f0f3f3f0f0f2f2ffffffffaaafafafffffffffaaafaaaf3300330037003700cccc0000cdcd0000
  | 2, 8 => 0xfffffcfcaaaaa8a8cccccccccdcccdcc3333303033333030fffcfffcfefcfefcccc0ccc0c8c0c8c0cccccccc88cc8888ccccccccdddcdddc0000000001010101
  | 2, 9 => 0x3000305070507fffffffcfafafaf8fffffffffafaffff0000ffff0000fafacccc00cccccc0088ff00ff00ff05ff0500000000050005000000fffc0000fffc
  | 2, 10 => 0xff003300ff0033ffccff00ffc8ff00ccccffcc8888ff880000000055545554ccccffcc8888aa880000000000000505ffffffffaaeeaaeef0f0f000f0f0f050
  | 2, 11 => 0xffffccccaaaa88883333333333373337f0f0fffff0f0ffff00000000555544440003000355575557c000c000d050d050ffffffffaaaaafaf3333333377772222
  | 2, 12 => 0xffff0303ffff0202f0f3f0f3f0f2f0f20000030305050707ffff0000ffff0005ffffccccffffddddffffff00ffffff55ccccccccccccccc8ffff3300ffff2200
  | 2, 13 => 0xfcf0fcf0f8f0f8f0333333337722772203030f0f07070f0f0000ffff0000ffeeccccccccccccccddccccccccdd88dd88f3f3f0f0f2f2f0f0fcfcf0f0a8a8a0a0
  | 2, 14 => 0xffff0005ffffccff00ff88ff00ff00ff00ff00ff00ee000000001155115533ff333333ff3333ff33ff33ff22ff223300330022002200fffffffcaaaaaaa8
  | 2, 15 => 0x50505ccccccccc8c88888ccccccccddddddcc00000f0f55555f5ffffffffffbfbfbfbccccccccc888c88800000000111155550000ffff0505ffff
  | 3, 0 => 0xffffffffffffffaaccffcccc88ff88880033003355775577ffff0000fffe00003333333377773333ffffffffaaffaaaa0000000f0505050f3333003333330033
  | 3, 1 => 0xffff000fffff000fffff00ccffff00ccfcfcfcfcfcfcf8f8fcfc0000fcfc0000ff00cc00ff00cc00ffffffffffffeeeeffff0000eeee0000f0f0f0f0f5f5f5f5
  | 3, 2 => 0xcccccfcfcccccfcfffffffffffffffeefffffffffefeaaaafffcfffcfffcfffcfc00fc00fc00fc0000ff00ff00ee00ee0000333300002222cccccc00cccccc00
  | 3, 3 => 0xfcfcf0f0fcfcf0f0ffffcccceeeecccc03030f0f03030f0ffcf0fcf0fcf0fcf00000ffff0000eeeefffffff0fffffff0ffffffccffffffcc00cc00cc00cc00cc
  | 3, 4 => 0xff00ff00ff11ff11ccffccffcceecceeffff0000ffff55000000000f0000000ffcfcfcfcfdfdfdfd00ff00f000ff00f0fffffcfcfffffcfcccccc0c0ccccc0c0
  | 3, 5 => 0xfffff0f0ffaaf0a000ff00ff00fa00fa0000000000000055ff00ffffaa00aaaafffcfcfcfffcfcfc0000000055555500cc00cc00cc44cc44fff0fff0fff5fff5
  | 3, 6 => 0xf0f0f0f0f4f4f4f4fffffff0fffffaf0fffffffffffefffeffffccccfefeccccffffffff00030003ffffffffffffeeaaff00ff00ff44ff4400fc00fc00fc00fc
  | 3, 7 => 0xfffffffcfffffffcf3f3f0f0f3f3f0f0f0f0f0f0f5f5f0f00000000044004400ffff0000fefe0000fffffffffffffffaf0f0f0f0f0f5f0f50000000044440000
  | 3, 8 => 0xccccffffcccceeee3333330033333300ffffffffeaeaeaeaf300f300f300f3000033003311331133fffffffffffaaaaaffffff00ffffaa00f0fff0f0f0fff0f0
  | 3, 9 => 0xff000000ff0055000000000000001111ffff3300ffff3300fffffff0ffffaaa0ff33ff33aa22aa22ffffcc00ffffcc00000f000f000a000afcfcfcfcfca8fca8
  | 3, 10 => 0xfffffffffffffefef0f0f0f0f5f0f5f0ffffffccaaaaaa88fffffcfcfffff8f8ffffffccffffff883330333033303330ff00ff00bb00bb00fcfcfcfcfcf8fcf8
  | 3, 11 => 0xccccffff8888aaaaffff0000ffff1111ffffccccfafac8c8c0c0c0c0c4c4c4c4f0fcf0fcf0fcf0fcfffffff0fffafff0ff00ff00ff55ff00fffff0f0fffff5f5
  | 3, 12 => 0xfffffcfcfefefcfcff00ff0fff00ff0f00cc00cc00880088ff33ff00ff33ff003333ffff2222aaaaffffffffeeeeeeaaffff0303ffff0303ffffffccffffeecc
  | 3, 13 => 0xf0f0fcfcf0f0fcfcff000000ff5500000000fff00000fff0f0f0fff0f0f0fff0ffffff00fffffa00fffffcfceeeeecec0000030300000303fffff0f0fefef0f0
  | 3, 14 => 0x3030303020202020000fcfc0000fcfcffccffccffccff88fcfcfcfcfcfca8a8ffffffffffeeffaaf0f00000f5f50000ff00ff00fe00fe00cccfcccfcccfcccf
  | 3, 15 => 0xffccffc0ffccffc0ffffffffffeeeeee00ff00cc00ff00ccfffffff0ffaaffa0fffcfff0fffcfff0cccc0000cccc4444fcfcfcf0fcfcfcf0ff03ff03ff03ff03
  | 4, 0 => 0xffff0000ffff4444ffffffffffeeaaaafffcf0f0fffcf0f0030f030f030f030ff0f0f0f0f0f0f5f5f000f000f500f500fff0fff0fff0aaa0ffccffccfeccfecc
  | 4, 1 => 0xf0f00000a0af3f0f3f0f3f0f3f0ffffffccffaaff880003000300030003fffff0f0eeeee0e0ffffffffeeeaeeeaffffffcceeeeeeccf0f0f0f0f1f1f1f1
  | 4, 2 => 0x110011fffffcfcffffa8a8ffffffffaabbaabb00330033002200220000003300000033ffffffccffeeffccf0f3f0f3f0f3f0f3ffffffffeeeeeaea
  | 4, 3 => 0xfffffcf0fffffcf0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x140400cc02004003
  | 4, 0, 0 => 0x201420069000040020301f40001e030070750000080703c164000020700c06d0000140c068154000020301906100003017058154000140040004d00001407048114000100080503d0000140801c0e40000203407019000008050300b400002028070250000140801c064
  | 4, 0, 1 => 0x20140c0690000b02b06c154000020142a06d0000080c05c1640000c05c290550000a02701c094000020140f0610000082601c0040000201c190450000782501c1b400001090090550000140801c234000020341b0610000140c088034000020140c0850000140806c184
  | 4, 0, 2 => 0x20cc0703d0000300706415400002030170a50000080c06c3240002001c290550000143105c1540001e0300706d000008010243040002f0200706d0000140406c1540000505c110550000142001c124000020301f0610000082e01c2d40001e0300700d0000080c02c164
  | 4, 0, 3 => 0x100780c06d0000400c06c3b4000100140c0e90000080502c114000020140406d0000080c06816404005030060e540000824024384000020dc0706d0000080505c1140000d01c1b055000008360301b400002028070d50000140c01c1240001e0d00706d0000082c0ac1b4
  | 4, 0, 4 => 0x503017055000008410301a4000050303a06100003007048164000400780c06d0000fc0801c1b4000100140c0490000300707c1540001e030070190000f80c06c3d4000050303c0550000080d01c034000020143105d0000142005c1540000501c0f0550000140801c034
  | 4, 0, 5 => 0x20140c0f100012402090094000100080c065000008050800b4000021200711d0000140c118124000020140c11500000805068114000020300b11100000805080174000050300b0550000780c06c1840001e0300710d0000301b0603b4000050d0031090000080109c094
  | 4, 0, 6 => 0x80501c4c40000801c1b0590000780706c114000100080d06d0000080501c4b4000100140806d0000084a01c0f4000020141a11d000014070e811400005030120610000700c06c154
  | 5, 0, 0 => 0x20300700c5d50005c0080516c1b5000100085a0300650000201459060115000051600700c155000020fc1b060115000570fc0c06c155000560145501c0350000515007018155000050804606c155000020140706c53500010148050300350002f1440706c505000100080513c115000020b80706c4e5000100080c134165
  | 5, 0, 1 => 0x100f80c06c6750000201466030065000100306506c165000050900708c155000050300713c0350002f01c1b044155000100080519011500010008050941b5000020b02601c4f50000c01c6305815500010014620301b5000021840c01c1b5000050301b1801550000501c1b1381550005f0140c01c595000020140c01c5e5
  | 5, 0, 2 => 0x10008051d0115000100147306c1550003e0300713c67500005030031c842500005080070d4155000050307101c0350000c01c4f0a4705000020140c00c6f5000100086e0d01b50000501c6d044155000020140c1b04f50000c01c1b1ac6750006a0400503003500000008050300b4000050306913c155000020140c1a01b5
  | 5, 0, 3 => 0x50300713c155000100083f0901b5000020140c1fc185000020147e00c11500002014070747d5000020140c0187c5000020140c1ec185000020301b0607a500010008050d01d500002014790300650001000878030095000021dc0c01c1b5000020140c0881b5000021d84a0301b5000020fc0708c115000020307506c165
  | 5, 0, 4 => 0x490a005030035000020140c2241b50000713c29044155000020140c220805000100080506c8750003e0040c06c155000051980c2181b5000020140c08c42500010008850301b5000100140c00c595000100140c210155000020140c20c825000100083f1441b50003e0d00706c1550000220405030035000020301b200165
  | 5, 0, 5 => 0x100080524c1b500002090072307a5000020141b2481150003401c1b024155000020140c1d4065000020300706c915000900406e0300350008f0140c06c155000560140306011500010008050308e500010008050308d50001b060110581550000201424230425000101b80c06c8b5000020142406c385000020140c228425
  | 5, 0, 6 => 0x20140c01880500010014980300350000201c4f044165000050801b060155000020140c25c965000020141b11c185000020140c224845000901b80c0741850000201403044425000010301b024155000100140c164155000050200706c505000052542401c8c5000940140c118035000100fc0c06c15500005030071d0155
  | 5, 0, 7 => 0x10274050301b50000501c1d044155000020940706c165000050308913c155000050309c06c155000020306c06c165000100140c26c155000020301b0a44250000c1a41b058155000400140c00c155000020cc0c06c1850003f0300713c155000020140c2209a50000201c0904499500010008050801b50000503007048035
  | 5, 0, 8 => 0x50800708c155000020140c224595000021281b06011500010008050808450000c01c4f24415500005030a206c15500002014a103006500002014a000c1150000527c07278155000020142001c2d50000501818044155000020148411c185000050304600c155000020fc0c01c595000020142001c4f5000050301b0e0155
  | 5, 0, 9 => 0x20140c2b81b5000ad0980706c155000ac030070241550000c01c632ac1550000203007164915000aa0140c01c1b5000490085a0301b5000052a4072a0155000100080c208165000020d007074165000100140c06ca75000a60140c00c185000020bc0c06c18500002014070b4035000052940706c155000a4014a301c035
  | 5, 0, 10 => 0x211803044165000022c40c01c4f5000100140c13c675000051600706c15500002014b001c595000020142501c065000a40142706c1850000c01c84058155000022bc0c01c1b5000020140c1b00650000503069018155000020cc2401c8c5000050300713ca75000051cc072201550000c13c29054425000020140c1b4185
  | 5, 0, 11 => 0x22e00c01c09500005030072dc15500024030070a4155000020bc0c01c235000100148606c11500002014070244e50004900805030b65000020140c01cb550001000805030b45000022cc2601c0350003e0300701867500010008480301b500010008b2024115000020140c1d0825000020300706c5d5000020cc07230305
  | 5, 0, 12 => 0x2014790d00650000501c1b1f4155000021200c01c4f5000a40145108c1850000201407220875000100143406c155000020300713cbb5000020b02600c1850000501c4f044705000050301b2e8155000020143401c8450000c06c292e41550006a0145101c235000021b83401c065000020304f0584250000503003054965
  | 5, 0, 13 => 0x2030c0060165000020fc5101c06500010008051501b500005030072fc15500010008051cc095000980300700c1650000201c88044165000a40142701c235000050d00713c1550001000805030be5000050301d054425000020140c0749650000c01c59058155000020304f0a4185000bd0140c06c9650005c0085a2f01b5
  | 5, 0, 14 => 0x10320050301b50001000805090c750000503003060155000101280c06c15500010318050301b50000503007038155000900400c06cc5500010008c40300950004900805030c35000020143401c595000050040c13c155000020147e06c115000020140c308185000020301b2e4165000020140c01cc15000050300713c845
  | 5, 0, 15 => 0x51b01b04415500010008cc0d01b500010158050800350004a0300713c1550000203023060165000100080506ccb5000020140c220825000020143401c9b50001000848030595000020140706cca5000050301b0543d5000020140c164c9500010008051cc03500002014010305950006e030070188b50080503007018396
  | 5, 1, 0 => 0x2030d101c4f50000c13cb9058155000100140c21059500010008d00981b5000021280c01c59500005030890181550000508003054425000900406e0301b5000020908c060165000020142000c965000100082033c0350003f03007018155000050300700cce500002014cd2f0885000020140c0741850000201407208115
  | 5, 1, 1 => 0x2014cd2f0065000400140c06c1550000c01c1b2ac155000020140c01c3a50001000805030635000050300700cd350000200c18044165000050304f108705000050300706c1250000201420024185000901b80c01c4f5000021200c01cd250000503063060155000a40400500c115000020140c2e406500010008051541b5
  | 5, 1, 2 => 0x560143401c035000050304606c1550003401c1b05815500010008d8030885000020140c35c1b5000100083f030035000023582001c35500002014d50301b500002014071fc115000052540706c115000050302b06c155000020d00700c095000100080c25c16500002014071ec1150000c01c1b3501550000201c1b0447a5
  | 5, 1, 3 => 0x20140c00c385000020300706c3b50002c0981b0544250000509c0c01c595000020140c37c185000020b02606c965000de008cc06c1150000513c110544250000c01c030a4155000023740c01c1b5000010301b05815500005030dc06c1550001000824098095000db0140c220155000023680c06cd950001000873360885
  | 5, 1, 4 => 0x2014e201c1b5000050d00701815500010008053841b5000021181b0441650000506cb90441550000203007234e05000901b80707411500002014a501c03500002014070b4845000050300705c155000020780c01c1b50000201464044965000021200c01c06500002030060584250000503046210155000401b80c06c8b5
  | 5, 1, 5 => 0x5030e806c155000052600c11803500002014462201150001001403044e75000020140c3981b50000503006324155000050040c018155000020144f060115000020304d060165000053940c01c035000100082606ce45000050800738c155000020cc0706c115000021d80c06c165000022b00c0d4185000a40fc5101c035
  | 5, 1, 6 => 0x100080c3ac165000020140725c115000020bc0706c1150003e0301b0606750004a0300701815500002014032001150000210005018115000100086e2941b5000100080508c115000021200c01cea5000020142506c185000020140706c4e5000103a40c06c165000020142501c43500010030030581550000201476030885
  | 5, 1, 7 => 0x23bc0c01c0950000201476030065000a4014ee01c035000021200c224065000050305100c425000100080506c5350000201446018115000050300710c155000053b40c06c155000020140700c7d5000021b83406c185000020140c1a44f500010008050d0035000100080c0741650000c06c163b0155000020140c00cba5
  | 5, 1, 8 => 0x900406e0d01b5000020fc2406c18500010008610301b5000901b80c06cba500010008f30981b500002014cd16c1b500010008051cc1b50000503007300155000053c80700c7250001b04416054425000020140708c3050000224c0706cf0500002014072104e5000023c40706cf0500002014340741850000206c11058965
  | 5, 1, 9 => 0x50801b054425000022140c06c185000100084a0300350000503003164185000020f83401c1b50000503084060155000020142006c965000100082033c1b5000020800700cf75000020140c01c4f5000020fc5106c1850000201488044965000020145501c065000023d80706cf55000100140c13c03500002014cd3d01b5
  | 5, 1, 10 => 0xfa1200c01c5950000201c4f0a4115000100082000c165000020140c234185000020140c01c6450006e0301b0608b50006e0300710c8b500002120b001c065000020f8010301b500005030f9220155000050300708c155000020fc2701c1b50001000805030845000023300c06cd950003e03007228675000100140c06cf85
  | 5, 1, 11 => 0x5030590601550000201407308115000020fc5101c2350003f0301b060155000020149306c1850000501811054425000100085a06c1150000201406044965000953f00c01c1b5000100140c13c155000051440700c50500056014070b4035000901b80c00c18500002014bc06cfb50000503007210ce50000503007228155
  | 5, 1, 12 => 0x20300706d025000020fc0c01c4f5000020140c06d015000024003401c065000100140c190155000053fc0c01c035000020980706cfe5000020142006c1850000501c0304415500002014073848850001000805030595000050300700cfd5000100083f0301b50000501c8c0c015500002358cd0900950003e0140c00c425
  | 5, 1, 13 => 0x8050301a4000020140700d045000020300713c9150000201420210185000020d00700c165000100090306cf050003f0300708c155000100140c1d01550000201407074115000020140c2244f5000a40145101c845000520140c06c9650000201c2304416500010008050309b50000c01c1b0a4155000020306906c165
  | 5, 1, 14 => 0x20140c2f8965000b20300741c155000a40145101c5950000233c0700c4e50000c01c4f00c1650000209ccf01c035000100082c09888500002014a901ca85000560140700c4e5000100140c06d0650000209807018e450005a0300706c155000020140c01c125000050301b4144250000201c1b14c165000de0085a0301b5
  | 5, 1, 15 => 0x10014a506c155000100301b058155000021200c06c185000022c809060115000020fc0c06d015000020147506c1150001e0300706c8b5000052600c1181b50010900805030885000022b00501c2d50005c008052f0975000020140c1a406500010420050301b5000020304f0a4425000020306806c165000021980c018165
  | 5, 2, 0 => 0x100082c098065000050d01b0601550000201407018535000020141b200115000020140c00c96500010008cf030035000050300713415500005030a213c155000053c86906c7250010c0307506d0b5000050301b2481550000c01c29164155000020140109c1b500010008050b4035000101580503003500002014070190a5
  | 5, 2, 1 => 0x20140c074425000901b80c06c96500005254660301b5000490086e0301b50000203007164165000020142401c0f5000901b83401c065000021840c01c0650000c01c092641550000508007230155000020140737c1150001001473220155000020140c06cba5000020301b0a4b950000c01c4f0581550000503003054425
  | 5, 2, 2 => 0x4a0301b06015500002014a501c9b5000900301b060c55000023100c02418500002014010304f5000050300730c155000020140703c305000560140c01c3a5000053350d06c155000100080c234165000020140c01cbf5000141280703c135000020308906c165000020143401c4f5000100080c06c5d5000020145406c185
  | 5, 2, 3 => 0x100080500c4e50000c13c292e4155000100080543c1b5000021200c1641850000503063054425000100089306c165000100084a0301b5000020140c01c0e5000100140c4381b500010008cc2941b50000203075018165000052600c06c965000020800706cf750001000805220875000022b0070d4115000100140c018155
  | 5, 2, 4 => 0x10008050311350000c01c1b448155000900082001c095000901b80c01c4350001000805030c1500002080cf00c185000020146c06c115000021280c01c4f5000100082006c165000020301b444165000051a41b044155000db008050307450006e0300706d105000020140c06c3d50001000888044165000560142000c185
  | 5, 2, 5 => 0x24128072301550000203089164165000100080506cca50001000878031155000102c80c0241550000c11803058155000a41440706c5d5000020304f2e41650001000805080885000100080c450e05000020140c2240650000501c0311c155000020142000c4250003e01c1b044675000020145506c1850000503084164185
  | 5, 2, 6 => 0x100085a030975000020fc0c00c1850003e0300706d185000020fc0c01c0e5000050300745c1550000201434118035000000140c01c3a4000100140c00cce50000201c2d00c1650001000805208115000052542001c035000020300701891500010458050301b5000020140c18c1850001000806044165000050301700c155
  | 5, 2, 7 => 0x20140c01d1c500002090260241850000501c03164115000050308601c5950000501c8404415500010008050311b5000020140c01d1a500002014b001c0650000c01c880581550001000805080065000020140c01911500002014760908c500002464050301b50000000801090094000020140c0ac1b50001000900030d25
  | 5, 2, 8 => 0x20144f044425000020143401c8850006e01c1b0448b5000a4040050900350003f1440706c505000054885101c1b5000a40145101d135000050304613c035000db008051cc885001210140c01c035000052600c01c235000024800c06d1f5000db00805030885000020151e474035000101480c06c1650000509c0c01c4f5
  | 5, 2, 9 => 0x20140c01c175000900300706c3b500005030072081550000501c59044155000100140c48c1b50003f01c1b044155000400140c13c155000000300706c3b40000233c0706c4e50000209c2601c0950000209ccf01c1b5000901b80700c1150001014805030885000a404005144035000020b02606c42500049008050901b5
  | 5, 2, 10 => 0x101480503006500005030dc13c15500010008cf0301b5000050304f2e4705000020300700cf75000020981b060e45000900780c01c1b5000020141b2e4115000021000503059500010008050b41b5000050304613c1550000201c031381650003e0301b19c42500049014620301b5000052600700c115000000780c01c1b4
  | 5, 2, 11 => 0x20150d06d25500010008052940350000c01c8a0241550000c01c1b1e8155000100080c00c1650001015805030845000fa0140c224595000020140c4901b5000100140c05c155000103200c06c165000490140c06c1550000c00c18058155000100084803006500002030070185d5000020140c118595000020147306c965
  | 5, 2, 12 => 0x513cb9044155000020141b06053500002014074a011500005030a006c155000051980c00c1550000c01c03058ce5000020143400c185000020301d0601650000503084054425000020140c21096500010008b30981b5000020140c49c595000020140749811500005030071fc155000020142306011500005030071ec155
  | 5, 2, 13 => 0x12a0140c01c595000100080506c4e5000020140a01c03500002014660301d5000901b83406c1850000206c11058425000de3300c06c155000020140c01c0b5000023cc2606c1850001000805160035000050304f0549650001000805150065000020140c01c43500002014ed0301b5000104a4050301b5000050d08601c1b5
  | 5, 2, 14 => 0x5c014bc06c15500002080cf06c185000020140c1649650003f0301b0544250012b0140c01c035000b2030070a4155000103180503006500002014cd43403500002030072347a5000020fc0c06c965000021200706c1150000220405030065000102600c06c165000050304f00c185000900406e030885000140340704c065
  | 5, 2, 15 => 0x10008051b4115000020142006c4250001001498030885000a41440700c16500002014790301d5000020140c210185000020140c06d2c5000100140c06d18500005030640549650001000805090235000021280c00c185000020301b0243850000503059054425000400301b05815500049008cc0301b5000100080525c115
  | 5, 3, 0 => 0x50304f060155000900406e030065000050301706c155000330300706c155000022801b044165000020800306016500010008051cd155000100080508035500002014460b4035000fc0300706c1550000c1181b058155000020140c26c96500002014070b44e5000a4040050800350000224c0706c7a50000501c1b11c155
  | 5, 3, 1 => 0x100083f2f01b50004a01c1b0441550001001498030065000020140c1641850000201466080035000020d00706ce05000020fc0c06c1850000201406044425000020140c1912e50000501c8411c15500002014341181b500010008050304f50000503046220155000052542001c1b5000050301b4b4155000560140c01c125
  | 5, 3, 2 => 0x1001424230155000100140c06cd3500002014664c41b5000020151e4741b5000280406e0301b50000212007164115000100140c228155000050300725c15500010008051cd3050002f0300706c155000100080503064500005030074bc1550000503003200155000400140c018155000100140c08c155000a9030070a4155
  | 5, 3, 3 => 0x501c8416411500010008051cc745000100085a0901b50000c01c4f00c2950001000805030745000560140c00c9650000c06c16054965000100083406c0950000240c1b060f0500002014a001811500005030071b41550000503046018155000a40143401c035000020147606c115000140301904c185001080140c06c965
  | 5, 3, 4 => 0x100301b0a41550000201c1b138165000050d01b054425000000140c01c124000100080c06d025000020143406c9650000503088054965000a40145101c4f500002015320301b5000100085a1441b5000024000c01c7f5000020140706c0f50001001403044155000100080538488500002014070b4065000020144600c4e5
  | 5, 3, 5 => 0x20142d00c185000022cc2601c065000020153501c1b50000c01c43058155000050306c00c155000100080527c9e5000104d005030035000020fc0700c1150006a014a301c035000020142001d3350001401c0f04c165000020300706cf7500010008050741150002c0980700c155000d63680c06c155000021200c01c7f5
  | 5, 3, 6 => 0x20140c2884f5000021280c06c965000020140c06c92500002030070a459500005030073081550000233c0c00c185000100087306c1650000c01cc0058155000050304600cce5000020142000c805000101680c06c1550000503006054965000020cc0701811500010008050802350001e1b80c01c1b5000020140801c1b5
  | 5, 3, 7 => 0x903180c01c1b5000490080503003500002014070184e500005030074dc155000051980c06c155000020300713c165000020142501c1d500010008ad0981b500010008ac0300950000503007048ce5000020143401c435000020140c01d365000a40403f1441b50004a0301b054425000020b026018185000e90300706d0b5
  | 5, 3, 8 => 0x50301b1f01550000c01c8a058155000901b80c06c425000020140a01c1b5000020308d06016500002030071901650000503007074155000051e40c06c155000100080c06d385000052540c01c03500010008051601b5000021b83401c1d50000c01c23058155000020301b0605d5000020300700c7a5000100080c210165
  | 5, 3, 9 => 0x50300700d105000020140c18c425000901b80c01c7f50001000861030065000100080506c7d500010008051cc0650000224c1b060165000020143401c235000280143401c035000021280c06c185000051d8950301b5000100304f058155000020140c2800350002401c8c058155000a40145111803500002014790d01d5
  | 5, 3, 10 => 0xa40145101c885000020142001c475000020cc0c01c095000020146906c1150000203007191385000100080506d395000020300708c5d500010014f206c725000020801b0601650000700c1105815500002014460b41b5000020304f0a4b95000100080c164165000de008cc030035000050800702415500002014030604e5
  | 5, 3, 11 => 0xb2030090601550000201c1d0441650000519898030035000050307506c1550013b008050301b5000053c80713c7250000203114060e050013a0140c01c03500010008052949b5000100080c26c1650006e030070748b5000020140c44c185000100083f030885000140341b04c1850005c008052f0035000020b82001c035
  | 5, 3, 12 => 0x20d0070240650000503003060ce5000020140c05c035000050301b2001550000201403324115000020cc0c01c035000021200c01c8c50000201818044165000020140c01d3d500005030032e415500002014b801c8c5000020140c4f01b500002014660801b5000020301b0e0165000050800700c15500010008050300e5
  | 5, 3, 13 => 0x21280700c1150000503007504155000020140c221405000100093f0981b500002014200181850000212807230305000fa0140c01c4f50000501c4f00c115000050308601c4f5000100145106c505000024000c348185000100083f030065000d63300c06c155000050300737c155000050300713c7050013e00805030885
  | 5, 3, 14 => 0xa40145101c0e50000201544031435000020140c018385000ac030070d4155000101580c00c165000020140c05c155000021d41b044165000020bc0c01c035000a40142701c095000100141b0441550000201407508115000100146e030595000020144606c4e50000c01c29018155000020140721011500002014a501c885
  | 5, 3, 15 => 0x100083406c165000a4014bc01c035000020301b058ba5000020300706d4850001003088058155000020300710c0950000c00c160544250001051c050301b500002030030589650003e0306c06c6750000501c4f0441550000c01c4d058155000100080c06cd450001000805031465000024000c01d455000a40145100c185
  | 5, 4, 0 => 0x1290140c06c965000a40147609c1b5000021840c01c825000020148906c115000020140c02c035000020142d06c185000050940706c155000020154a06d495000a40fc5101c06500002014070d44e50000201407164115000050306c06c155000103e805030595000a40142701c03500002100050304f500002014a501c065
  | 5, 4, 1 => 0xa404005030035000021200c0181850014d0080c06d4c5000020140c3704f50001401c1904c1150006e0d00706c155000020140752c115000280082401c095000020140726c115000020cc2601c1b50000233c0c06c18500010008050d0885000020140c1184f5000052600c01c975000f201c1b058725000020142006c805
  | 5, 4, 2 => 0x22cc2606c185000020140c01c7b5000020300706c7a50003f0900706c155000100085a030035000050304f00c425000100080503017500049008050301b5000100140c208155000560140c21018500002030070381650006e0040c06c155000050d007074155000051e43406c15500002538050301b50001003006058155
  | 5, 4, 3 => 0x850300706c155000020146603003500002014cd474035000020140c2104250001000805080e35000a4014511181b500002014070187d5000100084a0308850003f1440706c15500010008050d00650006e0940706c8b5000020140c01c7f5000104a8050301b5000020140c018ba5000052540c01c1b5000020140c06d4f5
  | 5, 4, 4 => 0x50304f054425000020140c224825000020141b0604e500002014891641150000503007234155000020140c13c965000020fc0706ce750001409807000135000020145800c1850000203089018165000053c80701872500002014540181850000511803044155000020144f2e41150005101c1b058505000020140c2801b5
  | 5, 4, 5 => 0x20146d060115000020140c190965000020140c1644250000233c0700c115000020b82001c1b5000a40403f030035000020fc0c06c4250003f3c80706c1550000524c0706c155000100084a030065000140140f04c185000020142408c185000100140c438065000050315006c1550000201479030035000de008cc0301b5
  | 5, 4, 6 => 0x1000805030c05000901b80c018185000000080c01c194000020145501c1d5000101480506c115000020300754c165000050301b2e415500010008050300b5000020fc0c01c7b5000023300c06d525001510140700c115000050800706c15500002014200d41850001000805030435000490083f0301b50000501c88044155
  | 5, 4, 7 => 0x100140c00ce7500005334bc06c155000050300706d545000020140c06d2d5000052600c01c1d5000020140c13c185000020d00700c355000020140c1d09650000201c1b0445d5000020140c05c1b5000020141b324115000db0080c220165000a40145106c965000020cc0c01c1b5000020140708c4e50000514407018505
  | 5, 4, 8 => 0x20bc0c01c1b5000050908c060155000020147608003500010008a506c095000281b80c06c1850000201484324115000050308a06015500010008050302350002804005030035000022a40c01c295000050302306015500010008055581b50001000805090975000020140c01d5550000508007210155000020140c1d4035
  | 5, 4, 9 => 0x20140744c115000020301b058965000023582001c095000050304f05c15500010564050301b5000020d007018165000b10300706c155000020d01b024185000de008cc0309b5000020140c01c005000020140c01d585000050042406c155000024640503006500010008050308a50000514407038505000020140706d575
  | 5, 4, 10 => 0xc06c29060155000100140c25c155000100080500c115000480300706c155000a40142701c1b5000b201c090441550000c01c1b2ec155000052602001c03500005030b916415500010008052303050000500c18044155000560140c00c4250000501c0e044155000020140716447500002014a506c965000050301b568155
  | 5, 4, 11 => 0x240007348115000020301b4e0965000020149f278185001340140c00c18500005004f206c155000900406e06c11500049008050d01b5000100140c00c5050000501c03044ce5000020141d060115000100080c06c295000020140c01c1a5000020143406c4250000201473220965000020140c06c0b5000020140c220965
  | 5, 4, 12 => 0xa40fc5106c1850003e0300700c675000100085a0301b5000100149806c115000020140c018965000000140801c1b4000020142501c035000051500706c155000020300710c165000020143401c7f5000020140c1b0035000020142008c185000050300706d5b5000050306900c155000480300700c595000100083f030235
  | 5, 4, 13 => 0x901b82501c1b500010008050315e5000a404005030845000020315d06d4c50005c008052941b500010008b2031075000021b83401c0350000c01c8a0a4155000050900731c155000021280c06c425000400141b044155000050300713d5c5000c403007024155000022b42606c185000022b00c024185000020b80c01c035
  | 5, 4, 14 => 0x80d01c1b40000201407074535000051d80c06c1550000c3440706c155000900140c00c425000140301307c185000951280c01c1b5000020145806c185000051181b04415500010008054d41b50015f0140c01c4f500002014790d003500002030840601650004803007164155000100304f0a4155000a40fc2701c1b5
  | 5, 4, 15 => 0x50308606c965000051540706c155000b203009054425000901b83401c1d500002014660308450001000805031615000020149c00c115000022c80c024965000020140c06c7c50000c13c18058155000a40fc5101c23500010008050304d5000025800c01c595000020fc5101c0350002033c0700c1550001000805030b65
  | 5, 5, 0 => 0x560140721011500002014bc06d25500163030070a4155000051980c13c155000050300718c155000053c81b0607250000201c8c0c016500002120070181150006e0300700c8b50000203059060165000100080c02499500010008050808c5000020141b0607d5000100080c13c16500005090072a0155001620980706c155
  | 5, 5, 1 => 0x50304f1f0155000020140c1d41b5000020140c0381850000506c110549650000201466030595000025900c01c1b50001000805030c350003f0300700c155000052540c01cc750000501c0611c155040050301b41c1560000509c0c06c425000100080c190165000280142701c1b5000100140c074155000100140c1941b5
  | 5, 5, 2 => 0xa404005144885000020fc0c0181850009d0140c01c0350000259c0c01c1b5000020140c1647c5000024c80c06c165000100080c19138500002014760801b5000020140c06c805000020140c518965000020140c5981b5000020140c00cb95000020140c06d655000100080c1d01650002409807024155000a40405106c165
  | 5, 5, 3 => 0x2014a10301b5000020140c210805000020140c5a459500010008050313d5000490080c06c0950000509c0706c505000020140c01d415000100142000c155000100080500c475000100146e0304f5000100080c06d125000100140c5a01b5000020140738c4e50006a0142701c8c500002014cd2f0035000051441b060505
  | 5, 5, 4 => 0x104300c06d0b5000020301b060d45000901b807018115000140040904c30500010008a506c165000000140c05c154000a4040051440650002601c1b390155000100140c13c705000a40140c00c96500002030070247f5000021200c01c095000560300306016500010008241288c5000020042401c095000052602001c1b5
  | 5, 5, 5 => 0x1000805210115000050306906c1550001000873220165000fa0140c16418500010008052948850005601466030035000660301b058155000020140c00d6d50000203003058425000a409c4a01c1b5000020d01b060165000020140713c115000020300706d6c5000020140c01d6b5000051440708c50500005030075a8155
  | 5, 5, 6 => 0x501c1b14c1550000223c0506c115000100144f044155000020b80c01c1b50003e0300706c675000050d00700c1550000c01c1d0581550000501c8a0441550000201407190115000020142501c1b50000501c23044155000020143401cc25000020140c19088500010008051d1395000050780c01c1b5000021200c01c035
  | 5, 5, 7 => 0xc01c1b3148b50002c0980713c1550001000805164115000050316f00c155000f30980706c155000100083f06c11500002014071d0115000020140c01d6e5000051cc0706c15500010008052940650000503003324155000a4040052f00350004803007210595000050040c00c1550000c01818058155000100b02606c155
  | 5, 5, 8 => 0x20fc0706c3050000503007210155000903180c01c065000020b02601c595000020140c02c965000100080526c1150004a0300700c1550000706c29044155000050306c13c155000021000500c115000020142038c1850002033c0706c155000051980c01815500002014340181850001000861030825000000080501c0f4
  | 5, 5, 9 => 0x900082001c35500010008050307b5000100308606c165000020140c13c425001700140c01c1b5000100080c06c7a5000020140c01c8e500002014cd4340650006e0300706c8b50000201476030035001340140700c1150002001c030581550001000805221395000020140706c875000050302206c1550000c1d41b058155
  | 5, 5, 10 => 0x21200c01d715000020157201d715000020140c10c1850000503007164155000022b00702411500005030230544250003f0300706c155000020fcf201c1b5000020140c08c965000020145501c035000a4144070181650000c01c4f058705000021280c018185000560140c00c80500010008050307f500010014950301b5
  | 5, 5, 11 => 0xa40145106c425000050300700d745000050800713c0350000c01c1b244155000101580500c1150001006c11058155000050300726c155000490a06e0301b50000201c84044165000020143401cdf500002014075cc115000020140c300185000050908c0544250000201424230965000050308a054425000050308906c155
  | 5, 5, 12 => 0x900406e0301d5000280140c00c185000a40145101c7b5000020141b044ba5000140cc0703c1350001001488044155000100140c218065000104e8050301b50000713c11058155000050308900c5950000500c11054425000020140c00c1a500002014030449650010301c1b3c0155000020140706d755000050304f00cb95
  | 5, 5, 13 => 0x10008330301b500002030072081650000201c590441650000c1b01b058155000020140c22818500010014f20300350000233c5101c03500010008fc0301b50000c06c29054425000053c80706d06500002014075d8035000100142006c155000020140c08c185000050301b44415500002014074cc4e5000100080506c475
  | 5, 5, 14 => 0x100080c06d775000020140106c305000020140c06d6d5000100084a06c1150000201407038115000a40400c00c165000020142001c595000020fcee01c1b5000021680c06c965000020140c13c1750001001406044155000020148c06030500005030891641550001000805210475000050800713c1550002501c1b058155
  | 5, 5, 15 => 0x10008050309750001029805030035000cf0300700c155000100082f0301b500049008052941b5000490080c06c165000020140c01cb45000021200c01c1b5000020d00706d0b500010008733601b5000052540c11803500002014072304e5000050300700c6b500010008d80301b50000501c2d00c155000020140c2e4595
  | 5, 6, 0 => 0x50306c018155000020fc0c08c185000050300700d795000020142001c9e5000020fc07018115000901b81b06011500010008050306d500002030071fc165000de0080c06d785000950300706c165000020040c06d0b500002030071ec1650002c09807018155000020301b0a4185000020980700ce4500010008051cc975
  | 5, 6, 1 => 0x17b00805030825000a40400509c1b50000c01c1b17415500010008050317a5000b10300713c155000020140c1a4035000050301b32415500010008051cc8c5000021200c01c8450000201489018115000050040c06c155000000080c01c1f400002014013c81b500002030a006c165000021980c00c1650004900805030885
  | 5, 6, 2 => 0x100082c098035000020140700c5350004a0300706c155000022c80c41c185000020b80700c4e500010008050317e5000480300713c15500005030075f41550000c01c4f2ec1550005601c0304416500010008050301a5000100085a2f01b5000de008cc2941b50000c13c160544250000c01c8d058155000100140c06d7c5
  | 5, 6, 3 => 0x501c03138155000053c81b1c8425000a40bc5101c1b500002030070187a500010250050300350000203064058965000de008cc0308850006e0d00706c8b50000503084324155000050300713d0550000c13c290601550005c008bc06c165000a40400514423500049008050300650009301c1b058155000050804600c155
  | 5, 6, 4 => 0x2014760301b50000c06cb9058155000fa01407164115000020140731c305000021200c2241b50002001c1b058155000901b83401c035000020140c06d7f5000020144606c115000104a805030065000052540c01c065000021200c01c59500002030072ec5950010c0f80c01c1b5000a40145101c975000100080c13c295
  | 5, 6, 5 => 0x25882601c1b5000020157201c9e5000022c80c024425000020301b4b416500002030076001650000c01d14380155000020304f060165000810140c06c155000050300744c1550001000805030c25000020140c280065000020140c134185000100080c300165000901b80706c535000db008052201150005c008052f0885
  | 5, 6, 6 => 0x50300760c155000050301d060155000020145401c595001820140706ce75000103a4050301b50000701811058155000020300755416500002030644e0965000020140c06d815000020144621011500002030090609950000201420230185000020307500c165000de008cc030065000100140c00c155000021200c01c9e5
  | 5, 6, 7 => 0x1000824230165000140900904c3850001000805558885000020140c30c18500100030073481550000201c1b55c16500010008050301d5000050301b3b015500002030032001650000258c0c01c2950001000805030eb500002120b001c1b5000102f4050301b500002014660304f50005c008052f0065000100080c08c165
  | 5, 6, 8 => 0x1000803044165000a409c0706c1650001000805080095000a40145101cc25000100140c18c155000021200c224595000020140c13c7c5000020cc0c01c065000020140c224035000052600c01c845000a41441b060165000020140c06c1a5000020141b04496500005030b901815500005080070181550000c3440713c155
  | 5, 6, 9 => 0x20140c00d115000a41440708c165000052801b0441550000508003060155000020140311c1850000503089210595000021280701811500010009640301b5000020301b061125000a40140706d855000020140c2101a500002098070243050000203088058965000024003401c1b5000901b80c01c59500010009840301b5
  | 5, 6, 10 => 0xa401451018185000050304f060705000050309c00c155000052540c1181b50000501c2d06c15500002120b001c595000020904a230185000570140c06c155000050300700d065000a40145101c1d5000020140710c115000020d0070740950000201407019575000a40140801c1b5000020bc0c01c0650001000805080035
  | 5, 6, 11 => 0x100085a0308850000c01c0305815500002014840601150000209c4a01c8c50004803007018155000a40142701c065000021b80c06c385000020140c208965000020140c01d6a50000c018160544250001000805030df500000008050301740000203006058965000050800700cce5000cf0300706c1550010c0301b0610b5
  | 5, 6, 12 => 0x2014076181150002c0981b06015500002014a501c1d50000513c18044155000020146603088500010008ac03035500002014f9220115000b30980706c155000560144600c115000020bc0c01c0e5
  | 6, 0, 0 => 0x5600805030071658000140c01c4f018156000020140c3e40708d800000020140103003500090008050d00700d8002400203007074166000560083f0300706d800008050318806c966000000080c01818059400000100082c0981b5000020140c01c1d045800040020b00506c116000000080501c1b14d400050330980706c13600010008053301b04580061c020300706c166
  | 6, 0, 1 => 0x2406e0d00706d400008050302600c186000023180503007019800000020140c5bc035000900082403007025800008050300706c7a6000900080501c1b14d800000023cc2601c1b5000de0140c01c1b055800008980300706c16600000008051cc0706d4000080503006060116000000080503003325400008050300306016600010008240301b059800628026240c01c1b6
  | 6, 0, 2 => 0x49008050300706d80000002080cf01c1b5000140300706c131e9800040024fc050301b600000008051980c019400040022b0050301b600010008050900c221800008050300706d186000020140c00c84061800040020140c06cf06000000140c01c4f00d400040020140c06d1f600002014200300708d800290100140c01c03600002014243e407231800040020305106c166
  | 6, 0, 3 => 0x80c1d41b0594000080501c0302411600002014f901c03045800000100140c06c155000050300700c151c9800040020140c6301b60000000805030072114000080706c110590b6000020bc0c01c1b141800040020140c144886000000084a0300700d400008050301b2592e6000a4008050800700d80036c1000805030066000050318b01c1b055800008050308906c066
  | 6, 0, 4 => 0x26380501c1b045800008050300706cce60000501c1b04416055800240100140c06c156000020140c2800706d800008050318d01c1b600002014660300700d800050051501301818600187008050300701980037802014cc0301b6000900080503007211800000020800700c16500002100520140c06d800240021b80c01c06600010008050301b31d800008051cc0c01c886
  | 6, 0, 5 => 0x20140c01c593a9800000020fc0c01c1b5000020140c01c23055800040020140c144066000023580c01c1b315800240050300713c156000de008cc0300706d800008050300706d916000020149803007019800008050301b6401860000263c050300706d8000400201424030066000020904a0301b061800000050300713c155000020142001c03045800014cc0300706c156
  | 6, 0, 6 => 0x195008050300706d80017002014bc01c1b6000900083f0300706d800008052b40c01c066000140146d04c180458000a0021b80c01c1b600000008050308906d400008050300722815600010008050303406d800008056519301c1b6000a4040020141b04580036c020140c06c886000000080503007165400040020140c06cd96000020140706c116498000080c06c8c060166
  | 6, 0, 7 => 0xd60140c01c03055800000020140c01c9b50000503007018d2055800008330140c01c1b600010008050304f0558000080503007190966000900080503007165800008271280c01c1b6000020140c01d9706d8001580c01c1b058156000020142401c8c055800008050300706cd36000021000c01c1b059800008050301b19c426000db0080501c1b045800658020140c01c1b6
  | 6, 0, 8 => 0xa40080501c1b0c18000000240c0706cf0500090008050300726d8002c8050301b06015600010008056240c06d8000300706c0605815600010008053342406d800008050300713ca86000020304601c1b059800050330300706c136000050300700c8c0558000001403007064135000056500c01c1b0558000080503089018596000000400206c11059400008d6014660301b6
  | 6, 0, 9 => 0x40020142006d40004002030f906c166000022cc050301b0618000149f0300701815600000008050301b4454000410c0080c06c1660005c040020140c06d800008d60140c01c1d6000020154a0301b259800000100080522011500010008053345106d8000083e0300706c8b600090040023300c06d8000080501c0304415600056008050d00706d800008d601c1b024116
  | 6, 0, 10 => 0x20300706c1666d8000080501c1b04430600002668da0300706d800040020302606c096000022c8050300713d800008050308c018186000026640501c1b0458000082f0140c01c1b6000020143401c1b019800040020140c2f0036000020140c1191d00d80000805334ad01c1b6000020141b060116618000080c01c1b0a4156000100080c06c0905980015802014010301b6
  | 6, 0, 11 => 0x5f00805030070198004d0020140c01c036000560140c01c06055800008050300700c806000000140c11803055400008400140c01c066000020b0050800706d800000020140c13cb95000a40140c01c1b055800040020140c220096000140140706c1355d800400050300706c15600002100050301b2e980029002014f201c1b60001000805030f9221800040020140c01c236
  | 6, 0, 12 => 0xde148050300706d800290020fc2401c1b6000020140c0981b259800040053340c06c1560001000805090072318000001000805018115000100080c06c03059800000020140c22459500002014cd03007211800158021280c01c1b6000140140c01c0004d8000080c01c1b0248b6000050301b05815109800240021006e0301b6000050300706c15571800008050301b058966
  | 6, 0, 13 => 0x900300706c160558000000233c0c01c03500002678050301b061800008053c80706c116000020300706c16259800008050300706d9d6000a40083f1440706d800008054780c1180360015f0140c01c1b055800008051b81b060116000020140c6700700d80000002014070b4035000900080c01c03025800008050304601c06600010008050308306d8000140c0981b054426
  | 6, 0, 14 => 0x240c0c06c180598000099a0b02601c1b6000020900c01c06059800040020140c024066000100080501c0304580000005030072201550001000805030f9019800290b20145101c1b600002358050800700d800000020b02601c065000a4008850300706d8000082c0140701811600002014e50300706d800014cd0300713c15600090158050300700d800040020140c220036
  | 6, 0, 15 => 0x268405030076818000080503007018f0600010158020140c00d800008053340c01c596000100080c06c160558000080c14407018166000020140c01c4f0a58000080567c0706c11600000040520140c06d400008050300700c9a600002014a90300713d8000083f3340c01c1b6000020140c01c88259800040020141b044e760005c290051440706d800008050300710c1b6
  | 6, 1, 0 => 0x560140c01c033398000080c01c4f058156000020140c01c1b6898002903f0300706c1560006a008050301b0618000000203007234165000020140c00c15109800008d60140c6701b600090008050040c06d800008050300700d0b600010008051680c06d800000020300706c5d5000020f80501c1b0458000510001c13348116000140149f04c9e0618002900201c1b044166
  | 6, 1, 1 => 0x20140c01c062598000000201420118035000020140c1441b109800040020140c06d156000000084a0300706d400008cd0900706c166000a4008050800706d800668050300706c15600056014270300706d800008050301b21018600049008050040c06d800040020140c5741b600002014240301b1098000a0020142401c1b6000100080503088055800040020140c00c066
  | 6, 1, 2 => 0xde008050300700d800694050300706c156000000080501c03139400008cd1440706c166000020140c01c1b691800008053c80706c726000100140c3e48606d800008240300706c7a60000000805030843254002400503007018156000a4008053b80706d8000000224c0706c16500010008d60141b045800040021680c01c1b600005031a301c1b055800050ad0981b04c186
  | 6, 1, 3 => 0x500d01c1b04d4000080503007018d960018a0080501c1b0458001a8020140c01c236000020142001c1b045800040020140c018156000050300706ce70558000082c3582601c1b600010008050304f06d800008ac0140c00c186000000082001c1b0594000080501da606c1160005c0080c01c1b0598000140c13c1b06015600005254240300706d800240021280c01c1b6
  | 6, 1, 4 => 0x280140c01c1b055800000b20300702415500002015a70300706d800378901b80c01c1b6000000080c01d14381400170020140c01c886000020140706c8c0c18000000503003060155000a400805030230618000080c4501b060166000020140c0d007019800008050301b164186000a40080501c0604580000002204050301b5000024000501c06045800000020140c01d135
  | 6, 1, 5 => 0x90040020140c00d800158053340c01c036000cd0300706c160558000000201c0604416500002015a80300706d800008050900706c506000023580c01c1b42d800040051b80c06c1560003e0140c1b01b055800040020140c1901b600010008050301b22d8000001000805030035000050300701815339800040020301b0594c60006a0080509007231800008053c80c06c426
  | 6, 1, 6 => 0x2014cd14407019800008056ac0c01c1b6000020140c06d070618000146e0300713c15600187008050301b06180005007230130c0166000020140c06c9e061800000050300700cce5000020145101c1b141800000020140c074185000900086e0301b061800008053342401c066000de040021b80c06d8000140c01c1b055aa6000050300706da90558000080501c03044166
  | 6, 1, 7 => 0x23f0240300706d800008b20140c024186000020140c01c1b3f5800000020142001c06500002030f901c06059800170020140c01c066000020140700c84045800009630140c01c1b6000020f8050301b109800040050301b05470600002015ac0300706d800040020140c06c74600182008050300706d800240020140c074186000000090003007349400000900406e0301b5
  | 6, 1, 8 => 0x20140c1191d06d800008050307501c1b600000100050301b055400008052b40c06c186000900083e0300706d800158020300700c166000050300700c1519d80000010014980301b5000050300713c151c1800008d63340c06c096000020cc240300706d800290020904a01c1b6000000080506c11109400008053fc0c01c1b6000020146e030071658000080706c1139c166
  | 6, 1, 9 => 0x10008050301b495800014cd03007018156000020140c06c091098000300713c1b0a4156000022c80503003061800000a40145101c03500187008050300708d800008330300706c3060000251c050300706d8000140c01c1b054506000020158801c1b045800008056500c01c03600002014f201c1b14180004002014270301b600010008050301b3d58000080c01c1b3c0e06
  | 6, 1, 10 => 0x52540c3e40706d8000000215c050301b50000c01c1b3141605580058c050300713c156000023580706c1105980000002014a006c115000560140c06c03061800000020142000c185000023344a0300706d8003e8020140c01c59600134008050300706d8000140c01c1b680156000020140c01c1b201800000050304606c155000020904a01c1b045800040020140c06cd26
  | 6, 1, 11 => 0x10008051cc1b2218000000233c0c01c1b5000020300713c1b059800040020149f0301b6000020140c06c031098000500109007024136000020140c01c1b6c1800588050300706c156000020151e0304606d8000080501c06044e7600000008050309c00d400009af0140c01c1b600002014660301b445800040020140c06dae6000900080c01c1b025800008050300706dad6
  | 6, 1, 12 => 0xb20140706c11055800008050301b060e06000020140c06c9647d800158050301b060156000100080503088059800015b10300706c1560000000848030070194000099a0150d01c1b6000a40142409c0706d8000500c06c13060d46000900090003007019800040020140c00c35600002358050800706d8000080c01c06058156000100080c0981b059800290020140c01c036
  | 6, 1, 13 => 0x1b2008050300706d8000f8050300706c6760000540c0c01c1b0558000400203007220166000900080c01c030598001b80c0980706c15600000008b30980706d4000140c06c06060156000902906e0300706d800008053340c67c1b60001000805030262218001b80c01c1b058156000050300706c1d0558000080c01c1b0588b600000158050300721140004002014cd030036
  | 6, 1, 14 => 0x1a10140c01c1b055800009b60140c01c1b6000100080503006059800008240301b060166000020142403007681800290052600c01c1b60000c01c1b058151c18006d4020140c01c1b6000050900c01c09055800000020b02606c185000020b00506c18045800040026d0050301b600056008050300713d800008d601407018116001b30140c01c1b04d800000050301b054965
  | 6, 1, 15 => 0x22b0050301b061800290020fc0c01c03600002359000300706d800008050301b060f06000020140c438070198000140c6dc0706c156000000080501c1b13940004005334980301b6000020305106c18059800040020140c098066000020140c01c4f019800000020145801c03500000008570fc0c06d400008fc030f901c1b600000008051500701940000002014201181b5
  | 6, 2, 0 => 0x10008b20301b025800290560145101c1b600002668050300700d8000142001c1b00c156000051b80c01c06055800040020140c01c826000020140c01c0622d8000099e0140706c116000021b8010300706d800008270300706c166000000500501c0f04d400000020142401c235000050900c01c030558000400203007018166000053100c01c1b0558000080c1d41b0590b6
  | 6, 2, 1 => 0x50300706ce40558000140c01c4f06c706000020142403007075800240050301b060156000de040050301b0558000146e0300706c8b600000040020147306d400008050300706d526000020140c2f007221800008050300700c7260000000805080070d5400008050300706d856000021480501c1b0458000080c01c1b494166000050305101c0305580000002014071b4115
  | 6, 2, 2 => 0x14014cd434130198002c8050301b05442600000008050300713d400008051180700c1160001000805030a506d8000140c28c0706c15600005030074501b055800008b20140c06c966000023cc050900706d800008050305101c1d6000100080503006165800008050300700ce760000201424030060618000140c01c06054706000002406e03007019400290051440706c066
  | 6, 2, 3 => 0x20140c0d01b0618000001000805030845000020140706c84045800290020141b06011600056008050304600d800240020140c01c4f6000141280c04c0606180000805031b901c1b60006a0080501c1b0458000080503051018186000050fc0c01c1b055800170020140c06c966000fa0140c01c0605580012410008050301b600002015ab0040c06d8000140c01c1b055b86
  | 6, 2, 4 => 0x142401c8c0554000000206c18044165000000a06e0300706d400040020140c0189e6000000140c01c8a055400008050304f060156000023340c01c03059800000020140c01c64500002014270300701980000805030bc01c06600010008051cc0c221800000050300708c15500010008051b80c00d800014f20300700c15600010008050301b2658000a0020140c01c036
  | 6, 2, 5 => 0x10008056ec0c06d800378020140c01c9b6000022b00501c03045800008056240c06c186000100b0050301b0558000500501c135cc116000000088f0140c06d400564020140c01c1b6001ba008050300706d8000082c0140c01c84600000040050304f0554000140713c1b044156000020140c01c06495800040053300c06c15600010008050301b3398005ec1000805030066
  | 6, 2, 6 => 0xa40080501c23045800000020040c06c095000900083401c1b025800008050300706c82600000040020140c1654000080501c1b164116000050902601c1b0558003cc050300706c15600000040020fc0c06d400008050300713cce60000000805030071d1400158020140c01c8860003e0140c01c0305580037810008cc0301b600002014240800700d800000020d00706c095
  | 6, 2, 7 => 0xa4040020142406d8000080c0981b02418600002014cd09c0706d800040020140c190966000100080c06c163818000140c01c1b055bc6000903586e0300706d80036c100080506c1160005c04002014bc06d8000080c06c0906016600090290051440706d8000b0050300713c15600000008050801b0614000000501c0304415500002014201440700d800430020301b060166
  | 6, 2, 8 => 0xa4040050301b00d8000000201407074115000900086e01c1b04580029010008051441b6000026fc050300706d800000020140c2701b50000c01c1b0590b0558000082c0140c01c596000020140c01c0314180000010008050309b5000020140c6f8070198000140c6f40706c156000000300706c29055400100051b80c06c15600002358cd0301b0598000000210005030035
  | 6, 2, 9 => 0x900080501c1d045800008057000706c116000000080527c0727940029002014ad01c1b6000004d0050300700d4000000201406060115000020301b00c18059800040020140c06c3560014d040020301b059800158020140c01c06600010008d61b80c06d8000140c01c03024156001870080501c1b045800008051980c3e41b600000008050301b0e14000140c3e40700c156
  | 6, 2, 10 => 0x2120050300706d8000500523013060306000100080503046221800008052600706c11600000008050800708d400008050300706c7b600090008050304600d800014200300700c15600002014010900706d800170020140c01c236000020140c01c0311d8000140c01c1b05505600000240401b80c06d400040020142406c116000020140c06c1610980004002704050301b6
  | 6, 2, 11 => 0xa40080503007211800040020140c06d496000020140c0240606180024002014a501c1b6000900080c01c1b059800008051980c06c036000d60f80c01c1b055800000a40fc5101c1b50000501c1b044f50558000080c01c1b0587a6000140140106c130c180000805030f901c1d6000020140706c1114d800008050300706c7f6000020140c0981b109800014f20980706c156
  | 6, 2, 12 => 0x2358053340c0198000080c06c18058156001c2008050300706d80036c050300706c156000020140c5741b365800040020140c01c97600000008051cc07221400628020140c01c1d6000020300713c29055800290100140c06c156000020141b0601139d8000080c01c0616416600000008ad0980706d400000022b00c01c095000100080c06c163c1800008053340c01c4f6
  | 6, 2, 13 => 0x20140c01c84045800000140300704c1f500000040560140c00d4001580501c1b00c116000560140c2180706d800000020145801c1b5000000400c06c16055400290050300713c15600056008b203007025800240020140c01c886000000080c01c840594000140c13c1b054426000022c80501c03045800378020143401c1b6000026642c0980706d800158020140c00c186
  | 6, 2, 14 => 0x400503088055400290020140c01c5960000240005030071658000000c01c4f058155000000140c00c15109400008051980c06c156000020140c1901b2598000080c01c1b058ce60000000805030032594003580c01c1b024156000050040c01c1b055800040050301b04415600002030070189e059800008050300706dc36000020140c00c06061800040020301b058966
  | 6, 2, 15 => 0x2014f40300706d800008480140c01c596001990140c01c1b05580000805031a301c1b6000142c80c04d07061800009a10140c01c0360001000805030882598000140c01c4f04415600002014203e40700d8000080516c0c01c1b600000040020143406d4001582c0140c01c0360002c0300706c16055800000020140c06cba5000b20140c01c8c0558000144a0300706c156
  | 6, 3, 0 => 0x140300704c061e98000080501c1b044e0600000014f201c1b1c94001580501c1b044156000021000501c1b045800040020140c06cc56000900080501c1b1f5800014f20306906c156000050300706c30055800008050300707415600010008050301b661800008050306501c1b6000000080c01c5905940024010008050d01b6000050318801c0305580000805031c401c066
  | 6, 3, 1 => 0x501c1b01811055800008051180706c116000050319301c1b055800008850900c01c1b6000020140c01dc706d8000500501cc704c30600056008400140c06d8000080503007019c66000a40082401c1b05980000805030060601560000240005030072798020140c01c1b41c15700010714020140c22180000805030071641160005c0085a0300706d800008050304f06c186
  | 6, 3, 2 => 0x900080c01c1b41d80000805030bc06c966000020140c7200706d800040020140c06c236000051b80c06c18055800008050301b0608b600002014cd0304600d800040020140c01896600000040021280c06d400000020140c01c0e500002014760300706d800008050300710c8b6000a6008050900706d800290021440706c166000140140c13413061800000100140c018155
  | 6, 3, 3 => 0x140300904c18265800008050300700ce46000020900706c11059800240020140c00c186000100080506c09045800378100080503003600010008053e41b045800040020146e0301b6000020f8050306c06d800040022c80c06c166000100140c06c151c98000080503007018ce6000053c80c01c1b055800008050301b00c80600056008050304606d8000500c01c13600166
  | 6, 3, 4 => 0x20140c5a00706d8000140c01c4f054726000000083f03007019400000901b80c06c18500010009ca0140c06d800008d60900c01c096000020140c28c0700d800240050308601c1b600010008051980c06d800040050300700c156000020140c01c1b7258000140c68c0713c15600090008b203007025800040020142406c8c60005c040020301b0598000b00503007018156
  | 6, 3, 5 => 0x2014240800706d8002900c01c1b05815600002015441980c06d8000500706c1355c16600010008050301b1c1800000020140c2240650005c040020140c2218000080572c0c01c1b6000022b00501c1b0458000082c098f901c1b6000020142001c030558000140c67c0706c15600010008b20140c221800008051b80c01c4f6000050301b060151c1800000051440706c505
  | 6, 3, 6 => 0xa400805144070198000080501c1b31c116000020140c01c4f1c1800298050300706c156000020140c06c88259800008050805101c1b6000027340503007019800040fa008050301b600002014cd01c06279800290020142401c066000100080503007075800040020141b00c11600010008050308606d800009cc0140c01c1b6000a4158050300700d8000f8050300706c156
  | 6, 3, 7 => 0x5031cf01c1b0558003e8050300706cce600002358050300721180000002100050301b5000900140706c11055800008d61b80c01c066000020140c01c1b73980004002014cc03003600002014270301b061800009941280c01c1b6000001580c01c030594000080501c1b0449660010c0080c01c1b42d800050330300704c066000020140c06c183d5800040020140c00ce36
  | 6, 3, 8 => 0x5c040020140c019800158020140c06c966000020142401c06045800040050301b230156000020140c06cd2061800009c10140c01c06600010008b20140c01980000805031d101c066000020140c01c1b141800158050300700c116000a40145101c1b08d800000020300706cd4500010358050301b0558000300706c11058156000100082c0140c00d80000805031d001c236
  | 6, 3, 9 => 0x50300713c8c0558000080501c1b044d96000003e80503007165400358050300713c156000141280704c06045800040020141b04415600000008050304606d400000020d00706c165000a40080c01c1b1758000502601c0904c306000023cc050300700d8000080c01c4f06c2960010c0140c01c1b0558000a0020fc0c01c1b600090008400140c06d800158050301b054426
  | 6, 3, 10 => 0x140140704c0655d8004000503007018156000053b80c01c1b0558000080c01c06058f060018a0140c01c1b055800000020040c06c16500090008050304606d8000140c06c06054426000900083401c1b059800014200300706c1560000258c050300713d800378020300706c0960000201407018110c1800008050300706dd260000036c020140c221400008050301b018966
  | 6, 3, 11 => 0x274c050800700d80000805030030d418600002588050300706d80004002014da0301b6000020b02601c1b0558000080c0981b060166000a40084a0300706d800008d60140c01c596000020300700c1642d800040020142001c036000140904a230130618000080501c4f044156000020149f0301b061800008d60fc0c01c1b6000900080c01c1b3818002900503007018156
  | 6, 3, 12 => 0x50300700c160558000140c7580706c156000020140c1b01b05580004134008050301b6000020142409c07231800009d50140c01c1b6000000300701816055400040020140c20c0660006a0080528c0706d800008056500c01cc76000100080c5741b059800000020140c11884500002750050300700d8000140c01c1b00c156000020140c01c1b5158000080503007230596
  | 6, 3, 13 => 0x23e40706c11059800009da0140c01c1b60000c01c1b058151c9800170020140706c1160003e0300706c1519d8000140c0980700c156000057640c01c1b05580004002358cc0301b6001d80140c01c1b055800240a40140c01c03600005030070181105580075c020140c01c1b6000022c8cd03007025800008d60140c01c9b600002015b10300706d8000080503007210476
  | 6, 3, 14 => 0x20140c1188600d800290100080503003600000008050301b259400000020142001ce35000020140c76c0706d800008660300706c1660001000805030884558000080501c03044f56000050300700c84055800000020143401c065000020fc0c01c1b141800008054880c01c1b6000a4008050300744d800040020140c6701b600002480050300706d800240100080c06c096
  | 6, 3, 15 => 0x50310d01c1b055800000100080c00c1650000201c1b00c110598000080c2180706c166000050300706ddc055800008050302601818600010008050301b269800240050301b05442600002014203e40706d8000140c01c6306c15600090008050301b25980036c020140c01c036000020140c01818059800040020b0050981b600000008050040c019400240020143401c066
  | 6, 4, 0 => 0x241280c01c1b055800008d60300700c09600002014010300700d80004002774050301b6000100082c0980706d800040020140c00c116000020140c6dc0706d8000080503007024306000a4014270300706d8000080520c0706c11600002014950300706d8000300706c09054676000900080c6300706d800014cd01c1b04415600056008050300708d800008d61006e0301b6
  | 6, 4, 1 => 0x2014f901c06045800158d60140c01c0360000503007018151c9800008051b80c06cba6000d60300706c16055800008b20301b024186000020140c5bc0700d8000082c0300700c1660001000805030884c1800008050900c01c036000050300706d90055800009de0140c01c1b600002100053340c06d800158020142401c8c6000000084a03007019400040020140c06d0b6
  | 6, 4, 2 => 0x20140c01c030c1800008050300777c1b6000020146603007019800008051d8240301b6000020140c13c15109800009990140c01c036000020140c1d41b059800008053340c1181b6000020140c01c1b44180061c020140c01cc2600000008050300710d4000300706c8c058156000026b00c01c1b0598000080501c0901811600109008050300706d8006d410008050301b6
  | 6, 4, 3 => 0x100080c2f01b059800008050319301c036000020307501c1b059800040d6148050301b6000140301b04c181e9800050770300706c136000020140c01859061800040020140c22074600002358050d00706d8002406e0900c01c1b6000023d8050300706d80037810008050301b6000000080503007301400240020140c01c436000560080501c030458000080706c11058156
  | 6, 4, 4 => 0xa4008570140c06d800008050301b2e4156001870080503007075800008051b80c00c186000020142001c1b055800008050301b060996000900086e03007075800040020140c62c1b600000008050308406140000805198980301b6000022c8050301b109800008d6014010301b6000020140700c06045800008050308601c0660013a008050300706d800008050304600c806
  | 6, 4, 5 => 0x80503007229400008050301b060ce6000d60140c01c060558000140706c1166015600010008050301b54980000805030062781860000000805030f9221400000020140c01c235000b30140c01c1b055800040020140c2f0886000000a0050300700d400000560140c118035001340080c01c1b059800008053c80c01c03600002780050300706d800240026240c01c1b6
  | 6, 4, 6 => 0x20140701811055800008050300706de36000020140c67c0700d800008050308901c1b600000040020140c13d4000080501c4f06c116001e2008050300706d800009e10140c01c1b6000140142406c130e18000080c6700706c1660002c0140c06c18055800008d61280c01c1b6000100080506c11059800240020140c01c236000050300723006055800000050304f060155
  | 6, 4, 7 => 0x20140c06c965258000082c0140c01c4f60001000805030bc019800008057900c01c066000100080706c110598000502401c8c04c7a6000050300706c1529d8000000201407230305000020f8050300700d800000020140c164185000a40080c01c03059800008050300706cfb6000100080c06c88059800240020142401c8c6000000083f0301b061400008053340c06c966
  | 6, 4, 8 => 0x100080501c88045800040020140c018d26000020142601c1b0c1800240020140700c11600002014cd0301b365800008050800c01c0960019e0140c01c1b055800040560080c06c166000100140c06c1519d800290020142406c186000020300706c9a0598000146e01c1b04415600000040020140c191400298020140c01c036000020140706c1122d8000080c06c18058e06
  | 6, 4, 9 => 0x1030300706c16055800040020140c00c8c6000520140c01c1b055800040020142001c1b6000de040020140c26d800008050300706d11600010008056500c06d8004d0020140c01c06600010008d60140c00d800050330301b04c186000020300700c1105980000805031bd01c1b6001ba040020140c06d800000020300706c2950001401c0904c11265800290020145106c186
  | 6, 4, 10 => 0x20302601c1b42d800000020fc0c01c23500002704050301b0618000140706c1105470600000040020140c1d14000405600805030886000020140700c11795800009d40140c01c1b6000002406e01c1b0454000140c01c4f054676000100080c06c06059800009d30142001c1b600000290100145106d400008050301b0d4186000a4008570fc0c06d8000080c06c16054426
  | 6, 4, 11 => 0x2014ee0300700d800040020140c220066000141281b04c18045800628020140c01c036000100080527c0c0198000140c1180700c1560001000805334bc06d800008050300706d056000020140c01c1b5f1800008057980c01c1b6000020140c67007019800240020300702406600010008050301b209800008050d00706c1d6000a40080509c0706d800008050901b060116
  | 6, 4, 12 => 0x279c050300706d800008d60f80c01c1b6000a4008051440708d8000140c01c1b210156000a40140c06c180558000080c06c18058f06000100080501c06045800008050308901c596000901b80c3e40706d80037802014a501c1b6000de0080c01c1b059800008052801b044e760006a0140c01c1b055800000021680c01c1b500002014f20980706d800290020142401c236
  | 6, 4, 13 => 0x280080c01c1b0258004a8020140c01c0660018a2406e0300706d800050050306d04c186000000300713c290554000405600805030066000027a8050300706d800008050300706de96000020144606c0304580000805030462181b6000027a0050300706d8004d0022c80c01c09600010009000140c06d800000022c80c01d075000020140c01c1b6498000080509c0706c116
  | 6, 4, 14 => 0x50301b060110558002b0050300700c1560006a008850300706d80000010008052941b5000a4008050300713d800008050300605442600010009eb0140c06d800008050300706c5d6000020140c01c0642d800008053340c01c236000020140c13c1b109800628020145501c1b60000015805030030614000000c06c18058155000140cc2401c8c04d800378020140c01c886
  | 6, 4, 15 => 0xa40140c01c23055800000020140c00c425000020146e0301b259800030074501b05815600000008050d01b0614000140c01c1b16415600090040020301b059800000020140c01c4d5000140cc07230130c18000080501c1b045ae600002031ec01c1b0598000082c0140c11803600010158051b80c06d8000400257c050301b60005c008050300725d80061c020b02601c1b6
  | 6, 5, 0 => 0x80c01c09265400000020142001c8c5000020140c01c4f045800240020143406c186000de00805030070198000080501c030d4116000db040050301b055800008050300706ded6000052600c01c1b00d80000010008051cc885000020140706c880458000146e0301b05442600000014660301b055400000020300713c165000020149f01c1b04580015805030a301c036
  | 6, 5, 1 => 0x1870140c01c1b0558000140c01c1b27815600002014201180700d8000082c0140c01c886000000140c01c1d0554002406e0300706c15600002014f20306906d800008050300706c30600002014cd01c03045800008050318801c03600002664050300706d800008050310d01c0360000235900030070198002401000805030886000020140c06c18315800008050301b061986
  | 6, 5, 2 => 0x84a0301b061400008d60300700c16600010014240301b055800008050304606c80600005031ee01c1b0558000080501c1b39cf56000900140c01c1d055800000020140c01cc35000020142403007211800000050300606015500002014250300706d800290100083f0301b6000050300706d070558000300706c16054676000020904a0300700d8000140c06c15108706
  | 6, 5, 3 => 0x20141b02418045800040021e0050301b6000022c80c06c18059800040050305106c156001510080501c1b0458000140c06c18054726000020140c01c630558000086e0300706cd96000100099a0140c06d800000a41440706c165000020140c144072118002c80503007024156000052600c01c1b055800040020145b0301b6000020140c06c23061800009940300706c166
  | 6, 5, 4 => 0x2728050301b061800008d6014cd06c116000050304f06cb90558000085a3340c01c1b6000020140c0d007075800170100085a0301b6000052b40c01c1b05580000805030077c01b6000020140c7bc0706d800008050901b23018600010008050301b1c9800014240300713c15600002204050300706d800008053c80c01c1b60000201407018110598002401000805030066
  | 6, 5, 5 => 0x80501c0311d400290020142001c2360001000805031f106d800000020300706d125000022c8051980c06d800008050301b060706000b20140c01c03055800008050900c01c596000020140c01c4f1c9800009d30140c01c03600090040051b80c06d800040020140c06ce76000020fc240300706d800290020140c118036000050305101c4f05580000805031a301c4f6
  | 6, 5, 6 => 0x40050308606d400040053c80c06c156000022cc050300700d8000140c01df206c15600028040020140c06d80000010008b2030095000022c80706c09045800158020300701816600005030070181519d800000020304600c165000020f8050300706d800008050305101c596000fa008050301b0618000502423013060166000000142001c030554000080506c03060116
  | 6, 5, 7 => 0x4300c01c1b42d400008054782001c036000a4008050300722180000805031f401c1b60000029005144070194000082c0140c00c186000000140c01c4f1c1400040023340c06c166000020159403007019800000020904a01c8c5000020140c118030458000080501c03045986000020140c00ce3061800040020140c06c976001f3008050300706d800240101b80c01c1b6
  | 6, 5, 8 => 0x50300706ce00558000080524c0c01c1b600002014f10300706d8000080506c18044156000100f8050301b055800100050300706c15600056008050301b10980004002014cd0308860001401c1b04c111e980029002014070189e6000020140c01c062098000080501c0616411600002015f5030070758000140c06c8c060156000053c80c01c4f055800008b20140c018186
  | 6, 5, 9 => 0x20140c01c4f231800050da0301b04cd96000020140c01c88045800000100141b044155000020146e01c03045800008d60140c01c4f6000020140706c1126580000805030076981b6000db158050300700d8000000201407210115000900080c01c030d5800008050300706df66000026840c01c1b0258000140c01c1b1ac156000000080c01c880594000080501c1b045e56
  | 6, 5, 10 => 0x134008050301b061800008570140c01c1b6000000b02601c1b0554000b00501c1b044156000020140c3e4072118000000501c4f04415500002148050300700d800040020140c06c506000020140706c11339800008052800706c1160018a008050300706d800040020141b0449660003e0140c01c4f0558000140c1180706c156000020140c06c06109800008050800c01c1b6
  | 6, 5, 11 => 0x2014620300706d800000050306c06c155000000083f01c1b045400040020140c06da06000020140c2700700d80000805030070187f600056014240300700d800008050306906c156000021200c01c1b1658000900c01c1b058156000021200503007019800040050301b024156000020300706d0b3c180004002014cd030066000100140c3e41b05580000805030070187b6
  | 6, 5, 12 => 0x20f80c01c1b19d800290d60145101c1b6000020306501c1b0598000140c01c4f024156000050300706cf00558000140c3e40713c156000900080c01c06059800009d80140c01c1b6000900080c06c09061800158050305101c036000de040020301b0258000305101c1b058156000020142003007211800000020140c01c825000000080501c590454000099a0300706c166
  | 6, 5, 13 => 0x20140c3e4071658000140c6300706c156000020300706ce70598000080c01dc706c166000020b0050981b061800290022c80c01c096000020fc0c3e40706d800040050301b00c156000140300723413381800290020140c00c186000a4008050300703980004002340050301b6000020b0050304606d8002b0050300706c1560000201c1b044163818001a8020140c01c036
  | 6, 5, 14 => 0xf20300706c160558000a0020300706c166000050300713c03055800240020140c06c42600010008b20141b04580075c10008050301b600000124020140c06d4000000203003060165000020140c01c1b7dd8000140c01c1b31c156000140304d04c18059800008d61b80706c11600000290100140c00d400378020140c06c966000140cc0706c130458000080503007024596
  | 6, 5, 15 => 0x805030071fd400008d60140c11803600000014950300706d400014240300701815600002015720300706d800008050301b0610b600010009200140c06d800000020140c01c7b5000100086e0301b0598000080503003060116000a40145101c1b141800040020140c06c1d60005c040020141b045800000020300706c7a500002014b80300706d800290020fc0c01c066
  | 6, 6, 0 => 0x10008051b80c2218000140c01c1b3641560000000805030a006d400240020140c01c7f600000008051980c00d40000805031f901c1b6000050305101c06055800008057e00c01c1b6000020140c01c0316580004002015030301b600002668050300701980000805030072101560005c008050900706d800040021b80c0981b60000215c3f0300706d800008050804601c1b6
  | 6, 6, 1 => 0x140c13c1510940029002100050301b600010009a10140c06d800008053300c06c9660003e0300706c160558000140c01c1b2a0156000021280c01c1b0c18000086e0300706c8b6000026644a0300706d8000400201424030096000020140c01c061c98000140c0d00706c15600002358052940706d80036c1000805030036000a40140706c11055800170020145101c1b6
  | 6, 6, 2 => 0x20fc0c01c1b055800008050308306c9a6000053342401c1b05580061c020140c01c036000020140c01c032798000509301c1b04cf06000001580501c0304540000805030070748b60000001c1b044160554000f80c0980706c156000900086e0300700d8000b0050301b054426000020140c01c0639d8000082c0140c06c96600000378023300c06d400040050318806c156
  | 6, 6, 3 => 0xde170020140c06d800008050300706d4c6000000080503064259400009d30140c01c1b6000280080503007019800008050318b06c18600010008050900c00d80005005334f406c136000050318801c4f055800000021000c06c165000020140c01c59055800290020140c1181b600010008051cc0706d8000005c008052f01b500010008053100c06d800015890300706c156
  | 6, 6, 4 => 0x23340c01c06059800000050800706c15500002014240300731d800030f901c1b0581560010c0300706c16055800040020140c144036000002406e03007075400170050300706c15600002014980300700d80042410008050301b600010008050801b00d800040020146e030066000050300706dfa055800014cd1440706c156000020300706c16141800014f203007018156
  | 6, 6, 5 => 0x10008050301b391800008050304606c116000027f0050300706d800008057ec0c01c1b6000020141b06011059800000020cc0c01c1b500002014ad0300700d8000302601c1b024156000020157203007165800000023f00c01c1b5000000080c1181b059400000050301b2e415500002015440300706d80061c901b80c01c1b60000c01c1b0241605580015805030f901c036
  | 6, 6, 6 => 0x2080cf0300700d8000080501c1b045a26000000080503046221400008054782001c1b60001000805030a306d800040020140c4501b600002014343e40706d8000f805030070181560018a158050300700d800050050308d04c18600000008050304f0614000080572c0c01c06600056014200300700d800040020140c01c84600002274050300706d800008053340706ce76
  | 6, 6, 7 => 0x20140c01c1b29d800628020143401c1b60000223c050300706d800000021280706c115000050308301c1b0558000140c01c1b055066000100140c01c4f0558000500524c1b04c1860000201401030f906d800014cd3c80706c1560000001407018110554000300706c0305815600010008050fc0c06d8000000201407210475000020140706c117f5800040fa00805030066
  | 6, 6, 8 => 0x8050300725d400000a60140c01c035000052a40c01c1b055800000020bc0c01c1b5000020140c01c06141800008d60300706d076000022c80706c11059800158020301b060166000050301b0601519d800000020140c00c80500000008400140c019400240020300706c35600014358cd0900904d8000001000805030235000020140706c230458007f8020140c01c1b6
  | 6, 6, 9 => 0x5030f901c06055800008010300706c096000000400201424231400040020140c01c59600005254cd0300706d800008055280c01c1b6000020143401c1b00d8000080503007165716000a40140c06c15109800040020140c06c676000020140c13cb9055800008057fc0c01c1b6000050300706c290558000080503006348186000100083f0300706d800290020140c06c966
  | 6, 6, 10 => 0x560140c01c03055800008400140c01c036000020140c01c06749800040020140c06cfb600010008058000c06d800000020301b058965000021280c3e40706d8000080c06c06060166000020b0050300708d800000020140c01c6d500000290051441b0614000140706c1139c156000000080503046019400008d62c80c01c096000020140c00c8c0618000140c01c09018156
  | 6, 6, 11 => 0x50301b04415109800008052180706c116000020149f03006061800000a40142701c1b500002014011880c06d800008050309c01c1b6000020140c06c112598000080c5740706d0b600010008050902606d800430050300706c8b600010008f30140c06d8000080501c1b04470600010008050300726d80015802014660301b6000000301b05815109400008050300713c676
  | 6, 6, 12 => 0x20140c01c0e1418000318801c1b058156000020142009c0700d800008051980c06c066000020140c80c0706d8000140c01c03018156000020140c01c065158000140c01e0206c156000000080503088259400008058040c01c1b6000026840c01c1b0598000140c01c4f06c036000fa0080501c1b045800008050300706c3860013e008050300706d800000100080500c115
  | 6, 6, 13 => 0xd60140706c11055800158020140c018186000000082c0980700d4000082c0140700c11600000008d63680c06d400009000140c06c186000100080c06c1642d800008050300706d40600005030072281519d8000502601c13018e46000901006e0300706d8001a8020140c01c1b6000560080503007075800008050d00706c156000050315d01c1b055800008050800700c4e6
  | 6, 6, 14 => 0x20142501c1b22d800008fc3340c01c1b6000020305101c03059800008050300706e046000100140c06c16055800008d6100050301b6000020159409007231800000020300713c295000020900c01c0305980029010008052f01b6001820080501c1b045800040020140c00c0960001000805030f900d800008b20140701811600002014010301b055800000a40145101c235
  | 6, 6, 15 => 0xde04002014a506d800240020301b060166000de040020301b059800050b202413060116000000140c018151094000000203007300165000020140c4740700d800040050302606c15600000040021680c06d400000020140c018965000020300777c1b059800008050300700cf06000023586e3340c06d8000140c01c4f06c1560000257c050301b0618000400201420030036
  | 6, 7, 0 => 0x9000805030073098000140c1c40706c156000026840503007019800040560140c01c0360000501c1b04415141800008d60300706ce06000100300706c16055800040020141b044f56000c8008050300706d8000140c01c4f058156000021280c01c1b055800008c60140c01c1b600002358050304606d800240020300706cc56000140140704c06429800000020140c01cc25
  | 6, 7, 1 => 0x2016050300706d8000080503007164166001340080501c1b045800158020142001c036000020140c01c032598000080520c07018116000db040020140c06d800378100080503088600010008050301b5e18000140c62007018156000020146e0301b1098000140c01c1b0548b6000020140c01c1b3f98000140c0980713c156000050301b05472109800000050300700c155
  | 6, 7, 2 => 0x900080706c09045800008054780c01c036000a40083f0301b061800000020140c01c1d500002014cd0300725d800050050900703c1360005c040020140c25d800008050302601c5960006a0083f0300706d800040020143401c1b6000000080c01c23059400008050900706d256000020140c01c1b2e9800040050300722015600090008051980c06d800240050300700c156
  | 6, 7, 3 => 0x90008051e40c06d800008053342401c09600010008cc0301b0598000080501c1b045b060001000805030030558000000209007230165000050900c06c18055800040023580c06c09600010008050040c06d8000080503007210596000020140c06c421c1800008051440706d256000140145406c1306180061c020140c01c1b6000100080506c116b9800008051980c06d436
  | 6, 7, 4 => 0x2684b203007025800240020140c018186000de040020140c019800040023300c0981b6000023bc050300706d8000140c1441b060156000143100c02413061800008050303401c036000100082c0301b059800290020140700c116000140140703c130c1800040022c8050308c600010008051280c06d800040020141b220116000020140c01c0336580000805031c001c1b6
  | 6, 7, 5 => 0x50300706cf5055800628020300706c09600002014240300713d800040020140c06c30600005030bc01c1b055800008d60140c06c96600010008053300c2218000080501c1b268116000100140c01c06055800000020142001c09500010009990140c06d800000050300718c155000050300713c59055800008050301b060726000020140c01c1b14d8000080503007018e46
  | 6, 7, 6 => 0x50304606c03055800008053342401c036000020140c13c1b2e58000080527c0706c306000900146e0301b061800008050301b060e76000050301b23015109800008050300706d746000100084a0300706d800040020b005030886000020140c06c8c259800008051cc0c01c1b60000509c0c01c1b055800040560080506c116000000080700c1105940000805030a301c066
  | 6, 7, 7 => 0x2080cf0300706d800008053345101c036000100080506c06045800008050308906c596000020141b04415109800008d6334da0301b600010008050319306d800009da100050301b600206008050300706d8000080501c1b0450b6000050300706cd2055800008050318d01c1d6000050300706d25055800008050305101c4f6000a40083f0300708d800009d40140c118036
  | 6, 7, 8 => 0x100082c0140c019800000020140c06c805000020140c2240701980061c020fc0c01c1b600090008050800700d80004002014cc03006600010008053c80c06d800290021680c01c1b600002014070b41b00d8000080c3e40700c166000053c80c06c180558000a0020140c06c1860005c008050300700d800000022c80c024185000560082c0980706d800000020140c1d41b5
  | 6, 7, 9 => 0x3e0140c06c18055800040020140c67c1b600002358053342406d800008f30140c01c06600002014f20300713d800008b20145501c1b60006a158050300700d80000002358cc0301b5000050300700c35055800000020140c01cdf50000c0980706c160558000140c01c1b220156000de0080501c1b0458000149f0300706c156000020800c01c0305980000805030071649e6
  | 6, 7, 10 => 0x10298020140c06d8000080c01c8d06c16600002014010301b0e180036c020300706c1660005c008d60140c06d800170052600c01c1b6000020140c01c1b1ad8000000506c180441550005f008050300706d800158050300706c15600002358053345106d800040020f8050301b600000050010900904d400290100080c06c166000053340c01c03055800240020140c01cdf6
  | 6, 7, 11 => 0xdb0080503007221800040020140c018826000020140700c1139d800240100080506c11600002014240304600d800008050301b060506000020142001c1b139800000022b00c01c35500002014cd03007075800008050802701c1b6000a4040020140c2218000083e0140c01c4f6000020300706c161758000080c01c060590b6000140902602413061800008d66240c01c1b6
  | 6, 7, 12 => 0xe90080c01c1b059800000100080c220165000020140706c031398000410c008050301b600002480050301b259800158022140c01c1b6000020300700c160558000080503051118036000050300701816055800008010300706c166000050301b02418055800000020140713c115000020140c01c1b5e5800000020300713416500002358050300708d800040020301b044166
  | 6, 7, 13 => 0x20140c3e40713d80062810008050301b600010008050800c06d800009990300706c16600000008050940706d4000080501c06044f560000503007210060558001a8021280c01c1b6000020140c11807211800040020140c220116000900082c0980706d800358053340c06c156000023580509007231800000050306906c155000050302601c060558000080c01c1b059ed6
  | 6, 7, 14 => 0xb20300706c0905580036c020140c01c0660000201407018d2045800008050300708c50600090008050940706d8000140c06c03060156000000f80c01c1b19d400008050900c01c886000560080706c110598000140706c11054676000a4040020140c0198000400240005030066000020300706c3005980004002014ee0301b6000020140c01c4f025800008050300706d9b6
  | 6, 7, 15 => 0x8050d007075400240021b83401c1b6000100080503003059800008053342001c036000022c80506c18045800290100146e0301b60000004002030060594000080706c06044166000026840c6300706d800000021b83401c1b5000900080c01c1b42d800008050305101c886000020159401c1b0458000502606c13060e4600010008050301b00d800008d60140700c116
  | 6, 8, 0 => 0x10008050302600d800008f20300706c166000000083f0900706d4000140c01c06164156000023580c01c09019800008050040c01c066000900140c01c1b055800008050300713c036000050300706c0333980061c020143401c1b60001000805030060458000086e0301b060166000020140c06c1d061800158020142001c1b600000040020140c209400000021b8010301b5
  | 6, 8, 1 => 0x83f1440706d400008050300706cf86000a4014513e40706d800008054780c01c1b60001000805030032118000082c0300701816600002015030301b061800008050900c01c06600002031ef01c1b059800050054341b04d256000a40080c01c1b4498000086e0302606c18600090008050d00707580024002014790d01b6000020149f01c060458000140c01c1b055186
  | 6, 8, 2 => 0x2824050300706d80000a051280c01c1b6000051b80c01c03055800009990140c01c066000020140c01c0322d800000022140c01c1b5000050300706c99055800040020140c06c156000020142403009061800000050300700c595000000140c01c84055400008050320801c1b600010008780140c2218000500501c13498116000100080c01c0305980081c050300706c156
  | 6, 8, 3 => 0x10008050318806d800000020140c13c425000020140c01c4f055800040020140c4341b6000050300706c153398000006e0300706c8b5000020f80c01c1b0598000140c01c062781560006a014270300706d800040050301b054966000db0140c2180706d80015802014070181160000000805118030454000080503007018306000024000501c1b0458000080c67c0706c166
  | 6, 8, 4 => 0x20140c3e44600d800008050900c00c18600010008241280c06d80017010008050901b6000050300700c151c18000080509c0c01c0960000257c0501c1b0458002406e0300706c8b600002014c40301b061800000901b80c01c035000a60080c01c1b059800290051440706c036000020f80c0980706d8000082c0140c06c426000020140c64c0701980004002014cd06c116
  | 6, 8, 5 => 0x20140c1440306180017010008051441b600010008d60301b059800008053c80c01c06600090008cc0300706d8000000503007164155000020140c6200713d800008b20900c01c096000900080706c110598000500c01c8d04c7a6000000fc0c01c1b055400040020140c06d906000020142006c03061800008051b80c018186000000080524c0706d400009d40140c1181b6
  | 6, 8, 6 => 0xa40142401c1b0558000140c1448601c1b600010008050301b4b98000300706c163801560000224c0c01c1b059800000020142001c1b500002014cd01c1b0c1800009992c80c01c096000023c40c01c1b059800008050800c118036000050301b05467109800009e7100050301b600000014980300700d400040020301b230166000000080501c880454000500c06c0904c386
  | 6, 8, 7 => 0x20800c01c1b05980000805030a306c186000020140c4501b061800040020140c2208c6000a40145101c1b055800008050319f01c066002060084a0300706d800240020142001c1b600010008d60140c221800008050300700c4e600002014270300700d800008050301b060e46000020140c2f00700d800008057d40c01c1b60001424c0706c131e98000080c01c1b059f66
  | 6, 8, 8 => 0x10008050301b531800290020fc0706c116000021200c01c1b0198000140c01c1b0d4156000020143f0301b061800008051d8270301b6000020f805030070198002900203007018166000fa00805030060618003586e0300706c156000023b80c01c1b059800008050300700d25600028008050300730d800158050304601c0360018a0080c01c1b0598000140c01c4f2a0156
  | 6, 8, 9 => 0x3e0146e0300706d800008d6014cd4341b6000026680501c1b045800008050300706d06600010008050300713d800290020140706ce7600000008050302306140000805334f201c1b6000a60080503007019800170100140c06c15600005650950300706d800000020142001c845000050900706c11055800704050300706c156000102c8050301b05580037802014cd0301b6
  | 6, 8, 10 => 0xa4014f201c1b055800008050304600c15600010008050308c0198000300706c163c015600002014a90300706d800000020142423018500010008d60140c019800828020140c01c1b6000020300701811059800040020141b045986000020140c06c1819d800008240300706cd46000b20140c01c4f055800240020140701811600002100050900c06d800040022cc050301b6
  | 6, 8, 11 => 0xa400805030071ed800000020301b0584250001440c1b04c183c180000805030511181b600002014240981b061800008f30140c06c1860005c0083f0300706d800008d60140c06d256000022c80503007165800008b20319f01c096000100080503007191800008050900c1181b60000282c050300706d800000050304f2e415500000008050042406d400290020140c06c426
  | 6, 8, 12 => 0x1000805030071d1800000100080503097500010008051b81b045800290100145101c1b6000020140c06c11109800014f201c1b044156001340080503007075800240520140c01c1b600000008480300706d400000022c80702411500002014ee03007019800240024000c01c1b60018a0080503007019800008050300706e0c6000000080500c18045400008050800c01c066
  | 6, 8, 13 => 0x2650fc0300706d8000080501c6d06c116000901586e0300706d8002400203007074096000000143401c1b0554000080509c2601c1b6000021200c01c061658000142401c1b054726000020301b0601642d80036c020140c06c966000023340706c110598000080503007220156000020318801c1b05980004002678050301b600010008055280c06d8000500501c1b03c136
  | 6, 8, 14 => 0x3e0140706c11055800014cd2600c01c036000050300706cc50558000140c01c1b660156000050301b06016055800008050308301c59600000014010301b055400240050d00706c156000022c80c3e4070258000140c01c4f0a415600056008051540706d8000400240c0c06c166000052a40c01c4f05580000a0d0140c01c1b600010008520140c06d8000080503003024186
  | 6, 8, 15 => 0x805030061094000503301c13018116000020141b060113d5800014240301b05442600002014240301b259800008050300713c1b600010008050304600d800008d60300700c3560018a008b2030070258000140c0981b06015600002014cd3b80706d800008050320e01c0660013e040020140c06d800008053342001c1b6000020142003003061800008d6014cd030036
  | 6, 9, 0 => 0x20140706c111418000502c0981301818600000008050900731d4000140c1441b054426000001280c01c1b055400009b6014660301b600010008050301b211800008050300713c166000002400c01c1b315400000021000506c11500000008c403007025400008050305106c96600010008050301b501800008050310e01c1b6000020140c01c1b83d8001a810008050301b6
  | 6, 9, 1 => 0x2014cd01c06045800014f901c1b044156000020140c620070198000146e0300706c156000b20300706c1605580000805030071901b6000020140c01c1b22d800008050302601c4f6000020140c43407019800008050301b1c8426000053c80706c151c98000080c01c1b0594c600210008050300706d800008050307101c1b6000050300706c2305580004002014a501c1b6
  | 6, 9, 2 => 0x10008051cc07221800008400140c3e41b6000de0086e0300706d80000002014760301b5000020904a03007019800040050304f06c156000051980c01c1b055800240020140c01c03600000158050800700d4000142401c1b230156000020140706da0045800000020144606c115000020157203007019800000021200c01c59500005030072281b0558000140706c09044156
  | 6, 9, 3 => 0x10008050301b1658000082c0301b060166000000140c01c84165400008b203007024156000022c8050308c061800008051280c06c186000140308d04c18059800378020140c01c1d6000022c8050d00706d8000080503003060156000023580c01c060598000080706c11660166000020140c7400706d80000002080cf01c03500010008ac0140c00d800728050300706c156
  | 6, 9, 4 => 0x141280c06c13061800290020140c01c97600010008050300325980012428008050301b6000020140c8440706d800015a80300706c15600116008050300706d800290020bc0c01c1b6000fa0140c01c1b055800000100140c00c1550000501c1b00c110558000140c2180706c156000a4040020140c08d800014f20301b054426000020140c3e44606d800040020311406c166
  | 6, 9, 5 => 0x20140c1d41b42d800040020140c06c9b6000020140c2801b39d800008050300700cce6000560080506c18045800008050300713c596000020140c15007019800008050800c1181b600002848050300706d800008050301b0603060006a290051440706d8000140c01c0338c1560001424c1b04c18059800240020145501c1b6000020b00503007309800009990140c06c186
  | 6, 9, 6 => 0x3e0140c06c1510980061c10008050301b6000020140c06c8c109800040020140c06c9e6000b20140c01c06055800008050300706c4e6000020140c01c1b84d80000010008050301d500002014270300706d8000080501c1b07411600090040021b80c06d800240052600c01c1b60002c0140c01c03055800008cd0904a01c1b6000a40080509007025800008051600c01c036
  | 6, 9, 7 => 0x21480c01c1b0598000000506c11054425000022cc0503007019800008050919c01c1b600002014240300708d800000020141b044965000050300706cfd055800008050300706e14600002015db01c1b04580024010008050301d6000000083f0300700d4000503303007024136000020141b01818045800040020140c06d0760017b040020140c06d80058c050300706c156
  | 6, 9, 8 => 0x201420030070d580004005030bc06c156000020b00503006061800009a10140706c116000900f80c01c1b055800008400140c06c156000140301b04c38059800290020142401c03600002014f20301b061800000020902601c09500215008050300706d8000080501c06045986000020b005030070758000500c45013060e0600010008b20140c02580004002014980301b6
  | 6, 9, 9 => 0xc5740706c160558000140c06c09054426000023586e0300700d800009990142401c8c600010008b203007025800008050301b024966000020304601c0305980000805030f906c966000053680c01c1b05580004002014ad0301b6000a4008051440700d8000158801c1b0441560001404c06060110598001b80c01c1b05467600010008051cc0c06d800008050300706dae6
  | 6, 9, 10 => 0x20146e01c060458001701000805030036000020f8050301b0618000510003013348186000020142401c03045800290020301b060166000020140c48c0706d800008053342401cc7600002704050300700d800040022c805030036001340140c01c1b05580000805031be01c1b6000050308301c060558001a8020300706c166000020142401c8c0c1800008050304606c156
  | 6, 9, 11 => 0x100140c06c88055800240020141b060116000020300700c163c1800378100080506c1160000214805030070198000300713c1b058156000050301b00c15109800008050301b00c966000050319c01c1b05580061ca40145101c1b6000a40080503007309800298020140c06c186000900300706c090558000504a01c8c04c30600010158050301b00d8000001000805080035
  | 6, 9, 12 => 0x10c008050301b061800544020140c01c1b6000020300706c09365800320020300706c1660002c0142601c1b0558000500503013018386000100140706c11055800008050300706e176000901b8cd0300706d8000080503007164d2600002858050300706d8000080c06c18044166000020b0050800700d800000020980706ce45000a40140c01c03055800008f60140706c116
  | 6, 9, 13 => 0x6a00805030070198000500c01c1b04d486000db040020301b059800290020140c01c1d600010008050301b3818000300706c160548b600010158050301b055800000021980c06c165000000300700c1605540004002100050301b6000a40080c01c23059800158020140c01c846000020300706c590598003e80201407018116000050300706c9a055800051000300704d456
  | 6, 9, 14 => 0x560140c01c4f055800040050301b01815600010008050304606d800008d60300706c356000a400805030060618000080527c0c01c5960000240005030060618000140c01c1b42c156000020140c06c15259800008053b80c06c186000a6008050300708d800628020140c06c186000000080501c23045400008050800c06c186000050300700c1105580000a180140c01c1b6
  | 6, 9, 15 => 0xdb040020140c22180000805030070381b60014d040020140c06d800008050d00706c8b600000008050d00700d4000000203007074165
  | 7, 0, 0 => 0x20146e0300700d814015f80300706c1370519a0140c01c13019c00008050300706c99600999014240300706dc00000020140c01c845008d60140c01c1b059c00008050301b060156000140300706c131e9802014241280c01c1b7000020140c01c06165802358520140c01c1b70502c0142606c13061c00008b20300706c096008053340c01c1b495c1401c1b04c11058e07
  | 7, 0, 1 => 0x805030071654140140c20c1b04c9a7000000083f0300706d402014cd0300706c0670002c0140c01c1b055800000050300713c155000020140c01c1b3398141280c01c1b04c307051991280c01c1b04dc0000805030070189e615802014cd0300706dc00040020140c06c966008d60140c0980706dc02014240300706c30705005031f901c1b04dc00000100140c06c155
  | 7, 0, 2 => 0x2704050300706d800040022c8050301b636c020140c3e40706dc00008050300706c356000023586e0300706d814015fb0300706c1370500506c1306011059c00050330300706c136000a4008051440706d800050fc0300706c136050cd0300704c06059c14014240300731c137000a4008050900706d8000080c01c1b058e06008050300706c1519dc140140c62c1b04c187
  | 7, 0, 3 => 0x50057fc0c01c1b04dc02014240300706c0970500503013018d2061c00290050300706c156008050900c3e40706dc143580c01c1b04d077050b201c1b04c11059c000080c01c1b058f060082c2c8050300706dc90008053340c01c1b7000141280706c1304581401401030f906c1370500501c1b04c117f5c0017010008050301b6000020142401c1b0458140140706c13045a27
  | 7, 0, 4 => 0x51a10300706c13059c020140c3e59301c1b7050050300706c130e1c02014240300706c0370500527c0c04c06061c000140c01c1b044156050050300704c06749c00000560140c01c035158020146e0300706dc000000c01c1b0581550504a030f901c1b04dc140301b04c06060167000140140c01c6d04d8020140c144f901c1b7050d62c80c01c0904dc140040c01c1b024137
  | 7, 0, 5 => 0x50fc3340c01c1b04dc02014240300706c157050050300706c13811c00008050302606c186050056502401c8c04dc00008050300706cc56000020140c01c1b661800008050301b060166050b20140704c06045c0000002014010301b500090008050d00706d800050d63680c06c136051000140c06c13061c020140c1440706c03700000008050d00706d4140140c01c13019457
  | 7, 0, 6 => 0x8b20140c01c1b045c140148301c13018117000020142401c1b2318000080501c1b02411600002014f901c1b045800008b20300706c166051a10140c01c13019c000140c01c1b054726050d60300706c13381c00008050300706c236000000084a0300706d4020140c1440706c157170a4008050300706dc000000503007018155008050319f01c1b025ca4008b20140c01c1b7
  | 7, 0, 7 => 0xfa008050300706d814014cd090070241370500501c1b04c116c1c000502401c8c04c16600000040020140c00d4000080501c1b00c116000020140c2180706d802014f20300706c15700805030f901c1b025c00008050300706c706050050900706c13495cdb040020140c01c1b700002728050300706d814016050300706c137240020146e0300706dc00008051980c01c1b6
  | 7, 0, 8 => 0x8050800c01c1b00dc000080501c1b0441560500527c0706c130c1c020f8050300706c157000050300706c8c055810008050305101c1b700805030f901c1b00dc00008b20140c01c066000d60140c01c1b0558140140706c13268117000020b0050300700d8140140c01c13018e4704002014240300706dc14684b203007024137000020140c01c0338d8140140c7000706c137
  | 7, 0, 9 => 0x8d62c8050300706dc020140c01c1b00c157000020140c6700706d800240020300706c096008051b8cd0300706dc14358053342406c13700134008050300706d800008050308301c066000020315d01c1b0598020140c01c1b02415700805030f901c1b055c00008053680c01c1b6008d60140c01c1b365c00040020140c2f01b6000142c80c02413061814358cd3680c06c137
  | 7, 0, 10 => 0x50d60142401c8c04dc00008050300700c1160500c01c1b04c167b5c6a008050900c01c1b700010158020140c06d800000020300700c165050010300706c13059c00008050300706c9a6000140300713413059802014240300706c167000020b0050980706d800040020140706c116000a4008050300700d800040020140c06c8860500c01c8d06c13059c14014010301b04c387
  | 7, 0, 11 => 0x40020140c01c1b00dc1401c1b04c06044167000de008050300706d8146840c6300706c1370082c0140c01c1b019c140159401c1b04c117008050318801c1b055c140140704c063481170500c01c1b04c30059c560082c0140c01c1b7051990300706c13059c140140704c06044f5700010008050301b019800008050301b054426040020140c01c1b025c00008050300706d0b6
  | 7, 0, 12 => 0x51000140706c13045c140319f01c1b04c167052051280c01c1b04dc14664050300704c067050050900c02413061c00000050301b0601550502c0300704c06059c14015030301b04c187050050900c01c13019c14031ef01c1b04c1670500527c0704c06045c02014cd3680c01c1b7050d60300702413019c14014010300704c06737890008050300706dc142c80506c13060117
  | 7, 0, 13 => 0x50300706c1519d8a4008050300706c06700805030f901c1b059c142c82403007024137000140149301c1b04d8900082c0140c01c1b7009a12c8050300706dca4158020140c01c1b7050053100c06c13061c140140c64c0704c06700000008050300713d400008053300c01c1b6000020140706c1105980024010008050301b6040020140c01c1b055c140140c01c13018307
  | 7, 0, 14 => 0x22c8050301b0618140140c67c0704c067000020300706c06059800000a40145101c1b5000020140c01c03231800008056500c01c1b6050050301b04c18391c56008050300706c11700002358050300700d8140300706c13059f67000020140c01c0634981424c0c01c1b04c167050053340706c130c1c14664b20300702413700805030263e40706dc00158020300706c166
  | 7, 0, 15 => 0x10008053340c06d890290020140c01c1b7050b20319f01c0904dc020140c01c1b05815700014014010901b04d800158020140c01c06600000008050304600d400009000140c01c1b60001401424230130618140300704c06044167050240300706c13351c14358053350d06c1370519a0140706c13045c000080527c0c01c066008050300706c06045c140140c4501b04c187
  | 7, 1, 0 => 0x50050320e01c13019c00290020fc0c01c1b6050b2030f901c0904dc14650fc0300706c1370500501c6d06c13045c143340706c13044167240020140c01c1b045c00000020140c01c8850082c014cd0300706dc00240020300706c166000142c807024130458140140c01c1b04e0c70000257c050300706d814014240981b04c187008050302601c1b055c14358050301b04d257
  | 7, 1, 1 => 0x500501c1b68013045c14014cd01c13018117050050310d01c13019c02358050300706c067000140142401cc704d800240020140c01c066040020140c0980706dc000140c1440706c156000143100c01c0904d8000099a0140c01c1b6158020140c01c1b231c140141b04c18044f57040020140c01c1b059c56008d60140c01c1b7000050900c01c1b055802015943340c01c1b7
  | 7, 1, 2 => 0x50050321101c1b04dc00008cd0300706c16600010008051b80c06d8140b00c06c13060167000053c80c01c1b0558142c8050308c04c187050051280c06c13061c000a0020140c01c1b600000008b2030070254143580c01c130181670000000805030030614a4008053340c01c1b70500706c1304598059c140904a0300704c067000900146e0300706d800008050300706ce76
  | 7, 1, 3 => 0x50050919c01c1b04dc000000501c1b044155008050304601c1b00dc90008050300706c8c70500576c0706c13045c140141b04c06060117009992c8050300706dc90008d60140c01c1b7008b20140c1440706dc000f8050300706c156050050300706c1384dc14334241280706c137008b2014240300706dc140140c1500704c067050050301b04c180c1c14664050301b04c187
  | 7, 1, 4 => 0x5005031be01c1b04dc140142401c8c04c3070099a014cd0300706dc00008050300706da0600000008050304606d4146640509007230137000050300706c09055800008053340c01c06600005030f901c1b0558020140c3e58c01c1b7000020140c01c1b1418140b00503013018187051a10140706c13045c0000002100050301b5000140902601c0904d8140140704c06045987
  | 7, 1, 5 => 0x2015030300706d890008050300706c1d7052180140c01c1b04dc000086e0302601c1b6000020140c06c060618000086e0300706c166000020140c01c1b0758140300706c0904cd97000022c80501c1b045800158020140c06c1860500c06c1306011059c000502601c1b04ce46290020146e0300706dc000140c01c1b00c156290020140c01c1b08dc14014cd0900731c137
  | 7, 1, 6 => 0x20146e03007019800008050900c01c03605005090f901c8c04dc00008053100c01c1b6050050300706c131e9c140140c04c06060117628022c8050300706dc000140c6200706c156000140301301818059800009a10140c01c1b60000201424030070258022c805030f901c1b7000000140c06c151094144000503013018187158020140c28c0706dc00000020140c06c965
  | 7, 1, 7 => 0x8050300708d4140140c06d9004c1870518f0140c01c1b04dc140904a0301b04c187000020143f0300706d8003e8020140c01c066040020140c01c1b259c146380501c1b04c117008b20140c01c1b055c0000805030074501b6000100140c01c1b055800008050300706ce4600090008050301b06180037810008050301b6000020140c1440700d800008050800706c036
  | 7, 1, 8 => 0x50d601c1b02413045c000510301c1b04cf0636c56008050300706dc00008050902601c1b6000023cc050300706d802358051b80c01c1b7000100082c0140c06d8140cc050300706c137050050300765c1b04dc0004002014cc0301b6000000080509007231414014ad0300704c067000020140c01c1b19d8140159464c0706c13700805090270300706dc140301b23013060167
  | 7, 1, 9 => 0x158020140c1440706dc000140c01c1b05815615802014240300706dc00008050300700c096000020140c3e40700d8140140706c130443070519a3680c01c1b04dc140140c23013018187051990140706c13045c000080c01c1b0590b617010008050300706dc14014cd2b40706c1370500506c1306011661c00008400146e0301b6040022c8050300706dc00000020140700c115
  | 7, 1, 10 => 0x500567c0706c13045c00000100080c06c165008050300713c1b055c1440c0c06c130601670519a0b02601c1b04dc140900c01c13018167000db008050300706d8000502c0980704c0660502c0140704c06045c0029010008050301b6050050300706c13675c020140c1440706c067000020140706c113d58000140c0980706c156008050900c01c1b019c00008050800c01c036
  | 7, 1, 11 => 0x50cd0900706c13059c90008050900c01c1b7000020b00c01c1b059800008b20140c01c8c6000020144a0300706d8000001000805030885050050300706c13689c000500c01c8d04c166050d60140c6701b04dc00008050300700c156000023580c01c1b025800008050040c01c1b600010008050301b0458146840503007680137050050300704c063c1ca40082c0140c01c1b7
  | 7, 1, 12 => 0x20146e0301b0618140311406c13060167158020140c3e40706dc144000501c13018117050050300704c06365c000001000805030065000020140706c060458140b0d60980706c137240020140c1440706dc140140c01c1b04da47000560080501c1b0458140900c01c1b04c7a7000020140c01c1b0c18000509301c1b04c16600002664050300706d8000504a0300706c136
  | 7, 1, 13 => 0x50050301b04d07061cde008d60140c01c1b7158020140c01c1b00dc00008050319f01c1b6050050301b04c9e061c14014cd0900704c0670099a0b0050300706dc00040020140c01c0360001401c130181105998a158020140c01c1b700805030f901c1b019c000082c0140c01c06600002014f20300706d8000500c01d1404ce060500501c1b230130c1c56008050300706c097
  | 7, 1, 14 => 0x10008050301b2318140300706c133c0e0700010008d60140c06d8000080c01c1b044166050052b40c06c13061c00240020140706c116050d63340c06c0904dc140cc240300706c137000a6008050300706d8143f0240300706c137050b20140c02413061c14030f901c13018167000020f8050300706d800051000300704cd26000a40080c01c1b059814015ab0300706c137
  | 7, 1, 15 => 0x24000503007019800008053b80c01c1b60018a008050300706d8143580706c1304416700002014200300706d8020140c01c1b018157240020140c01c1b025c020b0d60140c01c1b7240020140c3e40706dc143344a0300706c137050241280706c13045c00430020140c01c1b6040020140c2f00706dc02014cd0900c01c1b7158020140c01c1b055c140cc0c01c1b04c307
  | 7, 2, 0 => 0x502c0141b04c18045c143580501c1301811704056008050300706dc14014cd0319f06c137000020140c01c03211800008050302601c036050050301b04c18381c0000805030070181160519a0150d01c1b04dc10008050300706c887000020140c01c03059890008050300706c037000000080c01c060594140140c01c1b04db0762890008050300706dc00290020140c01c066
  | 7, 2, 1 => 0x23580c01c1b0598020146e0900c01c1b7050d64000c01c1b04dc00008050300706d906050050301b04c183c1c00008241280c01c1b629002358050300706dc143f00c3e40706c13700002014cd01c1b045800050051500704c066000020140c6200706d8140900c06c13060167050050900c01da004dc10008050300706c067240020140c01c1b055c000502c0981b04c186
  | 7, 2, 2 => 0x20140c01c8c019800008d60140c01c066000020140706c11661856008050300706c167000022cc050300706d890040020140c01c1b7050056ac010301b04dc02014cd0300706c037000b20140c01c1b0558140142403013018187290020140c01c1b141c140300706c1349416700014014071b413045802358050300706c117008053340c01c1b025c000080c01c1b230166
  | 7, 2, 3 => 0x240c0c01c1b059800008520140c01c1b605005031be01c13019c14358cd0301b04c1670500c0981b02413061c000099e0140c01c1b60500c06c0904c18059c00050010301b024136000020146e01c1b045802014cd0300706c157050050300704c06495c000501b04c180441661a856008050300706dc000082c0140c06c186158020140c0980706dc02668d60140c01c1b7
  | 7, 2, 4 => 0x240020140c0980706dc140300706c130587a7000020140c01c1b211800290020140c06c186240020140c01c1b059c001a8020140c01c1b6050050042401c1b04dc02358050300706c8c7000020140c1180700d8020140c01c1b018597050057000706c13045c000500527c0704c9e6000140141301818045800050050301b04c386008051b80c3e40706dc146fc050300706c137
  | 7, 2, 5 => 0x2030074501b059800008050300706c5960500c01c130189e059c02358050300706da07290020143f0300706dc00008050301b060116000022b0050300700d8000140c01c4f06c156051990b02601c1b04dc14358053340c04c067050050315d06c13365c00000020301b060165008050300706c06279c00050ad0980706c136050050300904c06061c020140c3e48601c1b7
  | 7, 2, 6 => 0x900080503007075814400050300704c9e7000000080503006061400008050300706d0760500501c1b04c11381c0061c020140c01c1b6008050300706c151c1c00000020140c01c1d5000900086e0300706d8140140c7100704c067050053d00c01c1b04dc0036c10008050301b600000008051980c06d400000050300700c155008051b80c01c1b055c00290020140c01c236
  | 7, 2, 7 => 0x50d60900c01c0904dc00008b20140c01c036009990b0050300706dc02684d60140c01c1b7040020146e0300706dc140900706c1304416700002014ad0300706d8020b0050900c01c1b7008053340c01c1b059c00040020140c1441b6000022c80503007025800008052600c01c1b661c90008050300706dc0004002014240301b6050050300704c06719d34008050300706c097
  | 7, 2, 8 => 0x560140c01c1b0558140142401c1301811700002100050300706d8140140c06c13348187000140300706c13351800008050301b230186051941280c01c1b04dc140140c06c13060f570500501c1b31c13045c14734050300704c067050053340704c06279c02015940900c01c1b70502c098f901c1b04dc00158050300706c03600000008050800700d4020140c3e40706c9a7
  | 7, 2, 9 => 0x50050300706c13515c00040020140c3e41b60500c0981b04c18059c00000020b02601c1b5000020b00501c1b0458140149f0301b04c1870500c01c13018163c1c00050010301b04c16629002014240300706dc140140704c06044307050050300706c13749c000140c01c1b018156000020140c1180706d8140140706c13044d9700000040020141b045400008050300706ce06
  | 7, 2, 10 => 0x140140103013019800008050300706cc76158022c8050300706dc140140c76c0706c137000020140c6300706d800040020140c06c03615802015890300706dc143e40706c13044167000022b0050300706d8020b005030f901c1b7050b23340c01c0904dc000080c1440706c166050056500c01cc704dc02014cd2600c01c1b7000020900c01c1b059800040020140c06c096
  | 7, 2, 11 => 0x50053e40704c06045c142c80c06c0904c187000a40080501c1b045800008050300706cd96000141280c01c13019800040020140c06c156000020140c144070198140140c01c0904c3070500520c0706c13045c00008050900c01c066008056500c3e40706dc140140c098130181870082c0140c01c1b00dc00240050300706c156000020140c01c1b2598140140c04c06060167
  | 7, 2, 12 => 0x8050800706d4000080c3e40706c1660010c0080c01c1b059800170020140c01c1b6050d6014010301b04dc00008053345101c1b637810008050300706dca4008050300706c09700002015890300706d800008053342401c1b6290020140c3e40706dc000000201c1b0441650082c0140c01c1b055c90008050303401c1b7000020140c01c4f0558140140702413018117
  | 7, 2, 13 => 0x4002014cc0300706dc00014cd0300706c156000000080501c060454000080c01c1b00c166051e10140c01c1b04dc140319c01c1b04c167050d61280c01c1b04dc02358050305101c1b7290020140c01c1b00dc140140c04c06278187008d6014240300706dc000080c0980706c09600805030f901c1b045c90008b20140c01c1b7050050301b04c18265c000080c01c1b024166
  | 7, 2, 14 => 0x20300706c160558140142601c1b04c307000020140706c1139d814014cd0301b04cd97000020140c01c090198020140c01c1b0590b7000020140c3e4070198140300706c13268167290020140c01c1b055c140301b04c18058e07050057900c01c13019c000500501c8c04c306040020b0050300706dc020140c01c1b00c117008053340c01c1b31dc00008050308301c1b6
  | 7, 2, 15 => 0x29010008050300706dc00040020140c06c166050050300706c137a5c5c008053340c01c1b7000142c80c01c1341d8022c8053340c01c1b7000023580501c1b0458140301b04c18058f07000020140c5740706d800008050300700c066050057980c01c1b04dc140140c6700704c067050050901b04c18045c020140c01c1b044157008400146e0300706dc00158020140c01c036
  | 7, 3, 0 => 0x240020140c01c1b22dc00240020140c01c036050050300706c137b5c140149f01c1b04c117040020140c01c1b045c000146e0300706c156000020140c01c1b22d8020140c01c1b054727000140140c01c4d04d800040020300706c1660500c7b00706c13059c020140c3e40706c8c7008d60140c01c1b025c00008050300701815600010008050302606d800008050300713c1b6
  | 7, 3, 1 => 0x500506c0904c18045c142c80c06c130601670001000805030070198146500c01c1b04c167000141280c06c13061800008050305106c18600002014240301b0618000140c01c1b054706000002406e0300706d4140140c01c1b04c307051990140c01c1b04dc14359000300704c067050050301b04c18661c02358050300706c037000140300702413265800040020140c01c886
  | 7, 3, 2 => 0x290020140c01c1b059c02358050310d01c1b7000020140c01c1b349800008050300706d256051ca0140c06c13061c14358053341b04c117158020140c01c1b019c140140c01df006c13705005031ef01c1b04dc00008050304606c036050050901b23013061c020140c01c1b23015700002014270300706d8140140704c06044167000020140c01c1b3d5802358050300706c157
  | 7, 3, 3 => 0x40020140c01c1b231c146840c01c1b0241370500524c0c01c1b04dc00000020141b06011500002014cd0300700d80268405030f901c1b7050b20140c04c06061c00008050300700c356000020302601c1b059814015940300704c067000020140c01c1b2218000502412807230136000020149f0300706d8142c80706c0904c1171a8a4008050300706dd870082c0140c01c1b7
  | 7, 3, 4 => 0x20140c06c03061856008050300706cce70519a0300706c13059d87290020140c01c1b700002358053340c06d800008050302601c066000020140c01c06059890008050300706c067000020140c06c09061890158020140c01c1b70500501c1b04c11265c140140c01c1b04df67
  | 8, 0, 0 => 0x50d60140c01c1b2301380001440c0c01c1b04c16700000008053340c01c1b6000140b0050301b04c1870519a358050300706c138000140140c01c8c04c06700014358050300704c067000140140706c13045987050d60140c01c1b04c118050053340c01c1b024138000140300706c8c04c167000143580c01c1b04c167000140140c01c1b640137000140904a0300706c13700014014cd01c1b04c11700000240020140c01c1b6
  | 8, 0, 1 => 0x5005650240300706c13805005030f901c1b04c9a8051990b0050300706c138051a1358050300706c13800014014ad0300706c1370502c014240300706c138050053340c01c1b04c168000142c80503007024137000000500503013018186000140140c01c1b04d07700000008051b80c01c1b600014030074501b04c167050d60140c01c1b680138000140140c06c13060117000000500c06c13060166050050300706c130189e8
  | 8, 0, 2 => 0x14030f901c1b04c16700014014cd0900706c137000000500706c13044166000000082c0140c01c1b6000140140c01c1b04cd970000000010008050301b500014014240300704c067050056500c3e40706c138000140140c01c1b31c137000140140c6300706c1370502c0140c3e40706c138000140900c01c1b04c167000000502c0980706c136000140b00501c1b04c117000140140c01c1b04ce07000140140c06c8c04c187
  | 8, 0, 3 => 0x20140c01c065050b2014cd0300706c138000143580501c1b04c117000140140c5740706c13700000008050300706c11600000000020300706c165000140140c01c0904c067000140140c3e40704c06700000290020140c01c1b6050053340c01c1b31c138000140140c20c0706c137000000500501c13018116050d6014240300706c138000140302601c1b02413705005030f901c1b04c118000140300706c0904c167
  | 8, 0, 4 => 0x140140c0980704c067000140140c01c13018167000140140c06c0904c187000000500506c13060116051a10140c3e40706c138000140302601c1b04c167000140149f0300706c137050d60140c4340706c138000140140c01c1b04cd27000140140c01c1b04d25700000008050300706c8c6000140140c01c1b04cf5700000008d60140c01c1b600014014240301b04c18705005030f901c1b230138050d60140c01c1b024138
  | 8, 0, 5 => 0x140300706c13058f070502c2c8050300706c138000140142401c1b04c117000140300706c13058e07050053340c01c1b04c068000140140c01c130189e7050d60140c0980706c138050050900c01c1b04c308000140140c01c1b04c99705199014240300706c138050d60140c01c1b04c16800000000020140c06c185050050904a0300706c138000142c80c01c1b024137050053340c01c1b04d25800014358053340c06c137
  | 8, 0, 6 => 0x50b20140c01c1b04c118000140142401c1b230137000140140706c0904c11700014014f901c1b04c117000142c80c01c1b04c167000000504a0300706c13600000008050305101c1b6050050319f01c1b02413800000008050900c01c1b6000140140c0981b04c187000140140c01c1b04d987000140140c06c1306016700000050050040c06c13605005030f964c0706c138050050900c01c1b024138050050900c3e40706c138
  | 8, 0, 7 => 0x140140c01c1b04c9a7050050900c01c1b04c168000140b0050980706c137050d62c8050300706c13800000008050300706c036000140140c6700706c137000140140c20c0704c067000140315d01c1b04c16700000008050300706c0960000000805030f901c1b600014014da0300706c137050d60140c01c1b04cd9800000000020140706c115000142c8050300704c06705005030f901c1b02413800014728050300706c137
  | 8, 0, 8 => 0x8050300706c16600014400050300706c137000140149f0300704c067050050300706c13018118000142c8050301b04c187000140300706c1301816700014015940300706c137000140140c01c13018d2705005030263e40706c13805005030f901c1b04c168051a12c8050300706c138000140140706c1304416700000040020140c01c1b605005334da0300706c1380502c0140c01c1b04c06800000008050300706c156
  | 8, 0, 9 => 0x14015030300706c137000140140c06c13018187000142c80501c1b04c1170519a014cd0300706c138000140140c01c1b68013700014014cd0300704c06705005030f96300706c138051992c8050300706c138050b2014240300706c138000143340c01c1b04c16700000050b203007024136050d60140c01c1b04c06800014668050300706c13705005650cd0300706c1380502c014cd0300706c13800000008050302601c1b6
  | 8, 0, 10 => 0x140144a0300706c13700000000020140c01c035000143580c01c1b02413700014014010300706c137000140140706c13044f57050050900c01c1b04c06800014014240980706c137000000500509007230136000140140c01d1406c13700000008b20140c01c1b6000140140c01c1b04ce4700014014c40300706c13700014684050300706c137000140142403007024137050b20140c3e40706c13800000000050300706c155
  | 8, 0, 11 => 0x500c01c1301816600014400050300704c06700000008050300706c0660502c358050300706c13805005334240300706c13800000158020140c01c1b6000140300706c13044167000140140c67c0706c1370519a0b0050300706c13805005030f901c1b04c068000140b0050300704c067000140140706c13018117000140140c01c1b04c30700014664050300706c137000140b00c01c1b04c167000142c80503007230137
  | 8, 0, 12 => 0x140140c01c13018117
  | 9, 0, 0 => 0x5005030f901c1b04dc000500501c1b04c116050050900c01c1b04dc00050050301b04c186050050300706c8c04dc14358050300706c137000140140c01c130198140140c01c1b04c117000140300706c130598140b0050300706c137050053340c01c1b04dc140140c01c1b04c067050b20140c01c1b04dc140140c0980706c137050050300706c13059c00000020140c01c1b5
  | 9, 0, 1 => 0x140140c01c1b024137
  | 10, 0, 0 => 0x50050300706c136
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcccfc0e3e0803e003c0f3c039c0f787fffc30ffffc02103c3c003f00300000f0fc30ff00c02103ffffffff9300fc6fcffc0ffe0c03e03ffffffffff00fc7
  | 0, 1 => 0xfff3cffce7fc1e1fc3f0c3fc6ff0879f0f3cffc00c01effc3c003f003ff000f0fc30ff1bffe1e7c3f0c3fc0300840f0fc30ff18c02103c3c003f06f00039
  | 0, 2 => 0xf0fc30ff00c02100000f3c0000ff7bf000000001b3fc0e7fffffe490000100aaab2c6da4c03b1bc3f0c3fc0f0f8410f0fff03ff003fffffffffff9300fc6
  | 0, 3 => 0xf000000e73c00e3fff0c3ff93ff879f0fc30ff18c02103fff0c3ff9300840f0fc30ff18fc21e03c0f3c039000786f0ffffff18c3ff1cccc0fc707dff07f
  | 0, 4 => 0xf0fc30ff00c02103c3c003f00300000f0f000fc00ffc0e7c3f0c3fc63ff878f0fc30ff00fc2103c3c003f00300000f0fc30ff03c3e107c3f0c3fc03ff840
  | 0, 5 => 0xfffc30ffffc021e7ffffffffff00fffffffffffffc03ffffff0c3ffffff840f0f000fc00c00003c3c003f06f00039f0fc30ff1bc02103ffffffff9300fc6
  | 0, 6 => 0xf0f3cffc00c01e1bfff0c3ff93ff879f0fc30ff00c02103c3c003f00300000ffffffffffc03f1c000f3c006c00786f0fc30ff00ffe1003c0f3c039c00787
  | 0, 7 => 0xfffc30ffe4c02103fff0c3ffffff87900000000000000003c0f3c03fcff7bf0003cf001b001e183c0f3c03f0f07be000000001b3fc0e40c00fc007cff07f
  | 0, 8 => 0x3fc003f3ffc3ff8300fc00f03cf00fc3c1efbc3f0c3fc6f00840f0fc30ff18ffe1e4000000000000000ffffffffffc03f1bffffc3ff9300fc0
  | 0, 9 => 0xf0fc30ff1bffe1e43c0f3c03fc007bff0f000fc00fc00e3ffcf3ff3ff007bfffffffffffc03fffc3f0c3fc6300840ffffffffe4c03f1bffffffffff00fc6
  | 0, 10 => 0xfffff0ffe4c03f03fffffffff3f0ffef0f000fc00fc0003c3c003f0030f0000f0fff03ff003f1bffffc3ff9300fc0f0f000fc00c00000000000006c00039
  | 0, 11 => 0xffffffffe7c03f1bc3f0c3fc6f008790003cf00003fde1bffffffff93fffc6f0fc30ff00c02103fff0c3ff93008400f03cf00e4001e1bc3f0c3fc03ff840
  | 0, 12 => 0x1b000003f3ff03ff8300f80cccfcfe3e0803e1bc3f0c3fc6fff879f0fc30ff18ffe1e3f3ff03ff8300f80ffffffffffc03f1b0330038c0200800
  | 0, 13 => 0x3003f001f3fc1fffff0c3ff9300840fffc30fffffc21e33330038f8200800f0fc30ff1bffe1e7fffffffff3ffffec0c000e000800003f3ffffff8300fc6
  | 0, 14 => 0xfffc3fffffc0211ff3ffc3ff8300fc0cccfcfe3e0803e183c0f3c03fcff7bff0fc30ff00ffe1000000000000ff000f0f000fc1bffc0e40000000060f0038
  | 0, 15 => 0xf03cf00e7001e1b333fc38f8200fc00f0fff03ff3ffffcc0c0c0706dff0790f03cf00e403de180000000000ff038fcffc0ffe0c03e03fff0c3ffff00840
  | 1, 0 => 0xf03cf00ff001efff3ffc3ff8300fc0fffc30fffcc021003c0f3c03fcff7bfcfcfcfe3e783fe1c3c0f3c039000786fffff0ffe4c03f000c003c007cff03f
  | 1, 1 => 0xfffff0ffe4c03f003c0f3c03900f786f0fc30ff18ffe1e3c3c003f003f000000000000003fc0e7c3f0c3fc6ff0878cfcfcfe3e4803e1bc3f0c3fc0300840
  | 1, 2 => 0xf0fc30ff00fc2100000000006cff039fcfff0ffe0c03f03ffffffff9300fc6f0f000fc00ffc0e0c0c000706dff03900000000003fc0e7ffffffffff00fc6
  | 1, 3 => 0xfff3cffce7ffde1c00000000000f000fffff0ffe4c03f03f3ffc3ff8300fc0f0fc30ff18c021000c003c001c0f0070003cf000003de1ff3ff03ff8300f80
  | 1, 4 => 0x183c00e3ffffffff93f0fc6f0f000fc00c00003ffffffff93fffc6f0f000fc00fc00030330038c0200800ffffcfffe4c03e1b3f3fff8f9200fc6
  | 1, 5 => 0xfffc30ffffc02107c3c003f06fff039f0fc30ff18ffe103fff0c3ffff00840f0fc30ff18c02103ffffffff9f00fc7f0fc30ff1bffe1e7c3c003f003ff000
  | 1, 6 => 0xf03cf00e403de1fc3f0c3fc0300840f0fc30ff00ffe1e43c0f3c039c00786fffc30ffe4c02103fff0c3fffff0878f0fc30ff1bc02103c3c003f00300000
  | 1, 7 => 0xf0fc30ff1bfc21e3c3f0c3fc6ff0878fffffffffcfc3ffbc3c003f003000000f03cf00e43fdefc00003c006cff03fc0cc00e300802003c3f0c3fc6300840
  | 1, 8 => 0xf0fc00ff00fc2003ffffffff9300fc60003cf001b3fdeffc3f0c3fc63f0878f0fc30ff00c02103c3f0c3fc63f0840f0fc30ff18ffe1e7c3f0c3fc03f0878
  | 1, 9 => 0xf0fc30ff00c02100000000000c0f001fcffc0ffe0fffe03fff0c3ff93008400f0fff03ff3ffffc3c3ffc0ffc00fc60c03c000e0001e03ffffffff93f0ffe
  | 1, 10 => 0xcfcfcfe3e4803e1bffffc3ffff00fc0fffc30ffffffe1e43c0f3c039cff7bf03003f001f3fc1fc3c0000039c00000fcfc30fffbc02103fff0c3ff9300840
  | 1, 11 => 0xf03cf00e73fdeffffffffffff00fc6ffffffffffc03f1b3330038f8200800fffffffffcfc3ffbf3f003ff830080000000f00003fc0ffc3f0c3fc0300840
  | 1, 12 => 0xf0fff03e4003f1bc3c003f06fff039fcffc0ffe0fc3e00000f3c0000007bff0f000fc00c00003c3c003f003ff001ffffffffffc03ffc0000000000f0038
  | 1, 13 => 0xfffc30ffffc02103c3f0c3fc63f0878fffc30ffe4c02100000f00000000780f0fc30ff00fc21e03c0000039000000ffffffffe4ffff1b030003800200000
  | 1, 14 => 0x3fc003ffffffffff00fc60f0c3003ff002103c3f0c3fc6300840fffc30ffe4ffe103c3c003f06fff039f0f3cffc00ffde180000000000ff000
  | 1, 15 => 0xfcfff0fff8fc3fe0000f3c000000786f0f000fc1bffc0e7f3f0c3ffe300840000000001b0000e7ffffffff9f0ffc7fcfff0fff8fc3fe00c003c007cff03f
  | 2, 0 => 0xf03cf00e73fdefc0000000000ff00000000000183fc0e03c0f3c03fc007bff0f3cffc00ffdefc000f3c0000ff78600000f001b3fc0ffffffffffff0ffc7
  | 2, 1 => 0xf0f000fc00fc00033f3f3f8f9200f86f0f000fc00c00003ffffffff93fffff0003cf0000001e183c3ffc0ffcf0ffffffffffffcc03f1bffffffffff00fc6
  | 2, 2 => 0xf03cf00e7001e1fffffffff9f0ffc7f0fc30ff00c02103c3fffffc63fffff0f03cf00ff03defc000f3c006cff7bf03003f001f3fc1fc000000006cff039
  | 2, 3 => 0x1b000003f3ffc3ff83fffc0f0f000fc00c000003c0f3c039c0f7860f03cf00e73fdefc3c0f3c039000786ffffffffe4c03f18000000006c00000
  | 2, 4 => 0xcccfc0e3e0803e00000f3c00000f78703003f001f0001ff333f3f8f8200f86fcffc0ffe0c03e03f3ffc3ff83fffc0ffffffffe4fc3f1bfff0c3ffffff879
  | 2, 5 => 0xf03cf00e73fde1c0000000060f00383330301c1f7fc1e4000f3c000000786ffffffffe4c03f1bffffffff930ffc6ffffffffe4ffff1bfff0c3ff9300840
  | 2, 6 => 0xf0fc30ff1bc02103c3f0c3fc6fff879f0f000fc00ffc0e7fffffffff300fc6fffffffffffc3ffff3ff3fff8300f86f0fc00ff00ffe003c3c003f00300000
  | 2, 7 => 0xfffc30ffe4ffe103ffffffff93f0fc6f0fc30ff1bfc21e7333f3f8f8200f86ffffffffffffffffffffffffff00fff00000000003fc003c3f0c3fc6f00840
  | 2, 8 => 0xfffff0ffe4c03f03c3f0c3fc63ff8780f03c000e7001e03f3ffc3ffe3f0ff8f0fc00ff00c02003c3f0c3fc6300840f0fc30ff18ffe1e0000000000c0f001
  | 2, 9 => 0x3000f001f3fc0ffffffc3ff9300fc0ffffffffe4fffffc000f3c000000786f0fc30ff18c02103c3c003f06fff03900000000003fc000000f000000ff7b8
  | 2, 10 => 0xf0fff03ff003f1fc3f0c3fc03ff840f0fc30ff00ffe1000000000060ff038f0fc30ff00c021000000000000ff039fffffffffcc03ffb3330038f8200800
  | 2, 11 => 0xfffc30ffe4c021003c0f3c03fc0f7bfcccfcfe3e0bffefc000000006cf003803000f001f3fc0ff030003800200000ffffffffe4fffffc3c0f3c03fc00786
  | 2, 12 => 0xfffc3fffffc0211b3f3f3f8f9200f8600000f001b3fc0fffff0c3ffff00879fffc30ffffffe1e7fff0c3ffffff879f0fc30ff18fc2103fff0c3ffff00840
  | 2, 13 => 0xfcffc0ffe0c03e003c0f3c0390ff78603000f001f3fc0fc000f3c0000ff7bef0fc30ff18fc21e7c3f0c3fc03ff840cfcfc0e3e4803e03f3ffc3ff8300fc0
  | 2, 14 => 0x3cf001b3fdeffffffffffff00fff0f0fff03ff003ff8000000006c0f0390f0fff03ff03ff1fffcf3ff393ff7860000000000000003ffffc3ff9300fc0
  | 2, 15 => 0x1b3fc0e7c3f0c3fc0300840f0fc30ff1bffe1e000003c006cff03fffffffffe7c3ff1fc3f0c3fc030084000000000033fc0e4000f3c006cff7bf
  | 3, 0 => 0xffffffffffffff1bfff0c3ffff008400f03cf00ff3fdefffff0c3fff3008400f03cf00ff03de1fffffffffff00fc600000f001b3fc0fc3c0f3c039c00787
  | 3, 1 => 0xfffc3fffffc021fffff0c3ffff00878fcfff0fff8c03f03f3f0c3ffe300840f0f000fc00fc0003fffffffffff0ffefffc30fffcc02103333f038feefffb9
  | 3, 2 => 0xf0fc3fff18ffe1ffffffffffffffffefffffffffcc03f1bf3ffc3ffe3ffff8f0f000fc00fc00003c3ffc0ff000ffe0003cf0000001e1bc3f0c3fc63f0840
  | 3, 3 => 0xfcfff0fff8c03f03fff0c3fff3f087803000f00073fc0fff3ff03ff83f0f800003cf00003c1efbffffc3fffffffc0fffc30ffffffe1e00030c00c6000878
  | 3, 4 => 0xf0f000fc03ffc007fffffffff3f0ffefffc30ffffffe10000003c00000003ffcfff0fffbffffe43c3fc00ffc00fc0fffff0fffffc3fe3c3f0c3fc6300840
  | 3, 5 => 0xfffff0ffe4c03f003c3ffc0f9000fc600000000000000e7c3cf3ff00300786fcfff0fff8fc3fe0000000006cff000f0f000fc18fc00e3f3ff03ffeffffb9
  | 3, 6 => 0xcccfc0e3f8bc3ee3ffffc3ffff00fc0fffffffffcfffffbfff0c3fff3f0878ffffff924700041ffffffffffff0fc6f0f000fc18ffc0e0303fc00fe000ff8
  | 3, 7 => 0xfffff0ffffffffe33f3f038f9e00f80cccfc0e3fb803e000000000000f0000fffc30fffcc02103fffffffffffffc6cccfc0e3fb803ee4000000006000000
  | 3, 8 => 0xf0ffffff18fc3ff83c0000039c0f000ffffffffe4c03f1b03000380020f0000f03cf00e703de1fffffffff9300fc6fffc30ffffc021033f3fc38ffe00fc0
  | 3, 9 => 0xf0f000fc00ffc00000000000000f001fffc30ffffc3e103ffffc3ffff00fc0fff3cffce4c01e1bfff0c3fffff084003003f000400011bf3ffc3ff83f0fc0
  | 3, 10 => 0xfffffffffffc3ffb333f038f82fff80fffc30ffe4c02103ffffc3ffff00fc0fffc30ffffffe100300f0003800f780f0f000fc00c3c003f3ffc3ff83f0fc0
  | 3, 11 => 0xf0ffffff00c03f1bfff0c3ffff0f841fffc30ffe4c021030330038c62f0838cccff0e3f8803fe3ffffc3ff93fffc0f0f000fc1bffc003ffffc3ffffffff9
  | 3, 12 => 0xfffff0fffcfc3fe3c3c03ff003ff03f000c300300002103ffc003f39fff0000f03cf00e4001e1bfffffffff3f0fc6fffc3fffffc3e11ffff0c3fffff0878
  | 3, 13 => 0xcccfc0e3e0bc3ee3c3c003f06f000000003c000003fde03333f038f82fff80fffc30ffffc02103ffffc3fff3f0ff800000f000003c01fffffc3fff300fc0
  | 3, 14 => 0x3000f0004000018000f000000f07b8f0fc30ff18ffe103f3ffc3ffe300fc0fffffffffcffff1b3330038fee00800f0f000fc00fc0003cff0fffc7ff087f
  | 3, 15 => 0xf0fc30ff18ffe103fffffffff3f0ffe0f0c3003ff0021e3ffffc3ff93fffc0fcfff0fff8ffff03c3f0c3fc63f0878fcfff0fff8fc3f03cfc03ff01fff007
  | 4, 0 => 0xfffc30fffffc21e3fffffffff300fc6fcfff0fff8c03f000c00fc007c0f07fcccfc0e3e0bffee70300038002ff000fcffc0ffe0c03e03c3f0c3fc63f0878
  | 4, 1 => 0xf000000001b333f038f820ff80fffc30ffe4ffe1000c003c001c00007fffff0fffcc03f03ffffffff93f0fc6fffc30fffcfc21e3333f038f8e0ff81
  | 4, 2 => 0x3000007ffffc3ffff00fc0ffffffffe7c03f1c3c0f3c0390007860003cf0000001e1ffff0c3fff3ff878cfcfcfe3e7803e1ffffffffff300fc6
  | 4, 3 => 0x3ffffc3fffff0fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcccfc0e3e988be47fc0a28939c0f585ff0000ffff110003ffca2bffffff59500fd750000e429abfffffc921399e6effcfc0ffff99be440000036de440181
  | 0, 1 => 0xf000d871fc060403f5d76de7f0bfbff0d75fc96112fefffca2bf25bff40400fd751812f529abfffffff25bdde6e000000db18100003ffca289fb799595
  | 0, 2 => 0xfd75c369ecafec03fffc0003bbfff000000db7b198647fffffc000088020aaab2c2484c4793803f5d4018f96beb000d750369002fefffffff9fb7bbfff
  | 0, 3 => 0xfffd7524e7ed29ebfc000092102219100fd75db18f429abfc0003fffc6619100fd75db18fc29ebfc0a2b9fb42b59500028adb1812d614ccc0fc7059dd06e
  | 0, 4 => 0xffffff2484e679bbfc0003f25844000fff28afc96ffd657fffffffe7bffe7e00fd75d810fc29abffca2b9fb7bb59500fd75c30aed29ebfffffff25bffe6e
  | 0, 5 => 0xff0000ffff110647fc0003fffc4419100fd750369e42fefffca2bffffff404ff0000ffff198647ffca2b9213bb404000000db7b110003fffffff25bdde6e
  | 0, 6 => 0xff0d75fc961129abfc00039fb4000000000000000000003ffca2bf25bdd404ff0000ffff11060403fffc604bffffffffffffffffffffc000000018400181
  | 0, 7 => 0xff0000fc96110003fc0003fffc66191000000db7b198647fc0a28f2584d40400ffffdb7bf779bbfc0a2bfe706941400fd75db7bfdafec00c0fc00019906e
  | 0, 8 => 0xff028afc961bd01333ffd78fa7b2ffbff028a3cf512d61400000060484400000fd75db18fcafec0000030da422191ff028affff1bd657ff3f039fb622f91
  | 0, 9 => 0xfd75db7bfdafec0000000da40019100fd75d810fc29e803c0000da7901910000000369000647fc0003fe7844000fffffffffffffffffc0a2bfffc4d404
  | 0, 10 => 0xffcfc0ffff99be47fffffffe73f9e7efff28afc96ff5013fc0a2bf2584f404000d7503690029abff3f00921200e00fff28a2484e650100000000da400191
  | 0, 11 => 0xffffff24e7e779b803f5d40da790bfb00ffff0000eef9bbfffffffffffffffffffffe78ceef9fbfc0003fffc44000ff028a2484025013ffca2bf25bff404
  | 0, 12 => 0xdb7b110003ffff2b9fb7bbf95ccffff2080e679b803f5d76c6bf4a7a00fd75db1afda9ebff3f00921200e00ff028affff13d6140000030da422191
  | 0, 13 => 0x33003f1c161341bbfc000092100000000fd75db79fc29eb3000038fa422191000000db7b198647fffffffe7bffe7eccc280e3e988964733ffff8fa7bbfff
  | 0, 14 => 0xff0000ffff110003ffffff9fb7bbfffccffffe3e9eefffffc0a28f3dc4f585ffffffff9efff9f8000003604866000ff0000ffff1986440000036c6060010
  | 0, 15 => 0xff028a24e7035013333fd78fa622ffb000d75036908afec00c0d46049d406aff028a248603d01003fffc0003bbe7effffcafffffffe57fff5d7fffff4a7a
  | 1, 0 => 0x6100060733ffd4820390e6aff0000ff9e110003fc0a2bfffc6f595ffcfcae7ef8bfe57fc0a2893940b585ffffcae7edeefe54cc002870584d004
  | 1, 1 => 0xfffff5e7edecbfeffc0a28939c0f58500ffffdb18fef9f803c0036043f0000000000000008864403f5d76deff4a7affcfcae7ed8afe5403f5d70c23b0a7a
  | 1, 2 => 0xfd75db18fc29e8000000604844000ffffff2484e679bbffffff9213bbe6efffffffc96fff9f8ccc0287059dd00400fd750000ecafefffffffffffdde6e
  | 1, 3 => 0xfff28afcf7ffd617fc0a2892180f404ffffca2484e67813333f038fa622f9100fd75db18fc29e8cc002810180d00400028a000002d617ffff28921399e04
  | 1, 4 => 0xdb79188647fffffff253f9e6efff28afc96ffd013fffffff25bffe6efff28afc94fe5013333f038fa622f91ffffcae7edeefe57333fd78fa622ffb
  | 1, 5 => 0xff0000ffff110607ffca28f25bdd404fff28aff9effd013fff5d7ffffd4a6a000000db1a110003fffffc921399e6efffffffffffffffc03c003604bf6000
  | 1, 6 => 0xff028a248402d61403f5d76c63f0a7a00fd750000ecafeffc0a28939c0f585fff28a2484e65013fff5d7fffff4a7aff0000ffff110003fc0a2bf2584d404
  | 1, 7 => 0xfd75db7bfdafec03f5d76c6bf4a7affffff3c94f679bbffca2b9213bb404ffffff2484eefffc00c0fc6049dd06e00cd40c36988ae47fffffffe7bdde6e
  | 1, 8 => 0xfd40db18fc2843fc0a2892100940400ffffdb7bfffffffff5d7fe7bf4a7a00fd75d810f429a803f5d76c63f0a6a00fd75db18fc29e803f5d40003b0a7a
  | 1, 9 => 0xff0000fc96110000000000018c06181ffffcafffffffe57fc00039fb400000000d750369002fec0035d40da400bfbcc0280e3e9089647fffffc9213b9e7e
  | 1, 10 => 0xffffffe7edeeffffff3f03fffe66f91ff00003c9611000003fffc0187bbfff000035db7b1987effc0000939c04000cc0000fbfb110003ffca2b9fb7bb404
  | 1, 11 => 0xff028a24e70bd657fffffffffffffffff0000ffff1100033335038fa622b91fffffffffdfefffffc0003fffc4400000303f00006641bbfc0003fe7844000
  | 1, 12 => 0xd7500000029abfc0003f25844000ffffcaff9cfe78500035d4000000bfb00f0000000e40003ffca2bf25bff58500fd75c369ec2fec03f5d40003b0a7a
  | 1, 13 => 0xfffffffffff779bbfffffffe73f9e7eff0000e7ed088644033f030da622f9100fd75c308ec29ebfc0000921000000ffffff2484eef9bb3000038fa422191
  | 1, 14 => 0xffff0000eef9bbfc35d7fffc44a6a0000000369000003ff3f03fe7a66e10fff28afc96ffd013ffca2bffffff595fffffffc96fff9b803ca280003bb404
  | 1, 15 => 0xffffffff9cfe79f80035d4000000a6a00f000db7bfd8647fc0003fffc440000000000000000003fffffc939f9ffefccfff5fbf9fcbfeccc002b7dfc6f195
  | 2, 0 => 0xffffff24e7effffc0000036dec66191000000db1a1980400035d40da400bfbfffffffc96fffffc03fffc0003bbfff00303f00006641bbfc0a2bfffc4f585
  | 2, 1 => 0xfff28afc96ffd013ff3f28921209e04ffc280fc96999003fffffc9213bbfff00ffff0000e679b803f5d40da7b0bfbfffffffffdfefffffffffcf25bdde6e
  | 2, 2 => 0xff028a24e5025617fffffc921b9de6e000000c30800000003ffff6c63fbfffff028a27ef03d65403fffc0da7bbfff00003518121101a80000000da422191
  | 2, 3 => 0x1812110003fffffffffffffffccf280e080ec9003fc0a28939c0f404ff028a24e703d617fc0a2892180d404ffcfcae7ed8afe540000036dec66191
  | 2, 4 => 0xffcfcae7ed8afe57fc0a2892180f58500003500000001ab333fd78fa622ffbccffc02080e43803fffffff25bffe6efffffffc94fef9bbfc0003fffc44000
  | 2, 5 => 0xff028afcf71bd6140000006040400003300001c1611000003ffff0da7bbffffffffffc96fff9bbfffffc921b9fe6effffff3c96f779b803f5d4000390a6a
  | 2, 6 => 0xfd75db7bf529a803f5d76de7f2bfbfff28afc96ffd013fffffffe73d9e6e00fd75db79fc2fefffffff9fb7bbfffffffcaff9efff85003c0030003b0000
  | 2, 7 => 0xfff28affffffd013fffffffff7fbfff00fd75db18fc29eb333f2b8fa62bf95ffffff2484e679bbfffffc921399e6eff028a3c9613d0100000036c6844000
  | 2, 8 => 0xfffff52484e439a803f5d76c6bf4a7aff028024e7019607fffffffff7fbfff00fd40c308ec284003f5d40c2390a6a00fd75db7bfdafec000000000804000
  | 2, 9 => 0x1812110003ffffff9fb7bbfffffffffe7edeefffc03fffc0003bbfff000d75db181029abffca2bf25bff404000000181211000003fffc0003bbfff
  | 2, 10 => 0x369000607ffca2bfe7bff40400ffff0000eef9b80000036dec6619100ffff0000e679b8000000000000000ffffff278ce679fb330a038fa622591
  | 2, 11 => 0xfffd752484e429abfc0a28939c0f585ccffffe3e9eefffc0000036dec64010000000db7b1986440300030da622191ffffff2484e679bbfc0a2bfffc4d404
  | 2, 12 => 0xff000affff134013333f038fa622f9100000a1812134013fc0003fffc44000fffd75fffffdafefffca2bffffff59500fd75db18fc29ebfc0a2bfffc4d404
  | 2, 13 => 0xccffc0e3e9ecbe47fc0a2bf2586f40433303f1c167741b803fffc0003bbe7e00fd75db18fc2fec03f5d7604bf6a6affcfc0e7ed88be47333f00820200e00
  | 2, 14 => 0xffff0000eefffc0035d40da400bfb000d7503690029e80000000dac06191ff028a27ef03d617ffca2bf25bff404ff028a2484025013fffffc921399e6e
  | 2, 15 => 0x3f5d70c2390a6a00fd75db7bfda9e800c0ff6dedff1ffffffffe7efeffffc03f5d70003b0a6a000000006309864403fffc604bfffff
  | 3, 0 => 0xfffffffffffff9b803f5d40da790a6a000000db7b198647fc0003fffc44000ff028affff13d617fffffc9fb799e6e00003518121101abfc0000939c04181
  | 3, 1 => 0xff0035ffff1101abfc35d7fffc44a7accfff5fbf9fcbfef300003efe440000fff000fc96fd0003fffffffffffde7eff0000ff9c100003333f03efee66f91
  | 3, 2 => 0xfd7fdb18fe69fbffffffffffffe7efffffffffdf679bbfffffffffffffffccf280f890fc90000035d40c2000a7a00028a000002501003c0036c63f0000
  | 3, 3 => 0xcccfc0fbf998be47fff5d7fe73f0a7a33303f04066741bb33ff03efe7f2f9100ffff0000ee79fbffff2bfffffff95fffffffffffff9f80035d40c2000a7a
  | 3, 4 => 0xfff28afcf7ffd61403f5d76c63f0a7aff0000ffff1980000000d400000006accfff5fbfbfdbfec0035000da400b91fffff5fffffdbfec0335036c6260a10
  | 3, 5 => 0xffcfc0fc9699b8000035d40da400bfb0000000000000647fffffc921399e6efffff5fffffdbfec0000036dec6600000f000db18fc0043ffff2bfffffff95
  | 3, 6 => 0xcccfc0fbf998be47ffff2bfffffff95fffffffffffffffffff5d7fff7f0a7affffff0000220083fffffffffffde6efff28aff9effd0500035d40da400bfb
  | 3, 7 => 0xffffffffffffffffff3f039fbe26f91cccfc0fbfb99be44000003604060000ff0000fffd100003fffffffffffffffcccfc0e3e988be440000036c6040000
  | 3, 8 => 0xffffdb18fe79fbfc0a28939c0f404ffffffe78cee79fbff0a2b921a2f4040000000063018607ffffffffffdde6efff28afffff75013333f038fa622f91
  | 3, 9 => 0xff0000fc96198000000000000002181ff028affff13d013ffff2bffffdde04fff28a2484e65013ffc003fffff400000003500000001ab33ffd7e243f2e6a
  | 3, 10 => 0xffffffffffffffff333f03efee66f91ffffff2484e679bbffffd7fffff6ffbfffffffffffff9bbfc0a28939c0f585fff28a2486e7d01333ffd7efe7f2ffb
  | 3, 11 => 0xffff0000e679bbfc0003fffc46181fffd75e7edec29e80335036c6260a10cccff5e3e988bfefffff2bfffffff95fff28affffffd013ff3f03fffe66f91
  | 3, 12 => 0xfffff5fffdfcbfefffcafff25bff46e000d7500000029abffca2bf3dfff404ffffff2484e679bbfffffffe73f9e6eff000affff134013fffffffffffde7e
  | 3, 13 => 0xccfff5e3e9ecbfeffc0003fffc4400000ffca0000eefe5733ff2b8fa7bbf95fff28affffffd013ffffd7fe73f0e7a00000a0000024013ff3f03fff662f91
  | 3, 14 => 0x33000a040402401003ffd40003b2ffbffffffff9efff9bb33ffd7efe7d0e6affffffff9efff9bb300003efec44000fff28afc94fed01003f5d76c63f0a7a
  | 3, 15 => 0xffffcaff9efff853fffffffe7bfde7e000d7503690029ebffff2bf25bffe04ffffcafffffffe540000036c6060010ccffc0fbf9fcbe47ffca2bf25bff404
  | 4, 0 => 0xff0000ffff190043fffffffe7bdde6effcfc0ffff99be44cc00fc10180d06ecccfc0e3e988be47330a03e24a66400ffffcafffff77813fffffffe73fbe7e
  | 4, 1 => 0x303f00006641bbff3f2b9fbe2ff95fffffffc96fff9b8000000000000000ffcfc0ff9c983843fffffffe73f9e7effffffff9cfe79fb333f038fae26f91
  | 4, 2 => 0x61000607ffffd7ffffd4e6affffff24e5e67fbc0000000000000000000000000000607fffffffe7bffe7ecccfc0e3e988be47fffffffe73f9e7e
  | 4, 3 => 0x3ffff03fffff6f91
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 537 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 537 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 537 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 537 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 22
  | 5 => 1418
  | 6 => 2683
  | 7 => 1848
  | 8 => 470
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfab68eb3ee6d3e62e52d3d92da108426afa0c98ba542b5eca3152a9ea2851d289a5db15785803c8277b27c9471b338aa61e7434a5cfb47d35bda4f924a6205794a0b2e4540204cd737581f032773dcec243178f3192acdb3
  | 5, 0 => 0x9a7937709908c7e098ee26509777cd908a2b504087e823e087c3edf08752117085a12c00818591b07ecb5ae07c0acef0787066b0759efcc073231ad0704d2a006f4d1f406ce59c806c00d6806b4b3ad06957e3e06835ff1064f354f064789680606b24505eb4fbb05e246ac05c3e1b705bb0240057b391105775a3c056cf89a05583a850535083d04fa08b104e3c66904d2418d04ae014604ac193304799a3b045152560436660b0432b3b4042725390412599c0411689703de49f7039b4d3f0358228c0345f03803109c8802fa0bb90285b124027003820232522401ecb0da01bde1fe01b1c9c701a92a6f01842903011dc7d4011b169400c49d6e001b2e7a
  | 5, 1 => 0x13a1254e135270bc134facfc133f143b133210eb131393db12903a68122f630c11f0a9da11ec3f8111e4202e11c635de11b5d60d1113c2ab110a230110e94f7d10d7678310b50821109d9b10105c3ad110523a181047092a100c7b610fb4cc670f8af78a0f6bdce70f6642bb0f34f2ec0f028f330f00939e0eb754fb0e68a8770dffacdb0dae26df0d7645ab0d213aee0d11a91d0cf6a9200cf347e80ca58f0a0c7a8f160c4b788c0c3dfa730c2f0c570b93a8d60b5d47d20b5189830b4f27970b4c11e70b14206a0b0f7eaa0afeaaf40af2fc890ae1ae270aa938890a87e5080a616e400a41c1f20a3913310a2cbbc50a21e88509e8966a09d23c4609b21dee
  | 5, 2 => 0x1dd874271dbebe251d8b61df1d83aae81d70db5d1d5e59c01d56c32d1d3579b01d25ce7d1d15bc961d075d211cda13561cd466d81cbfdb6e1cbcbc0e1ca2f1c91c9d50bd1c8a164b1c82476a1c807f621c4f11871c0f6c801bf3840f1bb8d3041b8e973e1b88a35c1b59c1ee1b4d87aa1af0745d1ab7bfb61aa6838d1a80a8be1a4c1887195ffd3a18f72b9918e5348918b1e816188fbc181883bc8d185c238d185c152a183dab0118032d2417f8082817f2968317e6fd8d177d0311174b622d1745ebf0171077d816c9b26216c3827916a64a8a16620fe615fd38c41574b9c71559c852152fa4df14d0907e14c236f414aa1a59149d9a35146ab79713eb45f9
  | 5, 3 => 0x2bb2e43d2aff40ca2ad8f7322ad6fb9d2acdc4082a9c6f7e2a9292032a35367a29a24ae3297d75932957f3e428f57e0528846006287afa25287523402864582327e6059927cee12b27aeb40527a9ed2527783bf8275354f4273c656f26d1082326b6b8a826b3139626290ea825b927782583876c257738d9255bee6525525ab024cc2a6824aa70da2452a6de244b891623ce941923c3ecc9228b1bac226fff4221cd720621c1b7ba2158d0c8213d58fc2110cc4c20e9f4e820b5e8e52081a484205b3d48204fa6c020442d821fc79b7d1fb3cfb41fa346e11f98cf891f7b7d4f1ef9c8061ee5c82a1ec3c2351eb117411eaa6ecd1e11a8fc1de5a4f11de0fefe
  | 5, 4 => 0x38127057376d3250374e262436fb677536f08c79364f25ee360f3a6b36095ac535fe7cf735e88601359ad32a352baf1e3521b5bb3507ae9434d3a05234b07bdd348fe41c348693ee3474d6d93431619234132c2c34081ef433b6c3d633b1285433a939ed334e9efa32d87bca32779e13326a466232554f9532459a7931c9358431c4dd33319ede3e3190a27431908fa93082081730808258307235f82fdf42292fb0cb092fa8dd022f9e29c62f7cfda82f73df982f6e59692f556fae2f3faf012f3e3ee22ecff2ff2ec264e32ea053c02e6454192ddfc0ce2dd94dc92dd1dd2c2dc711d92d4d75cf2d1a5e032cc08aa62c9240172c79af3a2c15f2502c076e9e
  | 5, 5 => 0x43a9cb35438e5c9c43869a3c4371190d433d748e4327961a4317d32142f2bc3942b310a2427884834278061b423574cd42006c0a41f327ca41e7ef8841da156341c584f7416dadf641598a98414f11a740fe5bfb40f8148040e54fb840c8630b40b16d174084e8944060750b3fcea3a33fbfdabc3fa3fef33f88b6773f187a743ee07e6f3e9519623e2cc1263df3cfb63de327fe3d7713643d6846243d534dde3d49fe863d1efe763d1973873cf73eac3c7fa3f13c6c1b5c3c2ebbe33c1eb2163b810d433b26bcd33b1775e03ac0c83f3a6730b1399dccbf398452ec397b0b4538d3306f38accf6538a98499389ba6db389123bf388dc339388c3d4038449743
  | 5, 6 => 0x4efc7ad04eb335684e8be6fc4e576c614dee45c24deb44994d85f7684d351d4e4d3263174d2321704d0bc2944cafb5574c9d34864c8da4104c85a8934c4ab2214c33cd814c3324a14c2227d24c0d2c644b2ae5fa4b10f8f84afddbef4ae5a42c4ac2f4dc4a4d13ed4a1c3b294a05f99349a63e1d496cb779495c4359491ad118490a3f054908f6b148ef1b4948d567c748ca75cb48bafc0048977e70486db1d2482ef6994820aa39481608e147d9b36f47d97b8347c5e42a47ba6f57479dcd85474a6e6e47071bcd46c7e526467c68c546551a5945c58276459b51c045298ad4451fc269451593ee44d1374b44a9210d4476fecf44396d714432d14e43bda3aa
  | 5, 7 => 0x5cc72c2e5c8536125c3cbb7d5c31d71c5c0ee6535bf66ac85bdea41c5bcff4a35bbe442a5b8788455b4cf4395b0951b55a8547db5a7f479a59cf6fa158ae888357d02cc957a21cab573d9b11570b971356c47cff56c43a2056c269b455fb082455dcf5d45536d22b54e3b3be54aa7a7154a3103854950bc6547fec98545591a3541393f253fb3fe653b0354953505ca05305290652f9c17f52a410bc5255a70452457ed451e0ab7a51b7a84f518a26975187488a517da7f451379cff510e70b450feb2c350ead874508c905a5077bbe0507545cc506e50b45068524550670d3150189241501048264feb34b84fd421a94fa6371b4fa3dc5a4f6906094f3f6286
  | 5, 8 => 0x6774de56673097c6671fa44667060ade66eefb1866e52d6c66b0b1da667a9b7a6667fc01665c9f9a6657c7b4661cc366660497dc65aeb0a765a28f47659b41606573fd0b655dc89965368952647f9c0e6445b2f66434851b641c7221641310fa63d09c1363aff095634dbf5f6326ca1f63265c9c6309d51562dead4e628f1975628135d362698aa0623e65d0620856ae61f3fdcf61825322616711506163a48b612d66dd60fb245460cba1df60b8e83260a68ad0604f080e604a09165fd476c85fb313a45fa1f92f5f9350b85f12e2675e9410545e8907db5e6544605e44d2e05e312f5e5e27d0a75d95a5205d765c245d15a7b85d0a70e85cf9ed435cf30af6
  | 5, 9 => 0x734d7fc073247cd072a1afaf72a12fd8727c9e5b722af2b171f5853e71ef0abc71da1f9d71cd987771caa9ad71c5f6d67192b164718f00d3718ba413716c97e7714ff61571353e1770df592b70a9e86570a9bbb07066fb467056fa9a6f6163816f338a476f2dad0a6f2a503a6ee7ac186e4d54d96e13656e6dafc9986dac33f66d8394b36d80a4696d5e2de06d4162996ce429946c96e8b06c63f50e6c2f86cf6c21700b6be203c06b7a6c216b020b756afd79326ae7fcca6aa3097d6a9c43906a7961af6a6eba5f6a4c86976a439c8c6a2dd4606a23c6d169c92c2b69c2e3f3699b0305698350aa6935e9426924f4a168dac7c86895417f67f2807567e7438d
  | 5, 10 => 0x7d8f29d67d21dcd87cf2cc527ca4376b7c87e4cb7c52a1cd7c47ff447bfcb2867bf887267bc885e57ba8b5ea7b92d40a7b844c637b7e6de87b3ab1b27b29d4647aa10f2f7a33357b7a2adb927a1a7ad579f9caad79f914ca79a3648a79a2fe5b796c8da279458d9079097be278eec1c978ec58f578d7395978d4af8178261e1b77f3126277bf371977a65ca2779173f2775bd124774fc6e0771d038e76e732d776bb587d76a591ab76860503765bafda76179ab575c9ebd27579864d756eef7975527129751b9ac57514c9147501b4f674cfeb2874c8e4467488f4cd74583cae7400ff8573fa050d73f8436573e1f35973d19250736b583c735a681373575237
  | 5, 11 => 0x87575300872884b4870b72a8870b42a186eb668086ac15d386a1f3ff85fc8b6b85ef7a7385e62da78592f12185713df8856c5a63855fa9b884bbaeb68491b0f5847ec8448459e6af83c8e87483be558083b9c8f3834373a682f1df8a82e9dee782aef7d4826a021e8251037982388d0f8233079982273ae78209e96581e9869f81cf359481baafae8187ed788179b1c3814ba25e8125da298111fe4780d3447980c343cd80aefafd808d5fcb8085b96e806bf4198059de708059b4ca80489a5580381abe8025d8db80167f827fa3d4cd7f59833a7f3bf1557e9ee69c7e9c05607e8ddc907e686bbd7e2592907e17ffe67dfceb827ded9b327ddea3707d9031e3
  | 5, 12 => 0x91a8a98591a3b172916dc272915305e99112a78d90ff739890edd0a3906e9278906c96e390624bce9036077e90320ac490096e648fce7a1a8fbc70708f432ba08f3197cb8f187f688efa0c278ef5fe9a8ef15f5c8ee2e2768e8449198e19fb4c8ded05d78da600d78da111ac8d7e43418d72b2bc8d35aa3c8d2e7f8c8d27365b8d0e3d618cffe7ef8cfca5328cf19b8f8cd200b58c9febc38c63f0978c588f2a8c0ffdf58c089e8c8bd61a128bd4586a8b6f62c58b347bb28add9ee48ad562088a74e6b88a58b36089e8422489e1245c8971a020895dde38894c245d893a4ec0890239ce88dbdaea8870528d8863bed8884788ca8820b6f28806f0f987857049
  | 5, 13 => 0x9e44ea8e9e44d92d9e3142219e2093729db328159d941be99d772ae99cdc25cc9c87c36a9c774f1d9c5f41599c5cac759c5389869bb6a7249ba4fd799b66a2bf9b070a299aedf0d19acbb8459a7039489a693b989a303f839a2d187e99c15eba997597009902243b98e7ee6998e3818498ae637d9829dc6097db35bf97b155eb9722897696fef2999696024e969359d3966e9182962840f596161d9e95fa70dc95f60815955c73e0954dccfd951a6b599503f4af94ef2d7494de92fc94c2c0f494a8875e94661a949435ef06941a15c493e4202b936b4855935cad1f935a82ed933de8f892e3111592b7f9fa9291c07c928dcbed927715d5922c1bde922b8fdb
  | 5, 14 => 0xaac0541caa856d09aa756c5daa3ebc53a9fd04b5a9f55c44a9e4ff8aa9d12a32a9c86c94a9aa197aa96f3267a94fb163a933df86a92df3ffa9216c7da9101163a901e791a8d30d31a8b6f3a7a8a18d69a88c6179a832c5f2a82c68f5a7fed1d9a7fa34a4a7d408cfa7b1abd1a77d4186a776d3d8a7425a73a72c7ea5a6c06c99a60cc836a5e17ccca5a80242a57d26b1a570757ea5201168a50a9491a4dbfcf4a4a48c63a48a5629a458e11aa41f498da408115ca3474abda2f50341a2c3efdea2b9b3e9a28c961ca229cd95a1f79665a1b41f4ba1689da5a0ffb4fca0754b72a028e32a9fd92a169fd75d549fc312b39f92a8789f36a4059f0499b99e4ec094
  | 5, 15 => 0xb617a1f4b6144b75b6096178b5a813c5b59279aeb4e76922b4878a98b434af1db43421bbb4305262b42b71ffb408fb76b4041621b3f5b0b8b3854090b3673378b306cf33b2bc39acb2626ce2b2405994b1ee0b5cb1eb4dffb1a05bcbb15599a3b1371372b126a09bb0cf5033b0c4036eb073f9c1b05e4624b04d5eb4afe14cf5afd03d78af8bc68faf870420af85955eaf1116c4ae6b030dae222187ae08375eadf81ce1ada6d896ad88a447ad7d7b28ad5f440dad5b7f70ad29e202ad256910ace13860acc778b6acaf6572ac73bd89ac6fbccdac65d9e7ac448a86ac0b28a7abeab59fabeaaa51abc9aefaaba6f451ab5f144dab41cc3dab07ffcaaadc652e
  | 5, 16 => 0xc24458c7c1d17149c1a936aec13676f5c12c20d3c0e67a65c0af2236c0804ec6c0698a0ec0238c32bfa8a8e5bf8dc0d6bf4d3f2dbebdcb67be38f8d3be13984ebd6197b2bcc3a388bcbe573bbcb4b6d2bca5199fbca13259bc65cef2bc4ff663bc3467ddbba047f7bb73b1dcbb429a52bb21f3b6bae4c335babdefacba956846ba8fb7f9ba7b3b93ba5f48e1ba320037ba1587deba033443b9ea82d7b9e2a185b95bc058b94c7d45b8ffaa52b8f8cec3b8f55430b8e3c172b8b17e5db851477cb83d7efab83671a9b817657db7fac3abb7f8d72db7ee0fa2b7e576d4b7b37259b6eae41cb69dff85b6944e09b6643934b6564311b62d158ab62845fbb62337be
  | 5, 17 => 0xcd56e369cd4cd099ccf9b224ccb05c18cc98858ecc92ad5ecc2d4a3bcbf84ed4cbe8c09fcbd1c5bdcb9e758ccb7ddae3cb4836e2cb42fd0cca6f46ecca696c55ca649689c9b20d67c9a8ac40c959c56ac94a48dcc9376012c91d7b75c91d4708c8f51e64c8d2f519c8b4b6fbc87a032ac85a58d5c84d26aec84a2588c83c41e6c8362e15c8282b78c8247f59c8189798c731777cc6fca4d1c6ed2bc9c623c7d7c61711d7c5dfa45cc56cdc4dc5693ce5c54eb72bc509b23bc4d9ccd5c4319d97c412c680c403c69cc3d46b6cc39c8bc8c399aa4dc398f53fc385dd64c33ee791c33b2952c31e6170c31de142c31dbca7c2ccaf43c2c069bac2b87a33c283fd73
  | 5, 18 => 0xd98fa053d9672d96d905915ed8bddaf2d875feefd827b1edd7ffa137d7d20073d78b3cf7d768ee04d761a366d748eff4d6b72becd699e06cd655a3b2d63a838bd6150dd8d57207ecd55faa61d52250d3d5113cddd4e29275d4dc9234d4808ddad3fbb5f7d3d06986d3cda0b4d3910071d3035cc0d2f51060d2db1571d2b36c22d27c4048d25874ebd24d9544d20e153cd1f063bdd1e4ee82d1d4531cd1af85ecd152c398d13c2ff7d117a55ed0f4eca5d0cd9b60d0b98aa8d03ab602cfcce557cfca24a7cfc36fa6cefe7f9bceee877bceeaf591ced5e7becec6f921ceaefabcce7e3549ce70c613ce22b64cce20ec0bce0b09aacdff4cc3cdebfd7ecdaa9c4c
  | 5, 19 => 0xe9c4128ce9bbde7ce95e83bae9160403e90b312ae905fd73e8d7f4c1e8959fade894e16be88ecdfce88d52f4e7e69ebfe7c8a2dfe6e26760e6d65ddbe6ab8b4ce6a2befce652de95e625bbbfe5f6a717e52cdbf3e4f6fd9ce4eac3a1e4663894e402a8dfe3ca860de33e4393e2497cc2e21d8011e1d49e8be19be96de1070778e0d7e614e0cfb5fae0bf7668e0b9ea34e081bacee06f0a0be0392e8ae0366ddae027a785e0263a8ddf6b300fdf58fdb8dee5229bdee16389dee0de5ddeddbd64ded8b9d6dec90a4fdeb98416ddf8c156ddbc6153dda7d948dd94053add3bf7e8dd270f38dcfa38e7dbf1bbd0dbf14b20dbdec701dafbd8b6dae07eecd991bdac
  | 5, 20 => 0xf3c5ecaff3badc06f3ad205df3a8be2ef373a5edf349a38ff336acf2f3009692f2d7edbbf2c41ad2f2bb448ff2b5f63df2b20af4f2958335f2805d7cf25b3d77f2369a24f216f149f20c8165f1f62741f1c1a9cff1ab4753f1303a9ff12039f3f118a317f0b2e257f0733a2aefe7af78efe77decef61995fef4963d4eed89ea8eea5023aee7fcfaeee42f22fee1261a2eded2809eddb6e43edca0943ed8693fced859746ed6feb6ded5ec184ed3777e4ed2e9114eced51e2ec9f2ba9ec98e647ec52cfd8ec4b1034ec4696caec306edbec27f447ebd26172eb82cad3eb1ebdbfeb1e67eeeae63464ea86449fea3e8663ea25fc9aea109bd5e9e1ccf9e9d5b4c2
  | 5, 21 => 0xfe6bbf30fe60d8f7fe5e3feffe3d7f5afe3392c6fe119f2bfe0ba2fefdf292fffdbabaf0fd9ef5ebfd9370cffd7a479afd491208fce8fd95fcd7e320fcd65100fcd031abfc8ea292fc4a3420fc17fa48fc0f30f4fbffa3b2fbebacc2fbe8ab19fbdf8ad1fbdae659fbc51049fbb9855ffbaff45efb6da730fb3c6399fb32582efb0e55fefad017c7fa920a1afa585c3afa138b66fa069f81f9b1065af991378df97246a6f9497ec2f8e1fcb5f8d8f31cf83053a6f8275bc2f7e11725f768ac3cf7385a68f6dc2458f6bd788ef69204f2f65d8b0ef657df2bf64908d6f5efcddff5c9d3d9f5b8cb70f583ee4df560c2e0f55ac421f5085cbdf4a7221ff423450f
  | 5, 22 => 0xffde61c5ffa0ee0cffa021c6ff78dcd6ff27aac7ff25fec6fef0842afe8df8d7fe85fae1fe7d89af
  | 6, 0 => 0x4ef569d04ec0aa804e1bb0304dfcbbb04d2ba6904d1bacb04ced75404c7292304c4b3cd04a90cf304a8ba3f04a84eb104a28d0604801864046bcaee0466486c0459b56e043e4929043b317703f8807603bd17b403b01500039a2fb8037a277c0379bf6e034b090203436d64031cba0003127868030a58d90300e79802fadec602ee4fe002ed76e002e58f2b02e1c41802dce2e6028c61ec025bda1b025a674d02253f7f0215d8d90212629501ff841a01e89d3701d6a38701cc4e37019fe3bc01916fd3018e5f060176194401509cbb0140f5c40136f53d012c88370127806a0120fec00107ef6200c2068600a684b400935446008129470060d3a3001f5035
  | 6, 1 => 0xa21ffa80a14367f0a0a8c8f09dd1e8009d61b67099ef2480998ff3d09982abf0992a44d098a9592097f9099097431db09629d3b094a913a093739100920d6f4090921480906ccca0906bcf708fd53a708f1023d08eb11d108e026c608c025ad089f46b608997eb20877ee5e0825e943081a82a40807682c07faaf6d07f2188507c8efb807b53d5f07aff40307630e55073464ba071d7f6e070bcdf00708e68d07077f130706d67106dc1ed006da290106d68ca606d035a806c8a2e206c155ec06ba95ac0696526606954c4e06292cda05ff187405e8e1ea05e2fcbf05e24480057453e1057088e3056412ac0555afeb053cd0080521bb1e050e59fb050458cb
  | 6, 2 => 0xf5467020f53b1210f44035e0f34a1ee0f16c98e0f0b03a70eff0ee30efd143c0eaeb91c0e9455730e7efee30e7d5dc60e5237e00e4aecf90e24a4bd0e19ba640e11d3120e024fd30dea3e300de8e1ac0ddf2ecf0dc001ce0db630060da5edd40d9aa39b0d9148330d8687440d80bf820d5babb30d587b960d558ac00d54260d0d4adc9c0d4608330cfb4ad80cf7e3590ce919930ce66fba0ccc89c50cab00340c586d1d0c466fbb0c4566350c3b1b790be6965e0bdfe2850bdf42b70bc0a6370bba1f0e0bb7c5870bac96140b6888640b4e344f0b2da45c0b1f9cb20adbb60f0a83367b0a7dd8490a747c090a5474a30a40ba3d0a3924100a2472d50a231d2a
  | 6, 3 => 0x155c002a153dc90f153a0472152e07b91525270d14fd2cec14d188b614c4e8b114c22dab144510e214230f881410b71013e9ada913a84c43138b7ef713719f0813566e0f1351838e134a5f45132df8d013279691131db8c513128ff712cf5ee212bedf7a12b5424c12aea77512a47ac2128d70b0127b9e6b1277410f12518f3712454300121d82f4121d41551210ea0e120f7cc7120e1d1511fd835e11cc02b711b6a54211975b931192ea9011692337116362c91161315a1130b853111883f7110c790110ee966510eddf4e10dab1d710b26f0a10adaaf3109cfdbe107af3ee101020bb100e46d90fed4c800fb28dd10fa70ca00fa6ba010f7589dc0f5558da
  | 6, 4 => 0x1b4080901b330e091af9745a1ae554351ad6b2201aac44e11aa3f2cf1a97ec0a1a8db62e1a5c612d1a4ffa701a4e99c119cd187719b3336d1991c9b6196d84d8196a33d519603e0819522e49194a6ef119133f4118f72b9918f5625218e7f34a18df6f5618d5f27718cebcab18b7d6a118a79c2518a2887018a2261b188dbef5188b1a8a188321c7182be3b617f2e00d17ebb4d217ba76ca17aec27a17ab3a0a1792beac179288bb177d0311173d99d3173c7edb173a7fd2172b656d17198e11170eb1ff1707a32c16e6173f16b572ac163d9161162667bb160d27a616075df115f32f5815efd53715cc152e15c7ab0915a9146d15a26779157399dc156ada65
  | 6, 5 => 0x208138a1207dc78a2067ce0520481b3220401f7e203bed1420256f432021f7ec1ffcf6b01ff697a91fde28751fce64f91fb2b34e1fa504bd1f9fdaea1f80cebe1f7108e71f47ae601f1ad75a1efadbd21ef1b9b41eb7319a1e7a11671e5d01b71e506d1f1e3af2fa1e3a1e781e2e08ae1e2078df1e06cafd1e007a9c1de545731dd005611dc5370d1dc398fc1dba3b851daf5b251da98e921d8fad071d3cba801d2f57b51d1e0d391d02cc661d01e8031cf17c511cea6f001ccc38b91ccb62d41cc5ee241cb8eac51caec1021c9472021c76f1861c690de41c4a1ca71c3cc0641be29b231bd4957b1bc7c6171bb794c01b78ee4a1b741f841b6794231b53c98d
  | 6, 6 => 0x25db164625b885ca25af6cd525a631e725a1f1bb2577c938256f04992538d802252f027025213ba324f21f4524e202d824cf9e8b24aac6c2249e36352483445c247d6e57246fe6b1246db39d246a95142432647a242e7b652412e68023bb0f2e23a32aad238134542355388a23397654231e48de230d3ed522f6795022e34e2622cfabe722c348372296b0372293fd2c228b1bac226e3cfb2259c0952251c6422215391521f40ce021f0654121ea9e2f21c1268721b9338521b47a8621b2ab7a21aac579218ac782217f79542174529221601bba215ba59e2146fb0a2136b3312102848e20faff0f20f8d13020f0dfa220eb117d20e5364d20dec2b020c272a7
  | 6, 7 => 0x2c546be82c2553832bfc5eb42bfb851e2bedc5d12beba78a2be596ff2be24b9e2be076692bcbc36d2baceee02b7b10ca2b777a412b775c632b720f082b69a9402b411d252b3a830a2b1d6c932b1b29402af8ab672aedfda82ace4ea72a7c1cb12a63f1352a2158052a13812c29ca9b4e29a24ae32998d386297b00f9297278cf29618100295445db2946087b293d465f293ba0a6291a91c728eea4db28d5208c28aed04928a9866328830b3d287912c3285fcfb3285ed3c8281ae5f427f752d927f3be8a2787f2d127804949277e7b03277e5ba02732ae5227040c5b2700dfc926b1aaab26847d812666b4bc26225509261187a82610bf7825fe2e6a25fc03b0
  | 6, 8 => 0x3279d12032667517323ffef2322895b232248a3e32131525320ae0c031e74d8631e38fa531dd137c31bca46031a92d7c31a8e5b9319e1308318d6b51317160ba313010b03128cdde3111c5df30fb8f0c30e3fdc430dfd68b30ca8a6d30c5946e30bbe97b30b17a1b30aad1b0309632583080b66f306a514c3058882c3051b2973026871a301ee6583016e5b43003045b2ffbf3ed2f86e4712f34a4b72f1e60c42f1893e02f16e3032f10481b2edb9ffc2ed980092e82a4692e39d9f12e39aeba2e0dc2c12dfd45f92de495f62dc063562db961db2d9759892d75173a2d6426162d22194b2d1944242cd87cb02cce44502cc4dd1a2cc08aa62cb0b2722c5ceac2
  | 6, 9 => 0x37abb8ae37a5dbc0379f4bfa379c5e96377cc1043779172b376e4680375b451c3753666f375106f537471223372d9f03372d778536dd049d36be49ba3693245b368ed3bc368d10323682ab04366815243635eba136357af93626626f362501c0360dc46535ff710d35e4a80835cbf6cb3595cef1356b804f3539d51635218ca53512e7aa350a98df3504035a34fa223e34d9fd6e34d8372634d50f5334d0524634b5b02834ac89d0348ee11a348e3ea03487f0be34706225346037e73434b34a33f624dd33ccb86b3393a9c533907057338fcc9d337dcdce3349ee2d3337329d333471313330f37a33158d5e330c482f330a3dc932fc7e7c32b61ded32aeba13
  | 6, 10 => 0x3cbb76713cb91df53ca458c83c83eaf33c69be733c5bf64b3c44c12e3c2ebbe33c296eae3c279e1b3c18a7ec3bdf0af13bdad1123bda3af93bd3c5143ba4ccf83b99557e3b9850f93b9724333b7cea8c3b7cd2bb3b54dc9b3b39acab3b2632333b158b593b1336863b0ef5d63ae6e1be3ac5105b3ab921b33aad0f903a835f673a6730b13a2c1a463a27aaca3a1ffae439fbd5d039f3cd8a39b2d81e399dccbf3994c18439908f8b398497313956abf9394eb79d3948b289392d71f9391afdde39188b2f38f7f67a38f22c1f38f13ac338ebcc27389e87ac389d839138982278388fae3c38792ff2385eb2dc3851b4fa38447b223843e30a3822e90638211825
  | 6, 11 => 0x42cf710042b50c3742b310a242a452034289fa204282d485427617404275a8294266a48f4221ef3141eff53f41ce3f9941cc8f9741cbb10d41c7da5e41c6934a41bbc83b41add54d419d083c4195ebea419147bc417c23934174e88b41556020414972724143c53740f4101b40ca192240aa0d294096f98b4082a831407912933ffff36e3febc6d93fd1b5733fb2592c3f93ba183f744c223f6d6b873f669bab3f6047c63f579c533f52d6003efc2c213ee021603edb1bce3ebccbf03eb948463e8c2a8d3e87cfd63e8080d63e621f1a3df392da3de61f3e3dbef6853d6089e83d5ab7533d4c4c933d151a3f3d136d0f3cf4cc923cd753ee3ccc8d5f3cc11777
  | 6, 12 => 0x47ee5ba547d755cd47ab83ac47a7ee554754a2ca473782ba470d6b6c46ee1e7a46e5075246c6e14746c57dde46c3a79d46bf635f46b73ed84681b236467c68c5466f2d38466a834c465cd432465bf6a946551a59464ba0d94629b14a4615eef6460e5b09460355af45f7c1ec45f3324545f20e3245d842c745d34b4845c800f145a326de45a2ebb8459da2d0459ae655455ac510451a7cea451208a545087f154503a23144fb025f44d8bde944c2f384447fddb4447b8dd1446a14ea444cbac6442a54754408063a4406448b43db460a43cfd02243b7461c439ccdab4397b2524392a39e4346bb5c4342928e433d748e432458eb42fd00f142f3327842eb4e2f
  | 6, 13 => 0x4e1666f14e0e202b4dd5dcef4dd46f734db9b9214d1f580a4d1014d14ceb04404cd5829e4cd3fa704ccd322d4cbf9a0a4c9ce0f64c93ef9e4c90aefc4c780a184c4876aa4c47d5704c44bd964c4070fa4c02f4b54be012094bcf77c24ba5a5724b6323664ac5524f4ac4d4d54ac2f4dc4ab114eb4a8bb4124a67e54a4a5574074a42944a4a1976ab4a13fd504a13648749f6e68449e7d2e949d3adf849b30aae49a5ac5c498777e7497a280d4974415849682f724926da5249265da748f400d548e8c52c48e6319848e61d3348e58c7a48bbeb9048ba4cd848affa2748986f36489539f9487c7ae4486db1d2485c975d484d8f0d482ad3e748062c8748006d01
  | 6, 14 => 0x52902afa528eaff25271dc11527194bb5264c9a1525763aa52307936521df865520ffa785203bfcf51f358d351d871f251d38d8051bb100751b9c8c551b0f4b0519a6cbd51937c02518840d1515da6f5515c0b965143b5e65133adbd5106cd2f50fcf3a550e9b62c50e4827550b465075090aed15086271b5077bbe05074343b5070bee5506d52fe506a6fbb5062db43501adf824ffd2d2a4ffaef5e4feb34b84fe884da4fb19a604fa727e14f950d514f8fa7384f7c2cf14f7a1fca4f6b50084f20562c4efa7c054ee60e784ed93f6b4ed26dba4ec0ec624ebe8a5f4eb4e2dd4eacdfed4e8a104e4e6ae8c14e607ded4e600af54e4f23594e3452104e20c245
  | 6, 15 => 0x5989ea525986e798597a2c785973a785596a0b0e5961e9d9592cb1105922103e58fe779558f7281958d2ef5e58cabc705897edc158820c58586d3b99585021235849ecdc57ddf91657acdcfb5772c1ee5769f3945759c6dc575404975749808c571ecd2b571d0db2570d55c456e99e8556e760a756d27ff756d15f1156a498125698e0f55697e62a565c95db56598f5156467a305626f5f255e437f655d4374a55c1972455939d125581e783556888c355517fcc5547e2925536cc5855273781543154da540ef3dd5406794953f4d69053c09873538a23005380e1fd536d6fd35358ff9153568e1b532f4f54532970a65325ee435311ad6052be9f4952a12560
  | 6, 16 => 0x5f9c22445f8b3ed65f8a3cec5f77075d5f4561575f18fa8d5f16df6a5eef6f315eee6cc35ed6be5b5ec1b62e5eb1b9325ea29ca35e7677965e62bd425e5800795e51b4955e4b423d5e16922f5e0e58015dd02b305dcef94a5dcb79d65db5d9da5db066c75da858db5d9cf95e5d7f00bd5d6f131c5d6cf7de5d458e4d5d3949235d36da815d07c15d5cee1daa5cdb09855cca781a5cacd3e75cab12795ca081215c90da475c904ce55c9010575c80b7f95c55ab015c4585035bf4ea945bce5cda5ba7fa825b293dff5b1531f45acf511e5acdb45e5ab42d645aa29fd45a947b3f5a5f2f775a5e716a5a203e645a1104445a0dbc9659fea3d159ed0bc8599bb9bb
  | 6, 17 => 0x64a78b1d64901309648a45a8646e66926462c36064541f1d6452749164414c6163eafef263b96b5b63a2cf40639ec902639db42063953c9663529a3f633ae6df631b82de62e5d0c262bb6f5162b6b32d6271db436270e9ec626f9f846268879f624b76a56235216d62333c316211d21162110726620a63906205198861da81d361c53bf461afc2fd61941ab4618f8b5c617a1f1e614e915561449132613e1bf1613883c46101891360f7635b60ea7d6d60cbf79f60c7ef9860c081b760bf89df60b5eba760b17ccc6096f619605645b360463e946043697260407ce96018526e600fa3166006e8ec600620b06005e0c45ffcfbdf5ff8ce565fec466b5fe65585
  | 6, 18 => 0x6b8da6246b82571f6b7e2f266b7898056b131bdc6b0b64596af1a1046aa3f5416a7963b76a6c3fff6a6ac4f76a51ef4b6a1cc2606a10d72669ed65af69e443ea69904ec9698e1bbc69814c58693cf4c868fc2aea68e91b4e68dac7c868d28d1968c006ab68ac31b3685e3b266858d975681784b567d9ae0367c499df67c2a6c5679003e367759bd6675bef47675761d8674f80146746259c673be8ed67270b19670bb48a67098b0766ebafff66e3177166d6622266cf092c667be5e6667a9b7a66613717665c0eb1664fd2536628ef8c65ea353065e3c18465cd54a0657452cb65697ee16564c04b655c5c786557184365193ad36514094364eb115764d6bfea
  | 6, 19 => 0x720b40c771ed194971ea909b71cb118571a49b6071757dcb716d6767716a0511714a3f71712c1109710ebecb70e08be070d0005d706320a97052e552703897c2702c36287020915d70144b3b70101e426ffc85876ff92d126fe813f56fcebf566fcb24f06f9d05976f628da66f5ec4046f530d7e6f47e7946f3ffe686f35dbe16f2d851d6ee7ac186e9ebc8e6e9e8c206e95f5ba6e8c61726e7403406e37c3096e2b7a306e1f8afd6ddaad496dc0b9966daed9f16d5e8afe6d36bf876d1a72c26d11f9866cbe36866c7d452b6c75c8126c65d0ee6c5c019d6c57d49a6c4603816c3fef2c6c3943426c2088d56bf0de9e6be983276be669756bdf4b4a6bbccef9
  | 6, 20 => 0x7889854d787c201278325ab87830bf1a7822539978205221781b2c7477f5606f77f21fc777e8a00977dade4677d4e35b77b3d4e877a745dc7793516977619dfd77551a3e773e3307773c05eb7736b4377734873a76f6cca076cc245876a7dfb87695d9fd75f1aca075de31dd75c1626d75a78edb75a41e39758c677d75866d927550a86f753ab0847507e58374b61e337497ccbc749588d57488e8ec746bc2fd7442271f7437feae740d7a0d73caa16473c411ba73b6c74c73a308f4739549a773834a467383272b736d15b1735866ad734930c9734929ed73491046732a96e97305530473018e5172ee03ac72ccb6c472a9c96372769103722046f4721310e8
  | 6, 21 => 0x7eeeb0a07ecc68457ebc38c17eb6ccc77e84cf8c7e7ff5367e55baf77e559af77e53b2717e503cd57e28c44e7e27a6237e2677fd7df2ed557de5d39f7de10fa97dc334207dbf11b17dbabf257d8491777d5444ad7d43b96f7d2e93f17d08a5077cdb2ff87cd01b187cb24a8a7c40d8827c3146577bef25ff7bec81ff7be60b157bc713f77b9fee587b9568597b88d0a37b65ef607b62aada7b5e00b07b536ed77b52b9277b3da4927aedba177abd4c2a7ab767717aab7fc87a86c7ca7a57c8f17a449ca47a055bda79cac48379be123479b82e4479a4caec7984975279733792796188df791ef53278f4094b78f247ad78d23f6d78cf57d478c3f23a78b3540b
  | 6, 22 => 0x85360a3e85041d6a84ee0e8b84a84f48849e6070849a4b8b849475c884689b4d8460cc6c8456569d844ccce0842d9689842c73f284233be98416a37183b2a7ff839f9a28836a9b788367bb4c833d379582f6c94c82d5bb3282cdb60982aef7d48285088f82780280826610118241f1c98238c1de822e8d14822e04508228be0482226d64821435718209e9658200349681e8f47d81cb45c681c97ab481c4f1e181c058ef81910bb18189027981863eac81662b05814282e68129e9d5810949e480ee640880daa8bc80d5b09b80883d12807007ca8062418f803a6df88021bd15801c30038016d4177fbc08b07fb8dbeb7fa471b47f79373f7f4955427ef53c73
  | 6, 23 => 0x8c45b0ce8c1214768bec22028bdeba428bc8eb6e8bada7558bad191b8ba5cff58b97a7378b6ce4f58b4bc76f8b3b58a58b253ef28a8f7e028a81be168a6b6f978a6905b68a601c278a3e571c8a3d71348a0581f789abfc1489a513a8899b35dc899042e98950aa7489461a16891bddfe890eed418906a43588cf119a888f33c788808739887f7f85884ef1b787cfe773879975018781cbe3876a96d4875ca9ea8750160d87354de18723fc998722d04086eba3f086d5dd3886afb39086aac104868bf80f8671857a866c3e8a86580ded864ee48e862411bf8613d80e860e407585fd694b85f394c585ed19bd85ed06aa85c429f3858aeef68548e6f585448c83
  | 6, 24 => 0x92247bbe918c75b7918297eb9180cfe59176c26f916b9017914f4c979140bab6913d9de4910b3dca90e3645990e2a7729088f741907fdb5f907dc41b906a72409066e1949024f5a390211b3c8fe5eaa18fd54e438fc9c9928fc4b50e8fc0dd9c8fb5852b8f8271a78f80d9de8f7d65108f66b9268f60ed068f4f722b8f41a7ae8f2188ac8f1276ae8ee1d5338ecb46538e953daa8e57ce978e50b7088e37c4df8e31c49e8de6860f8dd0a6ef8dc89ea98d9f11598d9d64d38d7b035f8d6b85248d6442da8d620c6e8d4f8b948d3b79e58cecf0ad8ce3fa888cc0bc8c8c9f6beb8c99a7a18c923e528c88f5dc8c85df938c6d524e8c69f7a98c636b5b8c5a088c
  | 6, 25 => 0x97f4c04097d0d82697c58dfe97a9db2197981db59794f0f0978f500b977a5ef197792aeb97787c26977741ce975b82aa9740b9cc9733ae4e96c4221696a304d396a1ddba96984dc696912a52967d32db967571d19652bf709644e758963db78d95f440bf95f0666095c698aa95b5da1495b0622e9586069995710ce995496f67953c52e495347faf950e290b94f8e30594da20a294cb8fdb94b8edc194ad450a94abe45b947289029470c5199464c8609454b45d94524f9294272054941ced8793f1947393ed98e993e8ef8893e77e3593dcd77f93cf753793ba2466939b8a50939341219391693f938cd1899358e56c933b22509315213b931512f69270112b
  | 6, 26 => 0x9d6b4c529d24fef49cff30719cfa03129ce633969cc4cc079c9920f29c8e6f7c9c86abee9c781cfc9c6e691e9c5eaeb79c4af3379c40f3f49c238b4b9c0edfc59bbbfdb59bba9d069ba4fd799b9cc4a69b82ec5f9b689dbb9b380caa9b11f9da9b01f7b99b0188b99af41b9b9ac99b129aafc3469a855bec9a2d187e9a2baf939a2a1a709a23d9e69a1b1d049a0f1c9e9a015bb199fe826999ee753399ea920b99dbbf3699c9555499c57c3b99c5098299b69bed99ad8f12999bc5f59997523099791cb2996f14ab994657f7993a1ac499398b5b98fa102498e55ee998c6864798b734cb98a1ee9f98a0f47c986c242d983dc09f98087cf19807ae569806d92c
  | 6, 27 => 0xa4ed3799a49f1058a4958926a46336a2a4516c6ba4460caea434a42fa4325546a42f3762a3d74499a39c06dea398eb40a3982524a374d68fa34f9b60a32b858fa2dd65eca2c79c79a2972555a2725ba1a26b9307a26b3dd9a247849ca2468479a21fa219a218c109a1f893f0a1dbe785a1abafcba1934519a1832804a1774ae1a15b17f1a13a683ea0ea77e1a0df0dbea0b1b571a0ab1339a088ae4ba076687ca0762ea1a06fa8c1a04a79d5a044dc6da033c3df9fc20d079fba6a0b9f5fde359f2ce9259f28e7c59efb886d9eec4e769eb5f4a79ea37e0c9e94182d9e69fa499e48538f9e356f809e0494729dde7eee9dc91baf9db4d8679dae07b69d6e0d02
  | 6, 28 => 0xabb4ae26ab80d6eaab779f55ab5444ffab4f9e0fab180fadab173755ab039bcdaafeecb3aaf65823aaa7a3ebaa8e6b52aa801b99aa6dd581aa570985aa40eb9baa2f89aaa9d519e0a99f06a8a97c065ca9181401a90c6c71a8f8abf5a8cc066ba8cb6b76a8bc2441a8b9f431a8a9477ba8710d97a8689b37a8636d96a85a9093a8546fefa824ecb4a7f64099a7bd75e3a7b5e9f5a747e8f8a742c872a741fbb9a71707f8a6f6338ca6c77031a6b1b682a69bb465a6858762a67a0188a663b715a65948dca6415c09a607c027a5f37ff0a5d82961a5c1ad00a5bfc32fa5a80242a57d26b1a55c1a32a536a948a5288388a4fdf5b2a4f7f889a4f60fd3a4f56463
  | 6, 29 => 0xb20da55eb2062f75b1fb542eb1d80f94b19e3a84b1572f96b12beafeb11fd766b1170d95b10c933cb0f46d20b0d62529b0a88465b0654f3cb05fdae7b041f2a2b01e5db0b00ccc33b00894e6aff942e9afe6e96cafdee351afd3f6f9afc6009eafbf716cafb83871af9b0e38af69493eaf2f4d6baf22e0a1af0c8006aee1128aaea0371bae9a83b8ae89ce2bae830a3aade6b683ade07727adc06f2dadbacc49ada738c7ad8e0e2cad79d6c2ad621b9ead39c39cacf418f0ace1a5c9acb14152acafbc4dac9ed5f9ac9502c6ac929017ac79e181ac6f563bac68991eac546011ac501db2ac4fc4d4ac4f0ef3ac420587ac2affd5ac0d894cac04c87eabe6c69c
  | 6, 30 => 0xb80459f7b801f968b7fccd41b7f71743b7d7a7cdb7c56743b7b37259b7947743b77fc8e2b77acdf3b76c4cbdb750ab4db7148b7bb6d703beb6a7531db6a7251eb68b28b5b68a2716b6798cecb62e12d4b62d158ab621d3ddb6038b96b5eacbfeb5e940ddb5e0a977b5cc0393b5c34177b5c19bbeb5c0392db5be2e47b56d2cb2b54a2207b546b002b534c99fb52eb20db528ee6cb5123e25b510e819b4f4a7ffb4c3775ab4b5f172b4a71635b4245fe3b41d9827b4125283b3ebb166b3ac0237b3a3bb71b38b9113b368ed1db35f0164b34f5467b327d8fcb3096afcb2c1f206b291370bb27407eab265c790b2315332b22d24b5b22b98efb229a741b2298ae4
  | 6, 31 => 0xbdf35cf9bdeec6a3bde5bc69bdddd5d7bdcdd17cbdbb7ad6bda3f9c6bd9fdd28bd937b93bd76f1eebd5cfe96bd4db2e0bd4898c9bd1bcc91bd15572dbd12be8fbcef6222bc88ff73bc84e9bcbc7f39cbbc525c71bc45e7b3bc373513bc349957bc0f3ee1bc015b3fbbbaab9abb8eba4bbb6687a2bb515ab5bb3cee11bb2bb065bb2763bcbb138b2fbb0f4be3bb079a94bac51758babef6cebab5d3eebaaee176ba8c5ca6ba882358ba76312aba73a2cbba7307acba61424aba604469b9f66dc2b9b0209ab95c2cf6b9543f68b9540259b94d5030b949091db9472c65b93bdd60b9243dc8b909675ab8c95d76b8bdde7eb8ab4e9bb8459233b842927bb825c640
  | 6, 32 => 0xc4ce55efc4c9de22c4ae95d3c49a505bc46b7065c4689843c463bb14c45bfdacc4575174c41b407fc3f4ebe0c3e01cc9c3d96187c3bd291ec390c32bc361151cc35424b7c31a8648c317446dc31141eac2ed6ff7c2e7d6b7c2e4c755c2e414cfc2c8d5d0c2bcae34c2a0e794c27d7c03c2601360c24fcc49c2391df3c2361c67c1eb4647c1d40c01c1d17149c1befdd2c17b1badc16b4483c15c03b1c158fbbec146470fc142bcd8c14251ecc1321d0ec0fb7b25c0e632ffc0bed945c0bcfa91c0ba1eccc0af2236c0655000c0457b00c032ce78c0238c32c00c5675bff2eab2bf4ea8b6bee7d67dbedd284ebecd212fbec75f84be2b19d3be0d8f67bdfaee5a
  | 6, 33 => 0xcb661c78cb4aa44acafd3fb0cae85a17cae668b4cabc0fdfcaaf6726ca9e4d22ca90a340ca696c55ca3e81e7c9fb957cc9d4bd73c9793980c978839fc9678109c9459652c8f57a13c8eddae7c8e38f74c8a496bcc884996ac8510a97c84cb20fc84c0309c8470769c82d8d10c82ac810c81d1f4bc80b93abc801bcb6c7d4314dc7c8d777c7c2fe71c7c24f07c79facaac79b8671c78f5483c7856007c7807e31c73cc287c7179df1c70b6270c6fef5a6c6f51c8ac6a95877c679c8a2c6708b1bc62357e2c617539ac5ebe0f9c5e598edc5dbd9dac5d6182fc5c77319c5aba608c5ab81dfc5a4e435c59139e8c519d61ec515d8a1c50c5605c4e69716c4dcac9b
  | 6, 34 => 0xd24082d0d22b0b99d222218ed20bff21d200fb0bd1df4948d1d00c88d1cede88d1a88e10d19803bdd1874b1ad1616afdd14b3618d140e73cd11f9788d11e8340d117f265d105d8ccd0873c4ad0678a3bd02e6978d026d8cfd003814fcff0e7accfe98409cfbf3da1cfac6335cf6b3f78cf4861c2cf43ac64cf414f3cceaefabcce8f36dcce86251ace833a23ce364cb6cdff4cc3cde9e699cde5ed64cdcd9dd6cdb29ba2cdb031d7cd9a434ccd967186cd94599acd7a0b33cd74a283ccfdc12dccf2bea0ccceac43cc832b3acc564afdcc1a3a96cc0d38b2cbfed3a5cbf9ad2ccbf89a29cbec48b1cbb51049cbae2312cba2f86fcb9a756acb8e7597cb72b55e
  | 6, 35 => 0xda3f4b18d9e973d6d9e6a826d9a60cfad9a55322d9a47bd8d96d85d5d9634dd9d907ad79d8f23490d8ef585ad8ee01f3d8dec533d8cc83d4d8c66c12d89c9cb9d8886d67d875feefd86bc817d7e86b7ad7cbdf6ad7b57260d7a8444dd77cb087d73fe883d71cf6ccd71c5b74d714442ed70e77d2d708d53cd6ffa057d6b37fe3d695f8c9d68cddced68b38c9d657fed0d6496fabd6459fc2d61a1301d6044b26d5e9a46cd5c58e3bd58ab8f8d56ec044d51fe79bd508c176d493f6a3d46ca708d445a6c7d42b0bbbd3c2fa23d3c0d423d3b91c57d38f9e52d376059bd361e537d3566989d35630e1d3447537d2fcd9f8d2dbfe34d2c1bc8bd2bf663fd257e6b1
  | 6, 36 => 0xdf9a8dbddf77e544df5e705ddf4b10d1df3a5626df33bc86df1873e3df156cd4df0d13e7df0311f4def72425de94b92fde8416adde805875de69bdd9de648a05de50e36fde45aac4de0019daddfd0858ddf61fb7dde206aeddd96c5eddbbf5b8ddb970cbdda7d948dda12254dd9ef111dd9e5c00dd7b2d0ddd659304dd609488dd580b4fdd431b5cdd1129f4dcf6b9fddcf34e16dcc28f7cdcb66652dcaa6af4dc9631b7dc8c53ebdc6779cfdc5a59f9dc3f39a1dc36f978dc262cf5dbefe17ddbd100e5dba00c50db91865adb5c316bdb38ed15db2c04c2daf38db1dad9d4a3daae0332daa263dbda88728cda87ed84da7a42cdda6cedb0da6a5828da6077ac
  | 6, 37 => 0xe547f697e53ac969e50ed285e50816a7e4f32125e4e6625fe4d9d632e4d89d86e4bfd8c1e4bcec47e4a836c6e4a7b07fe49f5f4ae4676f24e451d407e4512540e44dddd1e43126cfe4268446e41d6f68e3ff6698e3f538ece3bd8d4be3bbd007e3b9ac70e3872005e378e869e3768a6fe3583f9ee3547d98e350ffaae31936b4e2e3428de2dc928ee2ce58e1e2cbfd3de24d6e5be23c26e4e232c5bde22c0f43e219982ae2096094e1cdddaae1a005b5e19f4768e17ba65be14aafe8e1245cb3e0d6ba69e0cd46cbe0b33483e0a94fffe05d6265e0372855e03265abe0263a8de023ea48e01856ebe0061074dfe458f1dfb6ecb8dfabe95bdfa978dbdfa4ddba
  | 6, 38 => 0xed32b949ed2f1047ed2cb14bed244fe4ed074061ed05a5feecdc40cbec8ce404ec7dffafec757d9cec6f29b7ec3df23aec04d177ec01d9d0ebe176deebd3defbeb9cda82eb95315ceb7cbe1ceb49ddeeeb1ec9c1eaf5012feada54a8ea349a6aea330ae5ea2a3b04ea046249ea033595e9f2326de9d5b4c2e9adba96e99f7449e963601fe961049de95836c5e9507332e9086b23e8b98813e8694987e8643e70e8488e9ce8471437e833aaf5e8221877e802edd4e7cfc653e7b808aae759bf56e747287ee71a7657e6d65ddbe68ca85fe68c3a13e67a8a62e668d9b2e65d8c6ee618eaa8e6184c1fe605a310e60559b9e5c0ce6de5bd2872e5b21d2ce54a0022
  | 6, 39 => 0xf3826649f37776f4f3674cb0f34387adf3384670f32e75c3f31fdef8f3109ea5f2dc633ef278770ef2703048f2466d2df245eaa3f2324098f226b013f21bc93ef219b9d0f1ec90b2f1d016b2f1c204ebf1bfa95ef1b3e546f1a78cd5f186d658f110e586f0f5ffbbf0e8be78f0ced431f0c94e97f0c9430ef0c53b93f0c00cf1f0a898d9f08cbb5af082a9eff06c5553f02ff0abf026d3f2f0097a86f0021469f0000abaef919c3bef89a5f9ef3db86bef3c1146ef377209ef30d122ef1ed49ceef6e504eebf901dee9c3f7bee807901ee5e0d00ee59a600ee47f7ecedf62806edf55daaede0602beddb106dedca0943edc4b2a9edc0f2d5ed4b5747ed3de99f
  | 6, 40 => 0xf94cf5e0f91ed580f9073292f8ebc5acf8d72bb3f8d0bd96f8cd21fcf8bd220ef8b0fd0bf8abdb29f886e99df87582bdf85037eff84d177af8108fc6f7e97678f7b16230f79af572f780f2bff76a0149f7385a68f7183331f6ff8ae6f6f23b17f6eede86f6df26f9f6cfe45ef6bd788ef6afe9bdf69659d8f68e90f1f673c71ff65ca6dcf621bfc9f61dfde9f6181e4af60319caf5f59ab8f5d91d5df5d4d65bf5cf76c8f5cb8ad9f5c61165f5b128b5f59585d0f583ee4df57b0616f57975bbf55cc843f5448031f539b5d8f4fc4eb3f4f40e48f476134cf4696c02f4695130f4568bc6f4198a86f4130e7df3fd1635f3f051ecf3e49132f3c1e405f3acc230
  | 6, 41 => 0xfff81dc6ffec6d01ffbfb5b6ffbc1573ffb9bac1ffb673b6ff8b4e1cff84b599ff72f1feff686631ff5ef09afe8fab6afe81e956fe7dbbe7fe68bd64fe257147fe0ab8befe092dbcfdf573d0fdf4a2a0fdd1f31bfdb85c04fd9d499cfd9370cffd8c9e08fd5b2944fd2117e7fd0c7886fcd8e06afccdb276fcc0f4ebfcb23140fca9bdc6fc59bd5cfc52335bfc40bf29fbc5f980fbbbd6f9fb63350afb51e3cbfb4baea2fb3b3221fb1f1f4ffb0d4e98faff4711fadd65eafaca1af5fac865bdfaa4fd0dfa9ea4dcfa967efcfa559ad7fa508673fa4e8907f9d8aa1af9c786ddf9874dc4f9872fb9f9671ea5
  | 7, 0 => 0x613f48205eae67805d2cb9505b929c405b329cf05ab6a77058c8cb8057b19b90573298d05717a68056af0ba055b94ea0558271f05472d54053880890532d2370524aa2c04ddb57304b855d0046cf47e04546ee3043c1e4f04297839041a073f0414a8770402104d03e0e67c03b1e82a039a82b7037feef9035c19690331cac602fadec602e07cbb02c3490602975820028e4848024afa51023e56a5021dfac8020a349501f9a20601eda1a001dfe0b301be086c01b6409301b60d1501b3c5c501b1c9c7019520ef018e690b0157a1b4012c88370129179e01271ba701189fc60118105d00fd20bf00cb0f8c0095b9cd0074f4b8001c45a1001528ba00112122
  | 7, 1 => 0xc2d1daa0c10da480c0600430bcd61570bb78c380bac83940b9ab8220b98289c0b7a8be00b7770420b732acf0b236e970b1cb3f40b0d46330af505e80abbeaee0a75aa570a61674a0a5db90d0a49c2db0a3a77c00a3643350a2dbd5b0a200d4a09f7460b09dbbd93098a34cd0971ca1b09646595094b711c094379f30918ed4008eb11d108c04d1d08bd92c00889983b0882600e0873b6000828fed7080df7c008028ac807e56cd407c8d1c207c6446507a092090798ef0d078c5152076b995b075f54fb073f3580073e6337070b6e2707076cc706def34706d133fa06a947f10694c235068d4b130682030e0648b01b06487f4b0644efc80626d8910620bd3c
  | 7, 2 => 0x133bd6551332ca0112e220cf12dc1a0212d8a28412c2494212a6e147128628ed127d3d8e126f0f31124c5a831218d9d31194d57e118950971185825a1182c6e9115a8b5e1158bc8d113fcc38112ec5f510d730f710a93701109aa943109959ad1098793310873aff103ed0ef103915950fd4c59b0fcf05c80fbcbf4c0fa21c940fa1b6220f42a8300eeac9300ed51c0e0ed4fd100ed4b88e0eb2285f0ea73b9b0e86711a0e58868a0e5684bd0e4dee2b0e2361c90e0b84730dfa82c30dcca99c0db6ae630da65d710d8687440d5babb30d37803a0d2f75e70d16ec7b0d15cadd0cfdf2310ceaf2070cd494d50cd3e9650cc081a50c7d955a0c4eb6810c2ff16d
  | 7, 3 => 0x194a9f68193d834c1935b498192f3fd61929eff619213aaf18f5929718ac6e2518917f94188076d6186f694b185fff8e184e84e31843d43e182077a417e67a9117c0c8c917bee38a17bd685317bc20f017a485a017a4215b1779933a176707ad175242cc1747ce40173ca74e1702826616eb050816dd883b16c4ecbb1682538b167ebc1d165a0db71641bfc2163d5ab7162b9688160e528215e78dfc15e542c115e3d4b915dc7c8415c53b8515befc2915b46e78159e41e51599514b1585bdc915653d6815522f7014fd2cec14c1c479149a4ea1147387c81441040d142e49d6142d93f51425a5261419704e140984d713e8349113e34d8013c54b9e13602ce5
  | 7, 4 => 0x1f5952f51f2f304f1f14f7561ecad99b1ebc9cbe1eb906901ea9cc221e85d81f1e69adb71e68ac181e1e65f71e0c97d61e0058df1df5c4f81df400891ddc6ac51dc7c5df1dbf2e791daa88951da1c6791d2535041d134ea11d0d370f1d07736e1cf2262b1cd5a4881ca1fc5c1c9476741c8c110f1c6686f61c5e2e211c3b866a1c2449351c02e4e51bf4b44a1bd4957b1bd07d241bc135ad1ba9074c1b8240731b7ca3d31b77905d1b5aa7ce1b5236211b47721f1b2d8a431b171bf21ae8bcff1ae4f2fc1aa0a2381aa077081a8dde0a1a67ed6b1a528cec1a0fd8341a0a201f19f1274919e4b47719bb868819b6949619a1af6819729319196f673619610523
  | 7, 5 => 0x26c65b7f26bbad502660d57026099ed525d1e1fb25cd4ba525c7bf3b25a172b7257200952565128125271dcb24f9785724d9883a24cde72424b2020a245dbecd2430e1732422aaa323efb98523bbf78a2399309c23941853238718c22370f448232fdfb72305e8be2304dae022f2103122eebb1f22e34e2622a39c5a228b5c7e2254b62c225227cd22471aec223fc74c21f775aa21da66e821c1edf72199873d21914e6a218a6456218911772185dc372176a61621701c68216592fb2161cccc214b5c5a213337222132c46a212d177a212bd5322125b1672118d8ca20fb4f1320f8ee5d20b29e9920814bc42070a08e202d96912016bee320044b421f72fc45
  | 7, 6 => 0x2dd5e4112dca65fb2dc41def2db8ca292da924992d8a2b0a2d8369372d8331192d48cd4d2d0b08af2d01668e2cf45da32ceadb072cbfb75d2ca863242ca409f32c9e42b02c60eef42c42ba8e2c35d6762c12ac102be357312bdb9d0b2bc1eafa2bb7e6892b93415e2b3f9a1e2b3e9fc02b32a9b92b3208062b1126e02af9cdca2ae3339f2acab0352ac299d12aa8dd792aa75ad22a9f6c082a7f6c962a3e98622a20277c2a14a16929c9cb4929a817bc2985d62d2955d397293780c02920d6ee28d0b9a828c5433128b87c17289b7f93289b69732898a3ce2885da4d28708577286f8452281e7a94280835bf27f2fc1927872db92749cc47273c4f3c271a44ec
  | 7, 7 => 0x3457b942344173433434cfff342f5495342a1c9d340ec53533f8bf9833b2c29e33a94d0933725b2e337098c03357f35b33513a603344a17a333fecef331102a832d4864e329a94e1327cd224327951d13276ea7c326f28423260b7ac323772c0320debac320915d731da1a7e31af429a3157be82315708a13153dc703146060b311656bb3111a93d3107b4c630e9f20930e8222930d3ff1530cc7bd630c0ac5130ae8891309c69e3304dfaaf303247ff302f8f99302a880b2ff39f242fea18ad2fd928b82fb4080e2fa75c792fa0d4092f7e31ac2f2d333f2f14219e2ee9e7722ee6a1a12ed106232e956ce12e8fe2ee2e4f101d2e2d36d72e1f778a2e11824d
  | 7, 8 => 0x3d35d18c3c7bdb083c4e2a8a3c4bfbb63c4b2c0a3c43a1fe3c3d1c933bbb8b303b9f59253b6fd6b23b6671ed3b5b1ba63b5567003b22fa393b158b593b1437703aa0418d3a76391a3a57ddc13a1fbb5339df800d39ae918a39ad638a3977cb6c39626ac1393fefff391f6c3e3906ae8c38fe1c8a38f9f1d038de45a838c12eb938bdfb45389e87ac3870f71f3865c14c3843e30a382d8f7737f6dad437e2065137cf64fc37410a95374100aa37295893372231663705812c36eda4e23661bf2536607174365668ad35d7765e35c4726635ac22d8358231293580f21e3578c84e3574f6883572de9c3570fd18356eea173545db6c34d143a234b7dd4434678be9
  | 7, 9 => 0x44efaef644b0da5c4488eff644637b7c4458db1144462812443def3f442e533a442d00d1442c5ec6441ced8e43ff470e43ce667f43b8204c43a70ae5437e9152436627984348b686432ead394308932642f9159c42e11d4e42cae76342b870d04266f78e4258c7cf42531171424c63d0424b72b2423d3c4e4222f01b4222ed03421dd01a41d3439141c52d284197cdb14195ebea418491fc4183d82441015db440e6327b40bd4a35408b7b4f40890b9a407b21bb404a4d193f8af9463f5b35893f2e40243f02c1643ef2c9303eecfcd43ee021603eb167ca3e9204e53e652fc33e5e03e83e2c0b383e2424c43e1439d73d967a183d71fd593d6f2a1f3d4d4546
  | 7, 10 => 0x4c6a53a54c45f4264c3bfec74c2c62d34c1de4d44c02746c4bfbeabe4bddeb9a4b9c124d4b550f714b4480574b36c4a04b2f84ac4b2460544b0cff514af763d34abb17904aacdde34aac3dc34a4d04654a0a94454a07ce4749f66d1c49d9a00e49c0afc649bfa4aa49a0cb71497e8ab7497a280d496f2afd495a2b5d492fd248490d764548efca7f48e1bced48d7a41148acad09486b9cc54860daab485e935b483be7674830af334828eedb48026f4a47f6dbed47c2ddf34798a982478cd288477912bf4712418846f5e80846f3f1d646d035c9468dba0f4646852c45de9edc459a7aba45836883457fa756457ce1024569831b4561370c4559b20f44f3bbc1
  | 7, 11 => 0x53e05ed2539ce4735394c2fe5380e1fd536d4d26532862f053272c7c52e9b53252b8d9aa528cf084524b30b652368d01521c231652131f6c52084b2c51e30d9e51e1ba9751da19ef51d54e5151a88ed9515c0b9651420db6513f899f50beb75f50af841c508168075067d0f35055c56e5048a4f05047ce8950259939500480924ffb3acc4f71cb9d4f6fc6d44f3f67de4f3760584f2d2da44f25ad804ee29ddf4ebdb7684eb4e2dd4eabf50f4e9faf814e64a8444e491bfe4e3c11704e0277744e0116c54df76faa4df6d1214dbdc7b54d90a22e4d6207e44d58743b4d5415874d2885244d1a63024d194e6b4ced57874ce69ba94cd4e6414cd1a6274c7de44c
  | 7, 12 => 0x5b5840ee5b3ade7c5aef23a75aca5d735a79a54a5a5fdbb45a4eb54a5a3cffa55a24f22f5a10c59a59daa5c759cb15b459ae9bb4595c2f3c595af484594545ac58fc5c9c58c7437a58a7d39958a7c81058a0143c58871ddb58821b8f586b405c58582e745845bc7558304ff0580558f457e0996b57c49bfc57b5aac6579b3a0757682afb5733b158571a964856fd599e56f9e7fa56d56a0656cd3b8556ac9100569e151f567e3b71567c9fe4564db9505646190356382b025638135156337c8455fd98a955a65c305529dc4955204f805511610f550d954954e78c6954ba8c815478803b5454029e544faa1e544daeb95431b23f542a9fec54226a7653f6003c
  | 7, 13 => 0x632a33a462ddcc1362bc2e5c62addd5b62a89ff7627d29de62673e91622d0e0962088a6161b72f1c61afc2fd615159d7611a8c8f60fd5a8260e5b794609ba710608f820d60656e9f603207d2602ebcf16018ea4360173b076006e8ec5ff909065fcd68955fc7fb7a5fae7b465f8387e25f829c165f7c63145f63a4c65f4dc09b5f48864b5f16df6a5f13a1b05f0b51575ed0c0195e74deda5e6d15f35e6399fe5e4f04e65e351b5f5e06b7485dfc82eb5de5946e5de4de8d5db7a25f5dadfbca5da496675d42352f5d2de73a5d0c7e285cee1daa5ce26e4a5cdc1a655cd2934a5cb46df25c47f1045c3510c85bd0ba145ba069075b96d7675b8b47325b60eb4b
  | 7, 14 => 0x6ae415186accd4e26ac0491a6abb67e86a96fa166a3a5f1d6a38ec4f6a03c48169f45ddb69de091c69cae70769aad3396997250c69904ec9698f8f77690b0d39690950a268ff83c268e6746468ac7dcd689e793d688509b6687dc0eb6822486e67d6a2c867d19928679e3ab8679a9a756767de4a673d759c67100ca667063f2967034a8666fc6b3166d93cd666856f956680be2a66606e58665c40e9664278a86603f64965f27bf665e93dc065df9c0165b5e2c86596e106658d9553657bce9e657665f0656b230a655c4e5a6539ae4665156ff3650bc90d64eec08d64c74ab564b7656c649f79ed649434126487385b6438425e6430b85d63bf95e3639a5bfb
  | 7, 15 => 0x70cd5ae470be61217093dfdc707dcbb86fe3443a6fd9346f6fc2e55f6f9d17036f93c2616f508a4a6f43ea976f3ffe686f2f67706f2eb18f6f16a3506efc04706ee69dbb6ee55b736ec5b38a6e9fdaee6e991aae6e7696f56e74d7686e73d1506e2c414c6e25ed676e07b1dc6dc766ec6da035b16d8dd8eb6d7680876d72199c6d60d6bf6d4f0de56d4297ae6d1b550a6d0134a16cee2f236ce7cd876ce2ddcd6cd6229c6ccddb9f6cc833996caeacc46c92cd776c6b07056c5e9d666c4a4ff06c383a706c3019736c1cce2b6bad69396b9b9cb66b78b4ba6b77d9276b58ac7e6b3c1e276b298e046b21f2666b21c4956afd64966af0fd6a6af00c856ae8dddb
  | 7, 16 => 0x77cbd182778a701c7772dcd177540ede7732ec0477323623771e382076f50f9276c34fab76bdf766769dcb33769bd9d3768d3e1e7685a3e87660a109765f42f5762971fb75e3912575dfd17575d46c357594b5087590c5d1755f4484755de2967550a86f7526b52174de29b674d9cfda74d6685b74c4f4bc74a68d1f748985367480d247747c9626746f8f6a7446e1237424f4bd7419a07b73b11193739f2b3973964a89738b1b167336ca98732cb95172bc21e472ba3b11725c5d4b724ad6d2722468327218c06d72110115720445f571faf0d171f2bb8171e9119171bdbdbd717d774a7162bd457152b6dd712d462271162a3370e551cc70ddc82b70cf873f
  | 7, 17 => 0x8130b34b8128f3f381227ad1811a9ba180fcaa6180ef51e580d5b09b80d3e7548084d4d28080ab1d806c43f7803070bd7fca39d47f89bf0c7f33d89d7eed37017ee6282e7eb309097e04ecbd7de5e2f37ddb6c327dcaf3347d945c937d87da7a7d87996f7d80ec7b7d495f677d0c8cbb7ce0aeae7ca36db37c9f7e7c7c85f1297c2395e47ba3efb57b50240a7b28e4477b07922d7abfb8147aade3e47a9784567a8d2c777a8cb28a7a6bf5b27a42a7ca7a32e6c47a0f51367a0be2f679fd2fbd79fc07f679ef6f1079ee01c979716f92795f7c1378f708f978c5303a788c2ff5786b96e1786122b2785978f0784d1d8878325ab8781c91ee780580e577d9cbd5
  | 7, 18 => 0x8bf16b828bd6858c8b5cebb78b55b5f88b347bb28b33bd8c8b2560cb8b253ef28b04dcb88af60acf8ac1d3288aae30e98aa94f158a8f139d8a7535398a0f033c89ff974889c128fc895dfe568952d79489461a1689148cd388d9841188d4431e88a614e58856635b8826a034881a7216878389bf8778f3be874f8de986eba3f0862ef2218618a37a85fefde185c3ca7585b6fcdc85ae8a63858aeef685287b058428a1a9841b456684155847840d1f748402b18283e736f983b31a7d83a64b198394a9d4835717dc8352a48683461925833e3f82833dfebc83324e8f8311930b82b2a860828ac9e3827719248218353982062188819b6b3581704eb88147aab0
  | 7, 19 => 0x96984dc6965c9589961833bc95c31af8959ee8589575de8b94b701b294acc9529493f2d89441b180943b6fc493da0a2093c41c0193c2201a93aa486f938b73e2935db3d79350940a934ff48a93247f639319080c92f9ae4292e53e3792d7306992acd3a992646ea3925ebea2925aa1b392427637923924e7922e7e0291ffdd07919fd4c391883bb09180cfe5916040ff915985fb9132cadd91248d7d911bcb6190f916c990cd29dd908d554b90880b659064f7c39061903f903e54b58ff96af68f7bf8f38f78159e8f6677d38f577a9f8f533e868f4ddcde8f1133548edf64cb8e902fad8e4cd0dd8df20f908db99b488d235a548c7cbb378c491a168c47be8c
  | 7, 20 => 0xa13530fba10bf6fba0f982e0a0cfbfc5a0ca5129a0931ab6a0855b69a06b9fcba057b4f4a036a92fa0230024a022680ca01eb4169f8acf509f67cab99f6457389f31eb719f0c24059e7b41be9e71a95d9e50f76a9e469a269e36b0469ddb005a9d7453f39d42a3f39d185a189ce2885c9caed7489c69df519c238b4b9c13384c9bd8f2ff9bd4a9df9bab3d6d9b4940439b4797689aee4c899ae8c2cb9ab3647a9a4815a89a2d187e99fe826999c5d28899bb987e996bf053993f42359937be1a990ffb6b990e95b298f5fe4c98f04ae198a41970989a6e7d9874b75a9859555f9851bf22981060a698050c1c97fd6b5a976c891397554c44971329b996fce5c6
  | 7, 21 => 0xaa687f22aa452991a9f95003a9f47719a9ce7a41a97b8d3ea97834fda96fccbea95eacf0a9536d8da93ed75fa927f774a8de51cca8d0e661a8aba12ba888922ba8757e8da8612d33a8579795a7fb6463a7de7870a7db6d6fa7da4189a7d98ba8a7ca4bdba7b88849a74520ada73eccc8a72b3a68a6d71b65a6d0c780a6bea662a699bdbfa697cd48a6768364a674a914a66aaf8fa65cb2a4a640a41ca59d7b87a5571864a54714f0a4d35194a4b67bf0a497a2f7a4626ff5a4484375a4234630a406231da3bd8ff3a3b74bbea33be304a3243251a304b735a2ed7ad8a241a4fda23a6990a20eb4aaa1c22db6a1b92082a1b60c82a1774ae1a16c4df4a1631c33
  | 7, 22 => 0xb3c24a54b3842a74b341a868b2ca6448b2a359d7b28f99edb273a45bb26a3914b2466a4cb2062f75b1f7fbadb1f1e989b1d56b86b1a56a59b1918fb0b165fce9b158ad0fb147ecf5b146b474b104e2a9b0c74a2eb0c4a235b0a715c0b08e7f29b03b1c5fafe3c35bafdef203afb5dacfafa1a303af3327ccaf0ca708aee53130aea402e0aea0371bae8e3c58ae603738ae49084eae3a7babadf95653adf473f8adcd7a96adb1d04aada685f3ad8a2fb5ad81abe0acf4fbe3acd98761acb391a9ac65d10fac2b3fc8ac08d977ac037a7babe68b3cabcda978ab9b1d0dab7128a0ab1e80a3aadb85f3aad1b77aaaadf602aa939139aa8c5816aa8c424caa82d705
  | 7, 23 => 0xc0a94172c0a7fd53c07672c3c0679e96c060915ac02871dec00177a0bffab8febfccba17bf487896befb92b4beb63350beb104f9be766b2cbe381453be018357bd86fd7bbd603f2ebd4db2e0bd3004cebc6eeb65bb9d9bdcbb68a802bb5f66ffbb35131dbb07f5a8ba9d244bba506113ba35e8acb9b21282b980271eb978f1bfb9720104b94d5030b91232bfb8e55231b8db78a7b7f96484b7dfde9cb7d97460b7b868c4b7946702b7901f62b758a4ccb749d50ab714a43db6c4937ab6b0f2bcb68b64efb63e8ff7b62da85bb5ff4747b5c53d77b5b461f1b59cf503b5446de3b4fddd0cb4b27f72b4abb72fb4a0e10cb49e1f0cb426fbacb4265a72b403b48e
  | 7, 24 => 0xcd52d7cdcd4803e3cd43454dcd3ae17acd359d45cca6b5f8cc86101fcc6e980bcc414862cc361bb4cc30f993cc23d947cc09b9d6cbeb9a2fcbd96de4cb9588cfcb7d4e04cb7c3922cb72b55ecaea07e8cabe2c2bcab3a461ca9e1978ca4f6eeec9f3d846c9e8e892c9e39e8ac9a3c0f6c98e47ffc8fbec6bc8d4af34c8c9026fc89e0ee1c89b236cc7e4a5b2c7db80e1c7cacb6dc72fa268c72aa49bc722d832c70b6270c6b58dfdc654fc98c629c73fc5aeb032c597fd4dc5945edcc58eebc9c53514efc524134fc5155f83c4cca2acc4bdbacec4b98e87c46e9559c3773212c2f424b2c1fec366c1ec4198c17b1badc158b17ac14fe1d7c1489010c1009540
  | 7, 25 => 0xdaff8241dac984fcda551605d9eeaddbd9c9159dd95402cdd93f20b5d8ed43cdd8db4af6d8bf10e2d8ae855fd841a5abd8316a54d7eea344d7db0a89d7d7b214d7c698f7d7bc4e93d74112a8d71460e3d694b81ed62f1ccbd6297b22d5fe0fffd5c2bc22d59f3e98d53d1000d529c7e5d5095348d4f8f7c4d44455f0d43a869fd41e742ed40b3b56d3ff0dd7d3eac63ed3d361e4d36c2b26d3571d07d2bf663fd26871abd257e8b9d24ac501d1ecf0c1d1cce4d6d16ca0bed15fd15ad0b1121bd02c955ccff609b7cfb83305cf5420d8cf4861c2cf2e0516cf1a6defceea398ccedbc5c7ce984141ce421913ce2e5755ce07748ecdc8ba32cdabd9a2cd5be537
  | 7, 26 => 0xea074306e9f2ba73e9a9cac8e9a376e3e97418c2e967877be964c3aee9332e82e88fb518e818f2fae7e76face6e489dbe6cd35a2e6aaed47e69551c9e6343ff9e6341ff9e62b425de6074950e604fcffe5c458a1e59d96b3e569a9b1e5631679e550b788e50d18f3e4aea01ae37e735ae3654a9ee31c2994e29557f5e28a04cae23e319be1631c54e11dbcf0e0d28e4de0d12814e0b0c46fe010dfbae006dd15dfd0a4c9dfd03c39dfc9a0afdfb96348df85cadedf4022ffdf1cb809df130c3cded551a2de7c1a2dddf3689fddd031a2dd9fe76fdd8796e4dd8613dddd82a33bdd29ad5edd193586dc20ac21dbebff0fdb818df6db61cf48db3c2e92db27b5cb
  | 7, 27 => 0xf583ee4df54a0a26f542c7dcf4cb75aff4aa28c7f4a423e9f49f418ef4782ca3f46868f0f43de821f42435d0f40241faf3caa704f3bd3f44f3a77070f38454f7f32a4c71f327b174f303c3f4f22f00b6f21cdc1ef21bf636f1e406f9f13d352bf0ce4995f082a9eff05e0487f02d76b9efae6c75ef2e9b0fef13d2e3ef015542eef16e8beeca28f2eeb4623aee894606ee714376ee6e3eedee49cd9eee2d6990ee2584b0edf34286edecc577eddbee4ded6973f8ed231185ed148f40ece2a26cecc5cb2aec979766ec72facaec4d7258ebf52873ebce8eb4eb95315ceb7e1f2aeb5ebe5beb4cacadeb49207aeb3245e6ead54e4eeab44034eaac3b0bea58f805
  | 7, 28 => 0xffbfb5b6ff86098aff66140eff58e3f3ff57afedff570128ff1f3eceff123350fe8189d5fe6faf54fe236c5afd7d605bfcecae0dfcb0afc1fcaa14ddfc9bedc6fc8bca0cfc510e04fc434d62fc30d494fbf9846dfbcc1debfbc7748afbc60337fbadfa39fb71c623fb6b568bfaf397f8faca1af5fa7e8a7cfa4e962df9554771f92dd199f924973af91f3fb8f903b61cf8677c43f85e6061f85c491df848f742f8456696f80e7ab0f8037aa5f7c46fa3f7a84e94f79f629ef7940a2df78e5ee4f760f6a9f6f90370f6f0fbb0f6c05a35f6a9cb55f6689561f61649e1f5c50b11
  | 8, 0 => 0x14c25be714445611141f8fdd13b478a2133606d912fd05a512c7ac7e12b5374512a036a6128177ed126f593f126ac74e11f546a6116093e1111d5c611106cdc710dfc44d10bcd6ce10af5719108a262d0f970d4b0f88aeee0f52f7e70ed133ec0e532e160db3a33c0d359d660d2e3d660cf6d6570ce9f5680cd29d6b0cc27f900c9500f20c041eab0b8bbf6b0b203b970b15b6280af1fed60ae68dfb0a9f6c0309efeca509d69a7109aaf7d8088c92c208719fb808012779076954520766c93f0499b2c10426a5410402104d03e572760346c6ec0327c54502f5fddb02c7e1c6020fff7e01c0cf2f019bcd0d0193adbd0185e19d011dc73700f26ece002f4827
  | 8, 1 => 0x2dbb214e2d7c3bfb2d6782ad2c9d909e2b3933972ad2a9b42a82788c2a136a14292e66d928f2496d28a5bcb4281ae5f427d93e0027a4a97827928aca26c74c0626b6092925e0085925029ba324f1d90e24c4815c249d63ef24915091244d7067241a19e723fc0e4423d4986c23937e852373bfe1220a9a9b22057900214b2741212bd53220bd10b42085ba6f1fd5f0941fbe639e1f96edc61f505e561f47ae601f28e87e1eb180c41e21c84f1da3c2791da0f8bb1d42c60e1d22f2e51d0c61251c7f660e1c3bd1d81c1a73291c1160c61b54b30e1ad3e37a1a52295d19edd2a919e4b4771983ef5b17c2485d17802805175be9b2168319a4167ebc1d155b0707
  | 8, 2 => 0x46ce968746cd9c50465f78f845d1eda1458b6160455fb1d04541e848452bb7f644aae86243cc419643cb072843a4cbbe42de074342a809fe424b4c7341cd32dd412582f0411da5b740b9cff8408d44063f9ad3953e0da1cd3e0800243da3a9703da141243d9f9c853d88f5423d41059b3d0bb5b13d084ce73ce7d84a3c8ae61d3c79d3023bcc4b8e3b6b92a33a9cdd1a392a1219380b1a5e376a4f6936209e1535db2393352b3a5934f9221f34bd92e334bca48e33e83ed833e1e4f433ac494933740dd13361156033513a60327c9e7a3265f7993263f9b831b30d7c3116eaad30a6803d307f0a652ff1212a2fdad6522f21b87a2ee9e7722ee5f83b2ea7d59d
  | 8, 3 => 0x6013f4555fecffb25f6ce3e65ebd6c475eac4ace5e471a635dece3b65c6c86d75b17602059bf3e1358bcfd2358652e3d56cff38d564fc878564cc3ef562852a05619d07f560409b255fdc57d55da718055b00d5b552f3dc75400b90d53fc1e2653ebb6ee53e9ff7853d9433553ad13b65390ad19537f76e6533d435d532b31af5310cae852c6dafb5287772752652dd552377d0751f0701b51529dc45111b38450c1bb7d509f8ca3506e3a1a505960924fc5f4ae4ef5be6c4dcff4e94dabcdca4d2f3c8a4c8d80f44c50a0f34be20cd84bba97004b43cfa04a1cb69d4a0c99e049e5240849dfd61948a30f4847e5621747aec13b47732a214749554c4716cec6
  | 8, 4 => 0x824f20f68077f719805efbd8804dee4d7f82a65d7f1e4fa97eed2fb77dd7bdf57dd6920f7dcefbd27dc3c7c37db0481d7d57e2b57d55c27b7c3a52057c1b05047b9abeb87ab727867a98c065779b444e76374ac77584e273752fd481749f06a7747725a773793d24724ff73c712a2db97082196870227bd6700149d46f36b6b86ebd78496e85fdac6d97aec66d686cfc6c96dad26c8deaf36c66751b6bf88c416bbf6b7e6b3d020a6a314b076999900369904ec96952e2d9694eed63690b8184690b0d3968b3dea467e36ec2679e3ab86722ad00664a2e4d6608c413655be55d64ede01563d8096f62a89ff7621b7fc5615096cd6131850560f5b642603fd012
  | 8, 5 => 0xa7697e48a70cc526a6ea9da8a6bea662a643b4c5a5ef21d7a549f6c7a4c92733a42a80b8a3dc3944a04f7c21a039bc45a022680c9e34edaf9dc6e8679c26fc249c08a19f9bed4a379bea8a5f9ba44aeb9b87d20b9b237b579b0132a19a8d182a999e3acc98e639c898c8770b97b7adba979476b8967edfc8966e67f0960bbbd995f9626494ffe11f94dbd1b494213f9093a06ffc92a935379244de8391869cbe917f8e97913e368f909701198f9730f68ef8c9ee8d4f66ca8cb80d3c8ca877188c90870c8c53b6888c27a7848b9a7c8c8b659dc48b3625d88ac1d3288911bc2488c3fb8588a3b6dc84d0ab2d84135e958402ce3783b31a7d836cb1a683490ab0
  | 8, 6 => 0xe3a3bb46e27df1c3e2760958e1edd638e03fa7b4e010dfbade9c7c68de7c5035ddf5fcc6ddce86eeddb2f137dd1129f4dc851221dc5b1b28dab6ff36d9e2caf7d7c1c93cd6a4388cd529c7e5d4c65289d4b4a79ed48d31c6d175aa0ecf54f589cee4c42bcedaf033ceb7c1d8ce63f497cccd458fcca5cfb7ca8c625dc98e47ffc8f91191c77d5d96c6579413c613a061c5547d17c52d073fc4cca2acc492f2f4c2157f87c09467eac060a091bfa320febf942fc8be2c3e52bc41653bbb5f66ffb9c192a0b8db3bf4b750509fb6b375dab5e0fc76b536f93db19f34c8b19e29acb158ad0fb0b62913afabcd08ad48081daba7945fa92e1f67a906a98fa7e190d1
  | 8, 7 => 0xff33d146fc453af5fba0a51cfb3c38d9fb1f7172f8437cc5f303e5cdf303c3f4f26d989ff1de1c4af05ab396eeca28f2ed6973f8ed070007ebf3dd49ebeba476ebe13684ebc5bbfbeb1c83bee9f6ba3be7125d9fe6918e0b
  | 9, 0 => 0xc68acfd09437159c8ff96af68f8b65ae8302b3d669904ec95d017f515a785beb4e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f26bd9f66242a74e0196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80814402000014c404804000902c829840018c525013000000c0b2026000040406028c00000000000005000000010110300000809924020000000404424000d28880980000985110130000000a22024020026544404c000000000000040019440406300000b00b2006100061101028c0000a202c809800018453501300eca002a024810000000000001c000002c8090080000404c5203000000000000a0000000000010000018a80901800004040e201000008080c403c85354440500000000006088100000000c1106
  | 1 => 0x328809886000040016404c20000d298809800000a038123080029aa22026000016015048c2000c2202071807650c0590d40c002024280c600000000000002c00c229280980001804140a308002026a10a6000063101018c000000000000030000052501201ec9000b102810000014d40480400c429a809800011800812308ec1820b1808100063109048c20000020262100801012140e3000028aa22026000003816404c00000502c809800019440485300003188081c6000016416404c00004ca000718400000404c5201
  | 2 => 0xc0702461081614c830102000a4a90809800014d531013000032803024610004000e048c20006c82c80980001010280e300001328000c6100000101038800000012a80900f64c4058c540c00000a2a02402000014840480000050a8091840000051101200002000b20a6100040485210c03b28202c82a0600101324c8300002020301c6000052144404c00000d12a801840009905901300000aa4aa006100036081048c20000101c09184000000000000d00000a420240200614c8048c200000298809000018843412308
  | 3 => 0xaa80a006100040495310c0000ca202051800011915012308003008a81c6100003854048c20004282c809800018440406300003288081c600006150c048c20004c02c80980000c13001230800200030246100032501320c00006aa02031808010135006300003188081460000404d5018c00000000000004801013540630100132a020a6100060105048c218ac4a188220600101314c43000000064a024020040454038c0400a2a1a8618400059400123080000062a024020042016424c23b08282c822060000005901200
  | 4 => 0x326a0146100006855400c2000a62888098000000404062000000000000002000000a404804002a01c0918400194404c930000190a22026000065501320c00004202c80980000594000e308002980b2026000026016400c200000000000010000205905308002800b20a6100040054048c200042a8880980001802540e30800292a2202601d930016305020000702c82984001012140a300002900b2026000036015048c20006402c809800010002812308000b00b2026000020480048c20000c9a8091840018042412308
  | 5 => 0x3108081c600001500a048c2000809900718000000000c5103002180b21a6100036095400c20004aa02801840011805412308000042a02461000620d5008c200062a0262180000020281230800000032024020016500028c20008c02c8018400194414023080030aa421a6100040014048c2000c21aa09184001804140e30800202a201c60200324c8048c20006c02c809800000a059053080000026a024060026500048c20000100c0918400180434123080030a840246100015002048c2000002026410000194404c5300
  | 6 => 0xb26a0246180000016414820006098005184001013140a300000006a00c4000036548404c00006098003184000594500e30c00000030244100061501028c00000018a62100000954040e300000008a00441000000164348200086a18031860000021484200000008098a4000000101214800000000080880801183140e30c0028a409906100000101028800000028a80900000d535002308001aa8080c6000036144404c0000c212a09184000854048430000000809084000062101018c000003014091840010132006300
  | 7 => 0x142020000101214804000301409186000c53101230c001320a01c6100040494038c00008aa280318600000000c410100034a4a186180040494018c00000010a091040000000006101000000001c202000180e048c3000808a805180000c93200630800102a010a610000000001840000c099060184000551501230c000006a10a4000000101310800000002807104000554040e30000000a6a0240000404d5210c00008c18a6218600109450c930c001b22a024618006550c410c30000000000001801853240630c
  | 8 => 0x12a641806100000002018820000100c07184000952500230800004030146100046416314c3000c622a03186001843541230c000000a0244100006945320c20008c1aa42986001013100a3000031a8080c60000514d4204c200086a1805186000c8058c930800000a4a02400000000a03880000002180910400185320c03080000c0501c6100020480018c2000caa0207180000000500a208000000301c4100063501038c0000002908690400081320c03080020a82014618000000032040000ca18a091860000002812208
  | 9 => 0x324a01c61000000d404882000001920910400101324063000019264004610000000a03882000c299007184001054100e30c00000a2a1041000524c5430c30000d1a840984000c53100a30c002020b188600003550c410c30008099207180000d53500630c0012a4a01c610000180a038c30000020a011040000015012208000008a01c4100000100028820000028807100801894310430c00000a020a410000280e048c3000000002688180189314c430c000002a8044100000055038820000020264900000c54310430c
  | 10 => 0x8a014410006250c018c3000808aa071800000025012208001000b1026100000085018800000000409104000000000000000000a6212410006250c048c30004c88207184001012540e300000348a18a6180000085038800000001c0910400000354062010018a0b2026000000055400820000002c84904000150500e3080032a8090a6000036485038c30006c10201184000000180e2000028a0b202600000080a038c200062a886498600185320023080032a64180610000000203882000c2a18821860000035002208
  | 11 => 0x2026a90a6000041016414c3000000006288080101510c930000000030144000000095400820008282c82186000d820480308000002a82441000354d4048c3000809a8051800019540406300001b04080c6100031544404c00006202c62986000000180a208001880b20260000000c801880000c2a98809800018d4040a300001800b1826100063145404c000080a8a641800010105885300003088090860000000c8038800006082c601840000020012208000006282441000460c5018c30004aa02031800010c0590d30c
  | 12 => 0x2a01c4020040495018c00008082c629800014d05901300000006a10241000000164008200000200071040001a51501300000000001c20000000c004882000000820910400000324c820000000010144100000108048820000010209104000004001220800000828144100036416204c20006c12a20984000d95110130000034a4a0260000000d402882000c22026218000195404c430000202648146000062501018c00000028a86104001942040e3080032a8090860000460c5028c30000029882904001894040e300
  | 13 => 0x2920b2026000000016404820000d29a809800018953101300000008281c410000008502880000809880318000101058c9300001024001c61000404c4038c00000018209104000c951101300000004a01c41000404c5018c00000028a641040018540406300002024200c60000404c5038c0000c2a020718000000400062080032a809926000040484038c00006482c80980000005010d208000004a0044100062501028c000000280849040000035406200000006aa004100040454038c0000c2a90809800000032012208
  | 14 => 0x86014418000005504883000001a803106000003501220c000004081c410000005403883000000140910600000324c8208000008680c41800000c902882000001aa09106000005250c20c000004280c41800000d42148200000082011040000000101100000000b10241000000c0008820000000c07106000004540620c000006a804410000000a038830000012a62106000004350c20c0000000000018000009501883000001024010400000450c520c000000b18a4180000080018820000018a0510600195404c5300
  | 15 => 0x860244180000105018830000002c62904000004100a20c000006400c4100000104018830000002c821060000020402208000006081c4100000105038830000012a03100000004241220c000008a988418000000e04883000002804290400000058412080000062988418000010c410830000022807106000004100e20c000006a0824100000085038830000020a09106000003140a2080000060980410000000021440000000000508000000154802080000082a0841800000954108300000208091060000000084100
  | 16 => 0x8681c4180000095038820000018a031060000030006208000006a90a4180000000310400000018203104000000588520c00000620144180000095104820000018809106000002540220800000a221a41800000c5048830000010264104000001501220c000008600c41800000c90388300000190071040000005885208000004a82441800000d541083000001906010400000450c920c000006001c41000000410388200000182011040000050485208000008480c4180000006028830000010a40904000000181220c
  | 17 => 0x400044100000095300820000029262906000003148520800000a018a41000000c5038830000010a01104000003241220c000004001c4100000081028820000022a64906000002140e208000004282441800000c5018800000019262906000004140a20c000008a00c41800000d5214820000002c8490600000058c1208000004080c4100000084018800000018a07100000003540620c00000a21924180000000314400000010260104000002100e200000000019220000000c8008820000018803106000004508520c
  | 18 => 0x84a0841800000c9018820000018a86106000001500e200000006a9024100000016414830000018240104000000590d20c000006a0144000000145430830000021264906000004548520c0000062a0841800000c9008820000002c64906000005110920c000000a81c41000000c90388200000000050840000031006200000000b1924100000055300820000018a6010400000504c8208000006a90041000000d5104820000008205104000003000a208000006201c40000000c1028820000019203106000004240e20c
  | 19 => 0x1882180000000304420000000084886000000010c10c000000001c218000000004843000000008688600000000c810800000001022100000000018430000000001084000003240a200000000000c2100000055038800000012a07100000000000e108000006480c40000000c9038800000000009084000004340a20c000006201440000000c5008820000012807100000003140e20800000a01924100000094018800000010a05104000001500a200000008a98a418000010d048830000020a62106000003140a200
  | 20 => 0x18a218000000041443000000006488400000000c010800000000822100000000200420000000062884000000008510800000002082180000000324430000000042886000000000a10c
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2c01018080000002800024080040101c01018050000400c0200400
  | 5, 0 => 0x6816000000280006416058000600a05c1302816054140000704c0600006048110400f0380a0340c
  | 5, 1 => 0xa4100a00009c190982500013000060902308806058210580d0800107c1e01c1d018060041c0181b
  | 5, 2 => 0x40a000310181f0180c0c0090bc0a0b8060602d0180d0a41608800058070b0010ac160702a04801
  | 5, 3 => 0x340e04c3b0e8160240402839064180e026028120dc3307c360403306c060d434024090cc32
  | 5, 4 => 0x10c1e10816090000cc41004290001b01800100190000d04c010283f00006004350f83d0f00a01c00
  | 5, 5 => 0x124000000a0043601c0003c160284802800000470184607c000201900445024010c0440e40e00400
  | 5, 6 => 0x28010e40e01806054000ac4f0644e0482513410064000180a0784c12c35054060304a0281600026
  | 5, 7 => 0x1603004c1315c000584315813088060000a154540c01614c01028520000400c51018060000014000
  | 5, 8 => 0x7800000190885a0181802800088071640000001058120b8130580301c0304c06000360000700030
  | 5, 9 => 0x17816000130880002444028260005d01c000181800c0006400170350e022064150942216c0100000
  | 5, 10 => 0x180d0546112c19098070042405c1b0103009801120010401805460018160181317c130801302816
  | 5, 11 => 0x28030006306c190601810c070304a0180e0280a0180a188190a40003406004360280d0240a01c07
  | 5, 12 => 0x78680580d0000902867000160886605800000161944401809190010040606c000000006c250285c
  | 5, 13 => 0x1a81e028250281909c6f1b8071b406054060c0061b02202806010541ac121a84c01816048001a400
  | 5, 14 => 0x40a1380a0040a120720280002809040710081c034001202e05801028700000a0d800018190c022
  | 5, 15 => 0x28071c4291d8270002606424078060f00d04c1e024000040d094191d4070187400401058261cc15
  | 5, 16 => 0xc0160280a0b4120a406000000381c0004c028000c00711001064001600119004018000042201809
  | 5, 17 => 0x2401138010280c0287a028790101d04c130000a0683500c1201c100280d00033000781dc0306c30
  | 5, 18 => 0x487b0000104012000060045c0980106007088220000000c000380601807098010e4061800602444
  | 5, 19 => 0x2080720416000060241900406024581404c2000a1fc070206806c060587e1f40007c7c0b41201829
  | 5, 20 => 0x42d0e40012c0c000072140a138840005000c83000010a40005806010010280a0000004c190cc07
  | 5, 21 => 0xc01905800034880001e070220280007800000000c00a01c070d82902818004300006821c0706886
  | 5, 22 => 0x180d0008c000070e4060588b01c010188a0c08901800000061780104c07218300240a0181e00016
  | 5, 23 => 0x240001640001c0613056048010781900012004130041904c1a04c250886b23c0a238162341f09406
  | 5, 24 => 0x9424c1600000028922440601c1804860000061d40012c1a00004054060881c02830098781105c
  | 5, 25 => 0x284d0e416070161640300c16054000580600006254190541300000028000605004c000000002804
  | 5, 26 => 0x1010004980780c11416078670005d000680044a0002600c4a0401c00c1801c16000972580100006
  | 5, 27 => 0x181900c7002800058160001326868028010b8601380008825058272640606013028040d85d0000a
  | 5, 28 => 0xcc9c00c170000a0cc0a0e00a05801060160880601c3001c00000010b41e01c000340a09c9b01c22
  | 5, 29 => 0x1835018000180d278770280a01c2201c0020c290889d09c0001c160189b24803000060005001007
  | 5, 30 => 0x40d064260381b06c0022c062800107c0001c990040c00009054090009f0185c01c1e0000a23412
  | 5, 31 => 0xd8130881209833018132880101c0000c120d41517c0a0348604014004250881f09ca10003b07c00
  | 5, 32 => 0x50640a294390044e0780700401290360d41002800000000340a054600000706c0a04ca31605a
  | 5, 33 => 0x4c6002401028060f4290c0a6058180180a0180101c01028221301b01807064190283907c041640c
  | 5, 34 => 0x2a42201c2605800038a80580a0b4000880a0c46000029058a70c00706c080001c104000182704816
  | 5, 35 => 0x1e004290001009c2e028120780105453060ad0000a06cac2ac0601801004aa160000280d04c13
  | 5, 36 => 0x180407c070b4b113801058060781602400000160001a0a4302c01901caf0880c09400058ae00000
  | 5, 37 => 0x28b3064160e81529816128000340e1400a01c1e01813110070003c0e4120d80100030000162c800
  | 5, 38 => 0x1e80017028110040580a0046701c010140d1c43a0d80a2d4130cc0d0c04b0000a000b40000000091
  | 5, 39 => 0xc02200c070044e0580706407000b70dc032d87e0700601800028ab05807090090341806c1b01c03
  | 5, 40 => 0x6170360283618c06064272f025004bb07007010ba174330100a01c192e401018000c012048b8
  | 5, 41 => 0x540009001058bf00cbe0280a0280704c000280a170000001205435028002f4000004a0d8011740d
  | 5, 42 => 0xd4c3028c201801000360181530412004c00282527006180060b49a000261a00018025000190885d
  | 5, 43 => 0x174010981904013078130701531400034670642231000000390000d088a9004330007d028250600a
  | 5, 44 => 0x3813000c7064250d8003180a
  | 6, 0 => 0x58d1340cf3385207c1a060030041f334cc0606d000130180601ccb328601583626c0714060324c8
  | 6, 1 => 0x1009018d9078d8028062301835c01358cd018310640135439350360000634c181c0d20583602860
  | 6, 2 => 0x605809180ca3806037c030b80037816374cf30ca13703636c0100060000560a46d01cda05819
  | 6, 3 => 0xe4e6080500c456394cd0c4e40181608807110e30180601c18334e2004060d80932404140e115801
  | 6, 4 => 0x334cd0d8183ac000249c33836000ea1b439024e9334173a02301c260002017016000e714c1605818
  | 6, 5 => 0x8001088030d8f30d8f23c4f006000000cd104413bc0018016140ee010523b42226c1626cec05818
  | 6, 6 => 0x40c4580002e0d81306441018f90580a1e0010c4f83dc130c09c000f6140063d4f42d85600431
  | 6, 7 => 0x244ff0c40a180501740322c070c46027c9f334fe170fd338001480d024063f0fb01c003e8cd0c816
  | 6, 8 => 0x240a3fc30060ca2440340412334360580008841004070049c018cd180cf0980c0250030c0014807
  | 6, 9 => 0xc0ce3a90b3341642d0a4245018009140002840700444421074183615905019040580940d0201cea
  | 6, 10 => 0x3a90d004070040943030174120101b01816104003ac5d05807334cd01c063d1070580032c3602800
  | 6, 11 => 0x1811500114334000291344850444094403604c130d8601045243c50028dd0185033c180590e02836
  | 6, 12 => 0x334f305c83140311b4500191d0c11c340501411b05800138560c00604d1a01cc30b9194611745813
  | 6, 13 => 0x36088ef001200191f3b40a3603618016158cc06013110ea2fce10a40a0006000013328154291e
  | 6, 14 => 0x1c0000ca102416018071a01727000064f8158101dc010041c360360e400011000d8504845204418
  | 6, 15 => 0x1801f3240449841060f805400271253840000c52308162f0ca159240041648d2206060158000d824
  | 6, 16 => 0x8004484e118c411580005836148e34a0220582949c2533c03018360000c00001018c30783618018
  | 6, 17 => 0x4b027098f74ac520183314058004500292a33400001292705000000040ce00d1005868149040c41c
  | 6, 18 => 0xb418338121809107131004073e0130c0161f40606006000010b436180594c12f0186000d2e4b448
  | 6, 19 => 0x270184d9350d85610401060cd44003064f84d133058a14c807060061401302831094e7000fc00436
  | 6, 20 => 0x140ff0583343c09340de18050000ca06ca130c01328070d4180693701c01060cd000073a8cd1580e
  | 6, 21 => 0x4000c000220184f456060ca2a53c01c9b04c130d93b104160180009d3a04c26000600593915938
  | 6, 22 => 0x500163253f024cd058ea284504f81315816000560689c0000a1b42d1311d000ca088501583b0290b
  | 6, 23 => 0x1ccd334563a83643c240041b27036514fb51052270160594305c605094100422094953380001cce
  | 6, 24 => 0x33416070eb5254804c000d4010c4cd0240151c16000ce000065181810518058040249c140560cc85
  | 6, 25 => 0x1805808946270910600a1800a138bc5409b004cd0184b53ccd53830534064454c3354b0054a00c9c
  | 6, 26 => 0x39c01320a13345c0389c098ea400300a40a058cd3f953334f400016001520c0060d9513cc5024401
  | 6, 27 => 0xe4003281c00006018354a4010d83330c0048016334003843055806554360112f1585007c5655003
  | 6, 28 => 0x24e1024094840e07c3605800568cd000c9329591400006818060f4334b613958059570001605856
  | 6, 29 => 0xc601b55d059260d816004262700e1401e2705638c0a5706f058cd1c0913401b56c0a33436
  | 6, 30 => 0x1d610603620c5001816004093281833836060003cceb3cc36158cd00d60058000582957d5e01c06
  | 6, 31 => 0x58fd00052058224b8001416659564060a11800a58c1633409028000101606401018393340000162
  | 6, 32 => 0x33407328ca03813455672301615800000160d8251580a3d09c140160c4e110400064160200039cb6
  | 6, 33 => 0x5b460000360b8133b85d5b16b25c19334cd00c01180ea5a8505a430000a1028d527c16334015a031
  | 6, 34 => 0x1700c0310d90f058184241e064011400142ccd0c06033c13000a009c075bc412716e0280633406
  | 6, 35 => 0x40043c015d4160a4cd140eb0249c1580a19d74004601409c054ca064005cc225c8530589c0d971
  | 6, 36 => 0x28cd041583281f00400018005d81c0289b0c060120310009c01c000a51e0000300400080221050c
  | 6, 37 => 0x197a058000d8160000632836000155e431000000444b059780041818001001770605033ccf0585d
  | 6, 38 => 0x47c60018770b8105f400018004617c0e4005ec290005000413058d70045d018133289b0580747031
  | 6, 39 => 0x1b416270270984b54813060500017f018a1010310617e018cd0040701c162a40607c013441633407
  | 6, 40 => 0x38804000601404104d830043000418004000a5820018137c50158136006d4f8303e0681400024407
  | 6, 41 => 0x1415a010ff614010945231c0d00006000cf3ac030d8000418400c0a158ce3aca1244180d801004e3
  | 6, 42 => 0x140681d4445e8f20881f6200a544cd0618739586000523ccec0d8410cc500010f058e12712b1041b
  | 6, 43 => 0x19140ca0c4070800406d8b0d80030c60284180049c14c20328166283007800060001e46033589
  | 6, 44 => 0x6400132939048ea000a1011353341663c01104160958e4e4ca000eb1598d3e0526301614013010c9
  | 6, 45 => 0x1f8cf0000a0c450329353fc30270bc0c1923a8601592101c0001191061272444100007060c9054f1
  | 6, 46 => 0x404ca000ce00194000cd64ccd0580730c9c0280033406018030d860000ce000150c0000c4563a800
  | 6, 47 => 0x68cd3a816000cd1b401334300002700c5001c00004070040000c0c1480d01c0a024d05105000c01
  | 6, 48 => 0xd403334073d0000d9001400018009028600e4cd3283143c3d33407000e712cc924460030c61401e
  | 6, 49 => 0x468520359765915654cd01c9313801000003a8563293a148560d8010340130c56094180000052460
  | 6, 50 => 0x5990270310c05600056010070c4060301f1040703800328a1024160d8124850e00c090000448456
  | 6, 51 => 0xd41914000630160c4ce270c3180e148593664290045227016000002706001c3043d983d00033060
  | 6, 52 => 0x1e003334ce001510b90f0605060812138073280a018910601f0619a05822060300d8d805c0123419
  | 6, 53 => 0x28e40050f0c40e04d2101c353d060130002840627003334cd048cd1800101c1801c162715b4b004
  | 6, 54 => 0x14003000cf1b4ce0782939d7d3285001804028c3158000a4c9670040b8cd05800000560d8e766c16
  | 6, 55 => 0x27007058676783f0d84c01c0115804284061400000d6527056378ca00036058361480667403328d7
  | 6, 56 => 0x180101c5014041018011801f060563248c334063f041000014214807ccd33418004913349b000ca
  | 6, 57 => 0x18cd048ce26c500009c000e100c00180a1384600248704c1814036334355ac182700a01c6026c58
  | 6, 58 => 0x5440728436004cd27004158182440001831274cd0c452060ca0004130c09018160610333406018cd
  | 6, 59 => 0x189c33ccd0240000450000e75d00605818000580c0003245c04ccd005a004d9f30c1a04d4e0a430
  | 6, 60 => 0x584c058ea08041690300049c0197068d501b44b0000033412000003ccc3061a2000680019468400
  | 6, 61 => 0x180707831334cd18036094000341a07c07004060180a000040d921694190101833401024d300050
  | 6, 62 => 0x6a8181800748418040070ec1e158ea6a4566a00601d503341369c6005816698410c41807d5801c00
  | 6, 63 => 0x64ea0284a0586d1700400456079ac2f4605ac60000916ac4b00010004980c030018d01485818050
  | 6, 64 => 0xcd18000024000002004c361583001c7d028066b8411700039d7a0001839ccf010186b41f00001
  | 6, 65 => 0x582000c0000436384603015005801004310180027060180301406d000c301c60328cd068000d9af
  | 6, 66 => 0x6c816000ca04c36004e1055596c45018007334c32445000c18001b04846e128010b8413a4cd00441
  | 6, 67 => 0x16007058f433c330042902844180ce0240001c043e0ea3341804c162705c00060650130641905807
  | 6, 68 => 0xc43530cf35445006018110003a8191a02504c16018600180001c1b0640043c36104ea018003adb3
  | 6, 69 => 0x49b0c50f058560100318013001211400730c01058090006018013018040040043c53180000c036
  | 6, 70 => 0x9c16030366d0ca05812060c93e0fe0c400180a1140161492103436334cd1800e12cca384cf33431
  | 6, 71 => 0x5860060ce0050e65060334500549c00c0a0c0ea354440041843c60004c356006149b5334ff00cce
  | 6, 72 => 0x3d05630c093e0413349c1480d3cc50334001412105800088163adb7148000d80132806001b600050
  | 6, 73 => 0x3281e0300a520060009c01c00000000c40101cd039c50060160c409040c30485001c16159b81401c
  | 6, 74 => 0xd81f0040630c0718000024e13349c07db918060054d55ed5132896140cd000cd028180055f14000
  | 6, 75 => 0x701800cca000180580904c600180c07c0427001159ba0c45006007000e732850088562703006431
  | 6, 76 => 0xca2300e000162709109cea0b42604cce564411a0910d8126ece1130ca0a44e0001604031060ea
  | 6, 77 => 0x45c00078060780604cca324ea2845014006004185ec6049c180342d059210010f0c000271901b4c9
  | 6, 78 => 0x628291480109c180983300c0033460131bc06c0a3281f2719400000004161801265c362440001c06
  | 6, 79 => 0x328e739c00018003344b0b458005400e4160581e01c00058005ed4e018c90b8015d460018cd180cd
  | 6, 80 => 0x18500046014009018cd07ce11581804860058160c5bd1400600400000002850f0001307c00004a1
  | 6, 81 => 0x701a2019bf0280004c9c12dbe02836158f40c43302831000ca2701b140cd39c000c460058ea0a050
  | 6, 82 => 0x6004354cd00441508560045300450000583d014028ce02559000cd0043124407000030601606830
  | 6, 83 => 0x193349c00031048191646301c9c018563a8120d921140cd51800018371100127050
  | 7, 0 => 0x180e1735cc3b9cb729c93cc9b56031721233a5c7044d07186d3291e714ff38593710e170c9b709c1
  | 7, 1 => 0xc5da71400769d966d23761d7759d5750cd489d30449133558749ce651d074502741cf3b9ce33593
  | 7, 2 => 0x7113a561e6489c2795c74e9e472d0726c3178c50789e1781970c4cd77dde479dd3cdc426ddc1b5db
  | 7, 3 => 0x7d1947cdd9335d8159f265cf3729f17c1ef7b8f43b9ed7b1e57adea761e926de8560f448de7334f4
  | 7, 4 => 0x7b5cc7f53a478ff7f1de7ec9b765fa7e411721e74200026c9b7a1f87ddd07d9ca0c5e5284e1751f5
  | 7, 5 => 0x80de656202061f9734f47be01561c7766003a53a1b5707fdfe26ccd385703b9ca1410e38593485e3
  | 7, 6 => 0x4ea0a3253a335c7825d064dd42449b62a083cd97809d874207818e178c6d3860578c9b0046d26e04
  | 7, 7 => 0x48e100c5c97c1c40c5d264ccd7409c83ce143a0e79ddc26d3a83521781425017b831c13e00071a0b
  | 7, 8 => 0x61707285673a1674431835c85c1de26c1650215851d8781e37d158355f279d5884c9b43e1271211
  | 7, 9 => 0xc57b32593045f7850911b4310009b5621b7be103cce126c916506d8697d32a19244ee50a1866e17
  | 7, 10 => 0x56158849978860e881c887e0243dea80de85093a7689c26dcb69c6d7361e804e78761c4e9220c49b
  | 7, 11 => 0x898f3880ff2461a815e7245cf5981632831285480c5c8508561b5d43aa2543a2464ce17209c88e22
  | 7, 12 => 0x5089c5622c384187957b8ae2a0c4cd39e1d5f597045f34846d50a2971d938a1ff755c77ca2764c16
  | 7, 13 => 0x800f4385ef7c9a4245d062a1b77ce926d7026e0643e2f30d6e69dc5765d0245e70c5fc5622e8b460
  | 7, 14 => 0x86401338cd7861a3a6336c5d479df23b8318a091335408c8315620f71db15020c8c4cd560008c1cc
  | 7, 15 => 0x41d9b0c5c430ccf385d1740117c9fa6cd0e8d60d5c0eb3e2147303148ccd7b9d079a340c4e1778f3
  | 7, 16 => 0x8e4cd334310d9ca7e86d74c11735b30c63878de08ddd0714e1385700621a244d5719f98006d73636
  | 7, 17 => 0x79e358bccd40a3e82d7088db1478416c5483353a89a3d8f2221b4f33d1e38ee233860a561428ea1c
  | 7, 18 => 0x1b411385e366de62461e26cf447a1086891061e00599b8b09b15a42560184201879641901c18fc9b
  | 7, 19 => 0x562473b9ef059c887c415c011859ea561c569c317340091a448e2457de19794318964490e2c64c00
  | 7, 20 => 0x8821b8f1d071e003a610561db6283126ce171dc75606d9295814249704e178248385973357056212
  | 7, 21 => 0x334f384d5877e1d8d8e10c59780158246288be513fc919424f0c64189e05059d0938ee935ed9324b
  | 7, 22 => 0x7d8cf48df87fd223551e6cc9b50a28715d2795d0334f83422d385c7005de561ec384f4795b10c4ff
  | 7, 23 => 0x1b653784cd8cce171db11b60b755d978e23900160c5e4809ca0da317961194a0066df27f0ee869cb
  | 7, 24 => 0x26dd065031141e5959d83fe5566cce83c3171d3a044c9386007c0317f1ee9521a8c10272a46761dd
  | 7, 25 => 0x761f952206961c2245c75006d484311b5e35020271e571b49b5098a740f80058a3a4e13ac9c33452
  | 7, 26 => 0x794ee5c1c726e1a54a5a94cce938919659b1b4ff65d9378600336496c49106031409b1245de561e5
  | 7, 27 => 0x439584e9215089164c31974f4329c53365c1b4ee520314e99773ce774052774eb7be5b1480066e3a
  | 7, 28 => 0x929d0001d050997869c726c5688e0c8586d0055a6c491764ee949403a9d03cc9b90a105095843c91
  | 7, 29 => 0x7706d561580009b5ece13d0ff64ce1328117b5e566d9726c50850e10623a246143b8314e8ee328cd
  | 7, 30 => 0x855973e0e1271e7740913a8f389dd043e0226c6d2462b245f45603166c6d4e8e1561cb7606d9549b
  | 7, 31 => 0x98d931409b32997755421b66280836985c4325e572cf415a267819340a6097dd426c91979c7181d9
  | 7, 32 => 0x808c3885d426e1a734e926d5877ce180c9b1b5937b1da7640092d585f5d465dc31b54243c6d9589b
  | 7, 33 => 0x8d2657bc915f491044cd7b0cd285ea991e930dd726dd07409c3cd071b4607122e0009b38431328ee
  | 7, 34 => 0x3863426de68f8411b5d0386379a5e75c0cf9a1d93cd0e0c46d99c9166cee7cc01999e2334c9809c4
  | 7, 35 => 0x4210766e6a4210826d97044e1869cc3849b30c91385d026e2671dd07f9d47803138431838f4479f2
  | 7, 36 => 0x1b6261b49b69d58158003846d334cd000cd41c6d7363b26c31720a10c5e68e46d8005697a3f40a62
  | 7, 37 => 0x26e15761f474031284cd7161e4789b84c1626dc4159e134197335e77820e909d79ac3126e5026c36
  | 7, 38 => 0x4cd65e1726c3126d021b46d3549b060ee2455875a482460b045f226c313cc16334319199786a25
  | 7, 39 => 0x741cd3e2263d09b1b5e076a4f384f3384ea0c4ee334f49b24b1b5e588597246033346d48dda33522
  | 7, 40 => 0x7c8e11b4cd180cd3d2116c4449b5584389b4860b76431754ee798f4355c57bde75f4f34e8cd56031
  | 7, 41 => 0x795e0244e15eccd728ce26c018689b809d076636384f464d58058e171d9b0c4cd245589b9eb0d86d
  | 7, 42 => 0x71d97808ca5edf90c59415a6c65ccd0c4316ea4b7966f8026343d3a0c5de628168d05279c6033431
  | 7, 43 => 0x8689178e0a3b86d96c9b181423389100239005e60c4e179a4e501e39659b1b40086902716496c558
  | 7, 44 => 0x342704e8915209b8006d5089b3b81826ddb2453a2706d0c5c7798ca1406d271973ace126c5233d97
  | 7, 45 => 0x64c9b3cc5065cff33d979c49c2450226dd03ba1a4e8003e06d26c9b740314e8ce2450e740ee3a9d0
  | 7, 46 => 0x65c361b49b36e233a8ff740600c5e5509c45ece1340311b59730de564dd01b49126cca3ac9b0c5f8
  | 7, 47 => 0x8ddd938460409fd740cd71431244cd0c55826ccd33610141583285026c9b0c4f8384f49c8ee9b0ee
  | 7, 48 => 0x26ccd3b83126e1e0021f335ca26e1a561d9408311415826de5105e565c50740912f0cd0c5d01b431
  | 7, 49 => 0x478313d0910c60224431560563e0c9004cd060c33b9580d9d941c1833558508ee26c315c1d074091
  | 7, 50 => 0x1b4c97962c39c6d0c43639de526dc4479481b491002265609b181e52446d33416270313b8e13e0a1
  | 7, 51 => 0x1d00c4cd3b94800431005581b5023cc9b244e1384cd3fce139ca127031059580c6731589b1b507
  | 7, 52 => 0x334eb1486d104ee26ccd560ce00431898f40c4f40c4e7741023845226c91508f3244913e03133558
  | 7, 53 => 0x56091869023349b1b40105997741070c4917949b3cdfd26d58560ee3357d3358a0c4d57403150a74
  | 7, 54 => 0x59e03b8313a8cd7409b4851e7983165c31562267c9ef794165605618197001d088cca3cddb384cd
  | 7, 55 => 0x7409b5609b33e000c548180cd5edd08686d0c4910c40026c50244313d04174036794317999326ce1
  | 7, 56 => 0x1b5583d2239d4cd65e078184126dd00c43186997795d04e99724491780cd65c6026c9b384014e831
  | 7, 57 => 0x27107741e63b9e088d933e0ee560cf3b9d865ccd65ce11b4ff7403179502
  | 8, 0 => 0x26e4da027f9f27e9c27d9ea769ee7c26e755627a9da7726e7b71c9b0467a936769e6789de239c276
  | 8, 1 => 0x9d8eea1e7e9fceea227da1e759da269d68679a7ea14319dc910c64d71e7b7967a65e7aa1283a0a81
  | 8, 2 => 0x26e4d9e67586958a21d0a1e809fde09f675562857968a9f64da1a8589a7e5615856158a26839c277
  | 8, 3 => 0x9ee8b9ee7a9f1589d67a560119e5d026e84a0a809fc9b71e739ee81935e59ee88a1e7e9c275a2e4d
  | 8, 4 => 0x9c2769de799e4319d4ee9ee8ba127a9d491a1a767828526c9ba128aa0278a0e819c28aa289b9ce75
  | 8, 5 => 0xa1a4d9ed58a22779ea7f9f683a12810c5589e09b9c0912467b26d023ba751b678a268b9fe7365e7d
  | 8, 6 => 0x79684a2a8026e7826c91936771b6835627c9ea8826e849da83a055826e88a1e849ec9b79a739d681
  | 8, 7 => 0x9c15826e89740919de84a11c7a027e1b61a26d589d9589ea8a9fe7da2289a2e79a1d979da780c558
  | 8, 8 => 0x26e4d0c67026e88a1d58562829f27e046849367a79682044ee9d411936269f9589d67ca264d9ea7a
  | 8, 9 => 0x9c28a26d5888e89a0283a1a7f56281936859c2759f4e19ee23a24319e5029d5979e270a1a89a168b
  | 8, 10 => 0x935c79c1e0560ee9d49ba2a8488e751b6757968640a4da159786a703b8eea2675796733859793675
  | 8, 11 => 0x3846d9e9583864da1a8526c1126e7326d58a127c782269d686562859ea779f9e626c9b9e67526c31
  | 8, 12 => 0x26e789c1e6a228726ce1935c7560ee26de69e89b1b67389a77560911b558935589349ba0288a1e77
  | 8, 13 => 0x9e270561582449b26d58a22873b9d056158934317959774158869587967726d580c5588695888de5
  | 8, 14 => 0x26e785609b9c0e14089b1b59771c9b65c3126c9b0c49b4099778158
  | 9, 0 => 0x1580455804411045c771c1156011045580441104411045c7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 6 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 7 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 8 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 9 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 10 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 11 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 12 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 13 => checkCutEntry dom_58 roots_58 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 107 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 107 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1728 : ∀ i, 1728 ≤ i → i < 1738 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 1728 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1738 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)))) (range_split (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736))) (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848)))))) (range_split (range_split (range_split (range_split (range_split z5_864 (range_split z5_880 z5_896)) (range_split z5_912 (range_split z5_928 z5_944))) (range_split (range_split z5_960 (range_split z5_976 z5_992)) (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)))) (range_split (range_split (range_split z5_1072 (range_split z5_1088 z5_1104)) (range_split (range_split z5_1120 z5_1136) (range_split z5_1152 z5_1168))) (range_split (range_split z5_1184 (range_split z5_1200 z5_1216)) (range_split (range_split z5_1232 z5_1248) (range_split z5_1264 z5_1280))))) (range_split (range_split (range_split (range_split z5_1296 (range_split z5_1312 z5_1328)) (range_split (range_split z5_1344 z5_1360) (range_split z5_1376 z5_1392))) (range_split (range_split z5_1408 (range_split z5_1424 z5_1440)) (range_split (range_split z5_1456 z5_1472) (range_split z5_1488 z5_1504)))) (range_split (range_split (range_split z5_1520 (range_split z5_1536 z5_1552)) (range_split (range_split z5_1568 z5_1584) (range_split z5_1600 z5_1616))) (range_split (range_split z5_1632 (range_split z5_1648 z5_1664)) (range_split (range_split z5_1680 z5_1696) (range_split z5_1712 z5_1728)))))))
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
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2544 : ∀ i, 2544 ≤ i → i < 2550 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 2544 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2550 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 (range_split z6_1248 z6_1264))))))) (range_split (range_split (range_split (range_split (range_split (range_split z6_1280 z6_1296) (range_split z6_1312 (range_split z6_1328 z6_1344))) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 (range_split z6_1408 z6_1424)))) (range_split (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 (range_split z6_1488 z6_1504))) (range_split (range_split z6_1520 z6_1536) (range_split z6_1552 (range_split z6_1568 z6_1584))))) (range_split (range_split (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 (range_split z6_1648 z6_1664))) (range_split (range_split z6_1680 z6_1696) (range_split z6_1712 (range_split z6_1728 z6_1744)))) (range_split (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 (range_split z6_1808 z6_1824))) (range_split (range_split z6_1840 z6_1856) (range_split z6_1872 (range_split z6_1888 z6_1904)))))) (range_split (range_split (range_split (range_split (range_split z6_1920 z6_1936) (range_split z6_1952 (range_split z6_1968 z6_1984))) (range_split (range_split z6_2000 z6_2016) (range_split z6_2032 (range_split z6_2048 z6_2064)))) (range_split (range_split (range_split z6_2080 z6_2096) (range_split z6_2112 (range_split z6_2128 z6_2144))) (range_split (range_split z6_2160 z6_2176) (range_split z6_2192 (range_split z6_2208 z6_2224))))) (range_split (range_split (range_split (range_split z6_2240 z6_2256) (range_split z6_2272 (range_split z6_2288 z6_2304))) (range_split (range_split z6_2320 z6_2336) (range_split z6_2352 (range_split z6_2368 z6_2384)))) (range_split (range_split (range_split z6_2400 z6_2416) (range_split z6_2432 (range_split z6_2448 z6_2464))) (range_split (range_split z6_2480 z6_2496) (range_split z6_2512 (range_split z6_2528 z6_2544))))))))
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
private theorem z7_832 : ∀ i, 832 ≤ i → i < 844 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 844 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 193 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 193 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 17 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 17 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (3675218549574531800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_127125__k11_aux

theorem PEqualNP.Outside.V_meta_127125__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218549574531800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675218549574531800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127125__k11_aux.upper, PEqualNP.Outside.V_meta_127125__k11_aux.lower⟩
