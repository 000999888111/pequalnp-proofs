import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104897__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f0000000f000000000000000fffff000f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffa00f0000000f000000000000000fffffa00f0000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccf0000000f000000000000000fffffcccf0000000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffeccf0000000f000000000000000fffffeccf0000000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 28, 44, 44, 48, 52, 52, 56, 56, 76, 76, 80, 84, 84, 88, 88, 96, 100, 100, 104, 104]
def r2sG : List Nat := [60, 92, 60, 108, 112, 60, 116, 60, 120, 92, 108, 112, 92, 116, 92, 120, 112, 108, 116, 108, 120]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [92582790839408]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb50c7429
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002200220022002200220022002201010101010101010101010101010101088888888000000008888888800000004444000044440000444400004444000200020002000200020002000200020011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x318f1e6366ff80fe03e7cc00c1fffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35af5ee76effd6fed7efdd4ad5ffff5a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 28, 29, 29, 41, 44, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 73, 76, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 100, 101, 101, 104, 104, 104]
def r2sG : List Nat := [60, 92, 61, 93, 105, 60, 108, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 105, 92, 108, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 105, 113, 108, 116, 109, 117, 105, 108, 120]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [111279069740144, 98101840591984, 114681421847660, 58469091405884, 93583935565916, 49603876052028, 62867188248636, 58400102445116, 92582807682416, 114543446015084]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 29
  | 6 => 102
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x89e54d60
  | 5, 0 => 0xdf15f638d74b73fbadafd4949f87209b8fcf7b0c8e46b6e78cf3dcc88a7a82cd81e3472a81a67fc77f1253ce7b5d733074c83b5e705a41206f74985a6ea811cc654fd5f65851d2e65726dab1556775f154199e143a2edc5b28cb8c881f53b6581c32fd6a129044fa0bc63bec0aa35eef00f8557f
  | 6, 0 => 0x78a78b397451403e73bf584e731587a7715ed5e27151dd386f74985a6f59a2026f40ec786ea831c66e867880683d6be9668cf683663b838f6478d98762fb93fc5b719aa55af7f77d56afb06e5323d706530e53734faa9a7c4f975d444c99fa3e49618de5488d192b470e2b1245881f9e44bcb20b4406d36a43459c033e73a5743d78b30f3b42634e34ca3c1f345f24ad3178ef1d2c07dfb32bfbe4872a0e0a4f29605de028894ab427d1060b252af56623d79c1322abcf352253daa82187f9741fd7840e1b4021d01a3d0cf5171a6844159f1e9e10209903101876130c33af110a89ffb009a8cf5e062260c704fbbe0f04b6b3e704958a0f03ba8b1f00cc62f9
  | 6, 1 => 0xfa0dd59eed57d10de9b1ff7ee269e89ce1fafc93dd22299ed61221bdcfc91526cc8fa5d9cb3dbe2bc7d0af62c63272fdc57e3c9cc54e5d6bbf0550d4bdc46414b786a194b77b577db5cae217b491362db0dc558fab927ca7ab643628a5d9237fa426f42b9d952cbd9aceb85598534141974c20269596530e8b6345508a952b1385f13fbb7d9d939f7d9a8d127d47b0b87d33b5df7a9f80fe
  | 7, 0 => 0xfe062aa8f2c48082d61221bdcfc91526cdd223a0cccb0285c3e03a50bdf27411b31c75feab927ca7a3933c6a90b8d5e98b6345508b1f343282fe925773bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d3d78b30f328aca9e3012a4f72b929a811a9e14f319fc30e9159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888b3330000333300003333000033330000880088008800880088008800880088003330333033303330333033303330333cccccccc00000000cccccccc0000000300032003000320030003200300032000000cccc0000cccc0000cccc0000cccf3333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc000000000000000000033333232000000003333323200000000cccc000000000000cccc0000000000033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333300000000000000000000cccccc0000000000cccccc00000000030003000300030003000300030003000
  | 0, 2 => 0xc0c0c0c0c0c0c0c0c0c0c0c0000000033333333000000000000000000000000c800c800c800c800c000c000c000c0033000000330000003300000033000000cccccc00cccccc00000000000000000320032003200320032003200320032000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3003300330033003300000033000000
  | 0, 3 => 0xc8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c01330133013301330133013301330133cccc8800cccc8800cccc8800cccc88033002200330022003300220033002200cccccccc00000000cc00cc000000000330033003300330000000000000000000000000000000000cccccccccccccccf3003200330032003300320033003200
  | 0, 4 => 0xcccc0000cccc0000cccc0000000000030303030000000003030303000000000ccccccccc0c0c0c000000000000000030303232303032323030323230303232888888008888880088888800888888030300000303000003030000030300000888088808880888088808880888088833003300330033003300330000000000
  | 0, 5 => 0xcccccccc00000000cccccccf232323232323232323232323232323200cc00cc00cc00cc00cc00cc00cc00cf0303030303000003030303030300000ccccccccc0c0c0c0ccccccccc0c0c0c11111111000000001111111100000000cccc0000cc000000cccc0000cc0000033003300000000003300330000000000
  | 0, 6 => 0x444444444444444444444444444444470333033303330333033303330333033cccc8888cccc8888cccc8888cccc888b2323232323232322222222222222222888888888888888800000000000000022222222222222223333333333333333cccc8888cccc8888cccc0000cccc00022222222333333332222222233333333
  | 0, 7 => 0xc8c88888c8c88888c8c88888c8c888891001100110011001100110011001100ccccc0c0ccccc0c0ccccc0c0ccccc0c33303330333033303330333033303330cccccccccccccccccccccccc000000022332233223322332233223322332233cc00cc00c000c000cc00cc00c000c0033333333333333333300330033003300
  | 0, 8 => 0xc0c0c000c0c0c000c0c0c000c0c0c0002020202020202020202020202020202cccc8888cccc8888888888888888888b3333333333300003333333333330000cccc0000c0c00000cccc0000c0c000001010101010101010101010101010101c080c080c080c080c080c080c080c0803000300030003000300030003000300
  | 0, 9 => 0xcccc888800000000cccc8888000000033333300333333003333330033333300c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c33333232333332323333323233333232c0c0c0c0c0c0c0c0c000c000c000c0000001111000011110000111100001111cc888888cc888888cc888888cc88888b2223222322232223222322232223222
  | 0, 10 => 0x33223322332233223322332233223322cccccccc88888888cccccccc8888888b33333333300330033333333330033000000888800008888000088880000888b2323232000000003232323200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x67430800a0c3121601418638200299061840550c6c58734a64186242d4186302c0286185c3965061859500a0ca0b0e4d418624440283202c38f51c1860b00a3460b0e294486101c02830c142005
  | 5, 0, 1 => 0x29502c38054e305872ca186260e95418c4804028310140805061842300a0c3124401418610840286402c3965064858100a0c31f10014186242002830c2cf005
  | 6, 0, 0 => 0x6a1860b5e018186182c3a56320c30c16dd81866c1d680606d430c16018186101c01a6061860b6801818618440336640c30c160181b10c3058060c305b05e0181865c2d6806061862c0e01958618983806061860b540181a7182c3806
  | 6, 0, 1 => 0x61862e160181860e456806061880b0e0181bd188838060619e080e019d86182c396606185ba5a018186182c39360c30d8b0e018186182c38a606d460b02018c830c3170b606185ad00cd8186722c38060619c0b0e6981b50c304006
  | 6, 0, 2 => 0x320c30c0e45818618b91006070c60b0e018186181c2006061860b8401818c5c2c080606186360e018186242c3806061862e100181861904380606186078001818618fc580606305b702018c830c305b36061860b7c0181861821b806
  | 6, 0, 3 => 0x61860b9401818692305806061860722018c830c2c3ad60618648160181a9182c3806000c31216014186191c380606186118c018186182e2806063058100cd8186182003360c305af00cda20d182c3806061860b7401818618148806
  | 6, 0, 4 => 0x61900b0e01819d0c305806061861c1601818b0eb40806320c30c161581ce0c20380606184075a0181861934580606185875a0181cc0c3058060630391020180030c20280506186170e01818619204006061864b0e01818616156806
  | 6, 0, 5 => 0x63058702018186182038060738a0b0e0181861940580606185880a0181865c48580606d430c2201818c1614080606186080a018c83182c3816073c30c16018c830c304076321860b0ebd8186187c5806061861216018c830c305876
  | 6, 0, 6 => 0x6185b75a01818618b888060630581a201818618dc88060630407020181b50c2d6806
  | 7, 0, 0 => 0x61860b0e00b3830cf060b0e01c186182c38100e0c30c16983807000c30c16019b3b061860b0e01e9830c3058700e0c30c161c00f7000c30c5c2c0300061860b6e01818618a058700e0c30c16883807061862e161c03830c305880e01c0036a1860b00d48186182c3807
  | 7, 0, 1 => 0x6d430c161c03800630587020180030c3040700c0e706182c3807061860b0eb40380061860b0e018186182c39100e00186182c28060064186182c3b037a1860b0e01c186185058700e00186161d6806061860b0ebc03c4061860b0e01c0030c3039100cac186182c3807
  | 7, 0, 2 => 0xc354182c3807
  | 8, 0, 0 => 0x186182c3806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19b32ce659c003ff07fe0f00300ce019cfffff0ffe10ffc0007fff000000f801ffffc00f801f0ffffff80000
  | 0, 1 => 0x3ff0000001f80007fff00000007fe00e03c0ff81ff1e03cf079effffff000000e000007fff000000f001ef
  | 0, 2 => 0x1e03cf079e0ffc0000000000300f801ef003c007800fe03fff8000000300fe01ffe1fc30f8610e03c0ff800f
  | 0, 3 => 0x1e33cfe79ffffcff01fe00003ffcfff9f003c0cf819fffc000781f0e03c0f800000000007ffff003c0ff81ff
  | 0, 4 => 0x3ff07fe001e0000079e0ffc3cf000001f83cf879ff00332ce659c0003c00780f18330ce619ce03c0ff81f0
  | 0, 5 => 0x3fff8000f1fb3efe7dff1fc3f007e001e03c0079efffc3cf7ffffe6400019a60003c007fe0fe00000781f0
  | 0, 6 => 0xe64cd319a631fc3ff07fef19bffcfff9f1fb3efe659c19b32c8000019b32cfffff19bffcffe0f19bfffe659f
  | 0, 7 => 0x19b3ece7d9fe00c03180631e3fff7ffeffe3fcfff9ffffffffffff01ff3fce7f9ce0000f781fffffffff81ff
  | 0, 8 => 0x3cf079ef01b020e041019bffce659cfffff07ffff0003c07fe0fe04c101820018030f061efe03c00f8010
  | 0, 9 => 0x1980007ff90e03ffffffff1fb3ef879ef1fbffffffff1e03cf001efe640030006019bf2cfe59f19b32fe65ff
  | 0, 10 => 0xf9bf2ffe5fffff32cffffcfffc0ffffff19800c801901f800067df0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39b32ce659c957ff57feaf28b10ce219cb5eab0d5610ffeabaffff56a954faa9ff6a800a80150ffffffd575a
  | 0, 1 => 0x957ff55560affeabaffff5956ab07fea5eabd4ffa9ff5e17cf2f9efffffffd575affeabaffff54a154f2a9ef
  | 0, 2 => 0x5e17cf2f9efffeabad57506ab54fea9ff803d457a8afffffffd575a6ab54fea9ffa1e830d0610eabd4ffa9ff
  | 0, 3 => 0x7eb7cfef9ff954ab015600bdfffdfffbfa8bd4dfa9bfffeabaffff5eabd4fd015a0000002a8a5eabd4ffa9ff
  | 0, 4 => 0x957ff57feaf5e028a2f9e5ffffffd575a7e97cfaf9ff39b32ce659c1417c52f8af38b30ce619ceabd4ffa9ff
  | 0, 5 => 0x15450000a7fb7efefdff1542b0056005e17cf2f9effffffffffffc6489219a61957ff57feafeaa80afa9f5
  | 0, 6 => 0xc64cd319a635f57ff2ffefbdfffdfffbf7fb7efe75de39b32cc451839b32ceedbdbdfffdfffbf39b76de659e
  | 0, 7 => 0x3db7edefdbfc20c4318863df7fff7ffeffebfcfff9fffffffffffff3df3bce779ceabd4ffa9fffffffffffff
  | 0, 8 => 0x5e17cf2f9ef21a020c0410bdfffdf779efffffffffff957ff57feaf804810102005a174f2e9efa0a800d0010
  | 0, 9 => 0xbdeab8fffb5fffffffffff7fb7efefdfffffffffffff5e17cf2f9ef42000200040b9bf6dfedbf7bb76feedff
  | 0, 10 => 0xfbbf6ffedfffffbbeffffdfffffffffff288008801107fa2aaefdf5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 85 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 85 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 85 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 85 then wireAt i else 0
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
  | 5 => 5
  | 6 => 23
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf66197a4e91a31b2db9cdaaa7d9d939f1a6bc49b
  | 6, 0 => 0xf11d51c2d7801811c3e03a50c3c59946bff9652cbf61ce7ab71e4c67b31c75feabdaa9219e5154bd96a7afdc954d41445c5491135ac2f5834feaa6fa46e10234328aca9e2034d4b71c61309212a98a23111bbd09083565f40656eec8
  | 7, 0 => 0xd19c27b99041d7e287b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x401008020100402008040100
  | 6, 0 => 0x200800000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 102 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 102 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (70, 102), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 28, 30, 30, 34, 38, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [60, 92, 62, 94, 98, 102, 106, 60, 108, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 98, 102, 106, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [50707699620924, 99085872554588, 110149641200236, 110321844642416, 57544481193072, 63970994843708, 63902039433788, 85891531694684, 85959984954978, 110287619121772, 59504161743420, 110183866720880, 94688533832284, 85892441072220, 59572881223740, 50708068983356]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 10
  | 5 => 68
  | 6 => 84
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x10e6dd62
  | 4, 0 => 0xf7c2fbeedd27ebdfd2001e3e83067419751b89f961c9ccb2319262062cbbde7d0ee12e90045a9653
  | 5, 0 => 0xc70638c8c4b90b47c49372febfe287bebe1172cab93aef41b8a7c7d0b700db45b6d544fdb297080ab171da0cac9b5683ac16f8d9a270df779ef62d979a1faa0e93f356678ec9aa568b0b75728798a3fb86d878d3834d35ec833ddce181958a8f80a245e97293146172545e326d11428463ffef086123566759587bb958b3d4b3588980ad56e9de2c5303eff1515873cb505163d84fa672e44f32528f481f4790476b2397444fee3542afff74387524a334382ca72b93f7ec2927dbef27be7f6f27a00c0e26bf129223c3a81423aa2b3922c98885210791ba1c310e3116e38b3114bd66e412b246f3122e58b00f82574a0ea375450b8817f20a5cef3c099cbb2c
  | 5, 1 => 0xf66e3081dcbcce75d804597fce3fffb5
  | 6, 0 => 0xabe7c392aaa68ab3a96cd5bea419e3219e3982379c6908fd9a1faa0e8870eb767e76b2637e5fbfd57e25c1557cbc64d57bbcf7f87a2ebd1f795f86c0721a0e6b712ef3976fbb5fb46a1ec57e67b02c5966e4770a63a15aab60b214fe5ab254d25751c344567c295551dd7faf4e0eddc44c81f0424b190a204900c2cb47d0e34d449e8a5c4233ab1641648874412bec663e29456d3cefca9239d71e1037c11af035b99190321fc6b12cc3c1982a39445f25e0acf824ddc689233de51b22c9888520b6c2f51f376cbd1d503e851c310e3119915864195438b61640bcab10878fbf0efccf080e5f896b0bd32a630794ed70055a1b150466d66f01993be90114de3f
  | 6, 1 => 0xf696dadaf1c05751ef1d8f74eb8032d2dfe5c9bdde792616dbd65e39d760a4bccbfd79a1c9dcc0d1c4b90b47c33c3175bfe287bebba866b2b8444e32b6958f96b05481f6affe837badb1ba19ac9b5683
  | 7, 0 => 0xf1c05751ef1d8f74d37497c9c9dcc0d1c4b9451abfe287beafb03a38a6db6515a17fd5a891edaff88ed50376743552236b3ea21163fab46e4900c2cb45cf79b5407e18383b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000000000000000000155540000000000015554000000000002800280028002800280028002800280044444444444444444444444444444444aaaaaaaaaaaa0000000000000000000155555110000000015555511000000002800000028000000280000002800000055555555555555550000000000000000
  | 0, 1 => 0xa000a00000000000a000a0000000000155555555400140000000000000000002aaaaa222aaaaa222aaaaa222aaaaa2205550555055505550555055505550555aaaaaaaa00000000aaaaaaaa0000000155541111555411115554111155541112aaa80002aaa80002aaa80002aaa800050005000500050005000500000000000
  | 0, 2 => 0xaa00aa0000000000aa00aa000000000141414141414141414141414141414142aaaaaaaaa802a80000000000000000055550000505000005555000050500000aaaaa888aaaaa8880000000000000001400151114001511140015111400151100002aaa80002aaa80002aaa80002aaad5550000555500005555000000000000
  | 0, 3 => 0xaaaaaaaaaaaaaaab41400001414000014140000141400000000222200002222000022220000222244444444440044004444444444004400aaaa8888aaaa8888aaaa8888aaaa888800000001555555540000000155555556aaaaaaaa8282828000000000000000055554444555500005555444455550000
  | 0, 4 => 0xaa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414000000002a2a22222a2a22222a2a22222a2a2222555544440000000055554444000000008888888800000000888888880000000111111111111111111111111000000002a222a222a222a222a222a222a222a2244444444444444445555555555555555
  | 0, 5 => 0xa8888888a8888888a8888888a8888889555555555554000155555555555400008888888888888888888888888888888d44454445444544400000000000000000222022202220222022202220222022244444444000000004444444400000002a222a222a222a22280028002800280055550000555500005000000050000000
  | 0, 6 => 0xa888a888a888a888888888888888888940014001400140014000000140000002aaaa8002aaaa8002aaaa8002aaaa80055555555555555555000500050005000a000a000a000a000000000000000000111111111111111100000000000000002222222220002000222222222000200044444444555555554444444455555555
  | 0, 7 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0001555554015555540155555401555554022222222222222222222000022220000000011110000111100001111000011110888088808880888088808880888088955555554000000014001400000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055554444555544444444444444444444
  | 0, 8 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55555554000000015554000000000002aaa80002aaa8000000000000000000055505550555055505550555055505550aaaa8888aaaa8888aaaa0000aaaa000001400140014001400140014001400142a802a802a802a80000000000000000055550000555500005050000050500000
  | 0, 9 => 0xaa00a000aa00a000aa00a000aa00a00044444444444444440000000000000002aaaaaaaaaaaaaaaaa802a802a802a8055005500500050005500550050005000aa000000aa000000aa000000aa00000155555555414141415555555541414142aaaa222222222222aaaa2222222222255005500550055005500550000000000
  | 0, 10 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a15511551155115511551155115511551282aa82aa82aa82aa82aa82aa82aa82ad040504050405040504050405040504000aa00aa00aa00aa00aa00aa00aa00ab54155415541554155415541554155416aaaaaaaaaaaaaaaa22222222222222250505050505000005050505050500000
  | 0, 11 => 0x2aaaa8282aaaa8282aaaa8282aaaa82855555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x16249004162429341648880420142074123c20e4163408041628600416282804122020740c142034
  | 5, 0, 0 => 0x2420c3401400b0a8c880516247810801800b1215100500242843401400b12846005002c4a10a0140203e2c4855002cd9e0a01400b0a44e805002c4853801401b1214d005002c4850865400b302428050024b960855400b28142005
  | 5, 0, 1 => 0x2c48500b1401f121421a5002c4855601400b128c6005007c5894215400b12155005002c4a90a01400b0aa02005166c485001d800b1a242805002c4880801400b1214e80500253a6081d400b12142035002c4a50a01400b48242805
  | 5, 0, 2 => 0x2c4856e01400b12d82005002c4a10201400b6a042005002cd852201400b12b46005002c4b408cd401f16242b25007c5890a8d400b12158805002c485600145860a042006002c4af0a01402e0c1420050019396080d400b0ab48805
  | 5, 0, 3 => 0x2c4857a01400b12106005002c4857801400b12142005002c48c7601400b1215d80500242ba0801458942140076002c8050801401f16242ad5002cd891801400b3624280500e4485081d400b1215c005002c20c2201400b0a108805
  | 5, 0, 4 => 0x2d0852201400b361408050041396081d401f16142115
  | 6, 0, 0 => 0x2dfa72c122b0016262050801800b862539600c0000b12842805002c4a72cf003001624b048401800b121420082c005a72d002006002df890a10030016f84850801800b209cb0400c00f8b129cb2d6002539634019300129cb233401800b362539600c01c894e582076
  | 6, 0, 1 => 0x2c4cc2c100300166d3cb2c01800b121408400c0250b12142006002e4894e58030016243050801800b362428400c0100b129cb006007c59b129cb3001626416080180094e1239a00c004a72cc0d006007c5894e14230013193960801801f169cb0422c000090a10d005
  | 6, 0, 2 => 0x2c4a7425803003e2c4850801800b6a2428400c005a72c44e806002c4a7a010030016253960865800b133cb0400c005890a100076002c4b40a10030016253a38e01800b132c28400c005894e84280600005890a8c028016253960139801f162539608c005899a582416
  | 6, 0, 3 => 0x7c4a72c10d30016242848e01800b128428400c005a7091c8806002c4d2091c030b3625396001dc000161421100a005894eb6380600005890ab4028016253854601800b129d29600c005a4129cb006002d39646440300162428400cd800b121688400c005be96582006
  | 6, 0, 4 => 0xe45890a100300166c4a70a01800b369cb1100c005890a106006002d3850844030016253848e018000162420c00a00589ac14200600005890a10028016253d50801800b129ea0400c0059b129e3806002c4a70ab403001624247a601800b4e5969100c0000b36242805
  | 6, 0, 5 => 0x2c4a70830030016253850801800b4e5821100c005890a108806
  | 7, 0, 0 => 0x16243272c10038b36253960801c589889cb0400e2c4a72c10041716fc4a72c1003803e2c4a72c1185d9129cb0400e2c4a72c108807b02c4a72c1003b916253960801c5894e5825300e2c4a72c1420071626b272c10038b129eb960801c00b129cb0400c0059b129cb006
  | 7, 0, 1 => 0x5894e142006002d3960844030016253965a01800b129c24700c7c5894e58200700005890a10028b129cb04001dc5894f2cb0400e005894e591806
  | 8, 0, 0 => 0x5894e582006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0000000000000001ff80000003c001e3c0332cf9967cffffc0000000000001ffff000000000003ffffffe00000
  | 0, 1 => 0x1e03fc00f00000000ffffffffffffff0fff870ff00007fffc003ff0fff87f00ffc07fe03c0000f000780
  | 0, 2 => 0xe00000781f00703cf41e7affff03e000000003c01ff80f00ffff8000000000fe007ffff003f801fc003ff01ff800
  | 0, 3 => 0x7ffffc003c001e00f0000338019c00300c99967c00fff3fff9fc03fffe0000fff0f3d00000003ff01ffe7f
  | 0, 4 => 0xe0f03e781f3c703cf41e7a000cfb3e7d9fc000001ffe700000006659c00332cf9967000ccbfe65ffc0332cffffff
  | 0, 5 => 0xccb3e659ffffff01fffffff334c19a60c0332fe00000ff334019a003fc00006698000ccbf801e3c03ff000000f
  | 0, 6 => 0xccbfe659f00000f00000f00fffc7ffe3ffffffe0078f00003c0000000332ce000000000306659f003ffff9967f
  | 0, 7 => 0xffffffffe03f83fff9fffcf00ccb3e64033fc00300018000cc83e641c3fc000000780ffffffffffc003ffcf9967c
  | 0, 8 => 0xe3f0c2f86143fc0001ff80000ffc0000003f3fcfdfe7ef00fff3ffe03c703c041e020e0f03e00000003ff001e00f
  | 0, 9 => 0xf03c781e3ffccd3000000fffffff81f3f8000f1e07cf00f00078003ffc3cf5fffff00ccb3fff9f383c0f9e07c0
  | 0, 10 => 0xffffff879ebf83f2fff97ff1f0ffd87fefc0030f4187af1f0fc187e0c38fc3fbe1fdfffffffe659f0703c001e7af
  | 0, 11 => 0x1cfffd7ffebfff32cfffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaaebd575c24aab01ffa8548553c2a9e3c9732cf9967cffffffd575ebfeabafffff50055142a8a3fffffff55d7a
  | 0, 1 => 0x4800282a9e17ffffff55d7afffffffffffedeab0f55870ffaaebffffd6dfff5fffaff92ffd47fea3d2154f0aa78f
  | 0, 2 => 0xe8a02a7a9f15717cf4be7afffffffd575ea4bff51ffa8fffffffd575e9b554feaa7ff6d002b8015c24bff51ffa8f
  | 0, 3 => 0x2a8a14417c50be28f2500238011c09732cf9967cb7fff7fffbfc0154500000affffffd575eadfffdfffeff
  | 0, 4 => 0xe8f53e7a9f3d717cf4be7af35dfb7efdbfedeab8fffef52588a3e659d09732cf9967c6dddbfeedffc9732cfbb6fd
  | 0, 5 => 0x25ddb7eedbfffffffffffffda334c19a60db776ff1157a922240112003688920669816dddbfeedffe4bff51ffa8f
  | 0, 6 => 0x6dddbfe65df92154f0aa78fdafffc7ffe3ffffffffffff48553c0014289732cf1147825ccb3e659f09776df9967e
  | 0, 7 => 0xffffffffffffebfff9fffcf25ccb3e659f120002000100258883c441c3feabafffff5fffffffffffedfffdfdde7e
  | 0, 8 => 0xa3a0c2d06143feabafffff592ffd455602bf3fcfdfe7efb7fff7fffbfc50280414020e8f53e50152a4bff51ffa8f
  | 0, 9 => 0xc8f53c7a9e3f68cd3044902ffffffffffffa3d4f9ea7cf80f5147a8a3ffffffffffffb7eef3fffbf7a3d4f9ea7cf
  | 0, 10 => 0xffffffffffffb7f6fffb7ff5f5ffdaffefd3174f4ba7af170ac18560c3afd7fbebfdffffffff77df9717cf4be7af
  | 0, 11 => 0xdefffd7ffebfffbbefffffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 18
  | 7 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf68fa0fcc839c0f67e76b2634c81f04243268cc0384e897e231717071fdc5c5604caa891
  | 6, 0 => 0xf97f9fc2d9bdb7cfd37497c9a17fd5a88d730a098d4c6ee478a8109f74da41bc6972629059c88df7556cd20e4b8d866229bc49471d37a65c1c041e2e14e06d240bb279f00a46a031
  | 7, 0 => 0xbe7047f660b05f562ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4010080201004020080401008020100402008040100
  | 6, 0 => 0x20080401000000000000000000000000000000200800000000000000000000000000000000002008040100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 68 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 68 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 98), (67, 99), (70, 102), (71, 103), (73, 105), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 70, 71, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 104]
def r2sG : List Nat := [60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 98, 99, 102, 103, 105, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 98, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117, 105, 106, 108, 120]
def mpG : Nat := 0x1fffffffffffffffffffffff
def pool6G : List Nat := [51811522993212, 111305004180073, 100189695926876, 111425668014708, 58469091209276, 114690045336684, 95894260956272, 110183883563888, 65005863656508, 65074801438780, 86995355066972, 111391442494057, 114552069504108, 100309487468130, 95792357007964, 94687775777628, 111391442494060, 60607984919100, 111279100289648, 111425668865136, 95998515441756, 50707715416892, 100190454049116, 95791582310492, 60676705119292, 86996264444508, 60607984070716, 51811942232124, 65006081960252, 99205680807266, 51811892355644, 93583969247836, 60607749189692, 59572898326844]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 1
  | 4 => 5
  | 5 => 51
  | 6 => 317
  | 7 => 1028
  | 8 => 432
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2f98a980
  | 4, 0 => 0x28390cd314df224b13ec71cd0a5ecb7b01abce86
  | 5, 0 => 0xe8e251aee5ff96d3da92d327d2dba5eec948c0ebb942ff56b4fb7ac5b19ed59eaeb1a2eda09804559ce5e05e9ae2564c8b56b4428565da2283e9a4768119a863685fa3295ef884ec5ecd43075beea9e25a33347358b07e8c4d55e4854b77e9e34b5c09594a08e339482e05f044285d1d4239fec83c09be3039fbf9fd2fac298e2f7ba32d2d59926825fce9ec2577092623fbc49a2373b45523042009222ad21b21eb992821e47907207b90401e1419a41954d37a1803febf13068a9910a9d5880d5cd9bb08d1aae600606498
  | 6, 0 => 0x255462ca242bc83321327d252071c4e31fdbf58e1faf43941f0f86511de4185f1db701da1d7b666a1d3fca581d28a4401c7d51ec1c1ed71c1b622c7b1ae8091f1a970b1d19e1aea0196f34f2190ebc2a1869082d17f6bf5a17893dd716b2265515dcdad61535ddf813fd840713f0e53a133958aa12f62ab612b3e27b12b342bd12b26ad511cc76e711c08535105ae1af10459ded0fe430d20e8bfe3a0dfdc9e40dfbb8d40dcb253a0db140450cf95e9b0c9a5cf30c4eb0900b333fb00a380ef10a2f024c09ec2e1109a901a908081b6f06bd19c905599b2b04dc939901e5ae7c01c6b55201bb66db01b1e6520190f35a0182d82b0154701a0072688c003fdc58
  | 6, 1 => 0x52c86796522f309252287698515f7ecf507c2b114fd9cf434f440e7c4ed230724e5d17a64e5898a24e41207a4b06844d4a722e714a219f004687c5e44578daed44ec4ecb41054e4b3f400a783f1812c03ebb9d9d3ce114f33bf11e4f3be1e4f539007f4838e52c15386e5ce637d2952f37bb68b6375bf4ca3701c3713651acf034e3dcaf348c67ad3463519b3438cffa3417139f338d158c33432d323328cf3f32cd53bd32ae2ad831450d0f307309c3302150a52f8fcc832f86394c2e5bf54a2e1631122cf30c832ce2be2a2c20c1ab2a9cccb22a7d19732a4130992a3aba8429fe093929a04cfe289479ce28770d052835123127f0c3462771a871261c49db
  | 6, 2 => 0x79a616a3797e95c67951366978b90212784c4c49783530eb777b7202774ad48b770a0b1f7621f09f756cf2637521280874d8dda574d71f6c73831f237228ff4971b7a37871b26d7f714cac3770828aa0700aef377009635a6fe5bf1f6fbb90926f6609b36e4115bd6dbbdb0d6cf255a66cbff7ea6bf74f2a6ae1bae46aa0d4ae69f4b7cc689764df687d08606837454167d056d067b790ed66c5d7b965e6435f656d70b064c91ab063cc861c630983e0628b6c5f628ac8846090838f604a20315fca10c35e0a596c5d6cf1945b9aefbc5b87e26c5a0d639959ee7d84594ef4e8594311d4591270ca58ea149b5822fa9f5820fe2757c4d9b753c019bc536a36a5
  | 6, 3 => 0xaeff87bcaee97d0aaed0514eaebf6d90aa82b1d4a9a98c75a444f30ca43bc6aca406890ca3e31daca2dc0a45a2a7b8b0a038174b9f41872f9f4127e99dd928a79d801a9c9d5dc9f79b044ea29a8ca2e19a6478c4994391b8991f833098e82176987f83bc9756670995136532948486d4907af8e19077ff1f90568a118f4dce288d7a59078cf978fa8bf361fe8ae6b4b28ae01cd78a9ae1d28a59df14891fb5de88941d8c88311a1887e3378887dc5ec08770d2e985eadf0485b60a38858214c68560e0f184cd77588481f63d836b2d9e8261d8478137751080b1944a804f51318009a67d7fc6f6717df43cf57d655d3f7af675f57aa696437a923dc179cd74b1
  | 6, 4 => 0xff031de3fe8e8f86fd152e00fd0bb98afbd28f79fba0f60efb2d7e1bf869804df787faf3f771904ef6e5f98af53f9143f490ecd5f3febe2eef8472eee87edf9be86049dbe7bff9a5e704dad0e6b0a1e0e6679408e538acd8e508611de4feab41e4f26aabe4aa246ae426532ee20f2fc3e1e04cece0530d16df4548b4df2c9d89ddd8e725da5e2d2fd9a7b571d755e02bd5750786d52cf089d3361101d11127bdd0f13856cf904ac1cd3619fbccc3be62ca8ccd77ca2017aec9cb5d8bc9439cb4c6f4f36dc49a78cdc3696e09c18e893ebf446e33be57dd98ba1a5619b9a6cec1b969d3dab37d4853b169cf96b14341cfaf11c48e
  | 7, 0 => 0xa0e188609e8b8d709a901a909a42ae609a2783c09928d3a097a66210975d7d209756338090bc32608b8619108a9fb46089a90f10891d3ec081ffc5a08188a6807b3f6a5079bf5080752c675072df15d06e6a5af06cb4f9006a6b4b806a58873067fba650630f1ee05bb124b058fd273058c50fa05856809056a15c80562d82e055b9fab054191a105382aab052e909a051def1404daee2e04d04f7504cc440804c274a2046b9328045ad5920409a9b203e90c9103d14905039d893d03864bf0036ac18802d6b59702c3a51a02c36ffb02b3099f02884e510217769f01db182601c0a2e7012c01f601065a0200dc2c9a00bd337000b2724200a6187500a4a32e
  | 7, 1 => 0x11ae482d11a83f7a11a7f589116fd0db1135b87b111ba5e110c2f50510b7f35f1092fa6510820ec2106f59aa106b68c21019c3b40fba4e5f0f682ec40f5e0e0a0f51ff090f4dab8f0f34b9810f0cf9be0f050e7a0ec84efc0e9ae28d0e6fa2b50e6595c50e226fa30e150fb00de7e27f0dcbec5d0db699dc0daff5f80d69f8b30d4d055b0d4096dc0d1c85c60ce5b7c40cd464e30cd142340ccacdd60c774c3c0c703de10c52c6710c18f2de0c09eee00bd4b01b0bb538790b9faaee0b802fe30b7a9a260b65848b0b5aefaf0b37ca880b35b8ad0b0786ce0aef37990aec1de60ad222a80a8513cb0a4c4fb20a43b18d0a3338700a16031a0a15f3e70a106d07
  | 7, 2 => 0x1bf5e1041bd8fca61baa94c31b489b7b1b1c2f171b072cbb1afada881abfa9ea1aa9c63c1a8af6b41a42a17d1a1c587a19f6988819d173c119a027c1197651251931313f192332671901e0c219011df9188ddd571823ad111815c0da17f82e6017ed51a617a3412917737659175f864b174575d41735268416e500d916db87d516aed34e163d2d17162a77ff1626f0081622a10b15f2029c15e7beba15e1007b15d0503915c9631715bcb092157da31b15192c5f14eea7e714ea93a514e9bf2214c0bcb2146ac20b143a56b4141078c913fbf5b413e604af13cca60e1399e5af13870ab21364e40d13271eb913007f4512b70416127f79cf126d911412275c79
  | 7, 3 => 0x26668a4326653d7e265d7657264359e6263cde682634f4c425b8ea7e2561558025592b36251ff9a0250832b5246cacb82457c9732413e44d23f9ae8823e7ab3f23daaaca23cacbb1233bb589231abb22231151c2231042d722c9928a22a3311122853e742275ee83225700802224a68421af3d4421ade74921a2013421833ea12174f911213dd0ff2116864820cf6a4720cd21e820c57e8d209172372014f6c6200418632003596b1ffdbfd21feb3bf81fdd55ed1f72cf5a1f4709081ed15e401ec9a6f71e502afe1df8bd821de50b0d1d79596f1d73a4101d63285b1d5524821d3c2d0e1ced1ce61ce554a61c8e841f1c7804b91c71e4881c4519d01c0abd2f
  | 7, 4 => 0x32b48d08328181fc327dfa05323ef60e32385ea931d1dc0f318162f630c1874830c0c03f307aa7fa30218061300085fa2ffe65202fe70c722fd4f5c42fa68c182fa1bc442f8cd8d72f8cbdb42f4f3ae72f3496002efc0c8a2edc79862e44bd4a2e0e63d32d8fa4172d4018832d20ab452d2026de2ce0e2382cd197e92cc663a72caa9bf32c6000622c4f33532c2bc37a2bf013192bbf38c12bba257a2bb31bf82b895bc02b6ded562b57f9062ae907422adc6b1e2adb17f52acad5e52a695e602a5c92ff29e3487529bb752129aa786a29930643293cc1c129018c1128c747de28c1248b28557edd2814a9932757fe68274327e32738bc492699e792267858ab
  | 7, 5 => 0x3ed82e5f3ec2225c3e96e1f93e16d9033df1af803de22c653d99e9723d6d90453d27aa493d0b30453ced208a3ce114f33c766e513c763adf3c6ac7813c3132a73c2e3a943c26095c3bff9f2c3b3596cf3b1ec6503af7f12a3a6728ad3a53ff1239f3234e39f0b0df39ac2e7f398eef70398bb5c039732b50395b1a33391372493901eade38e0563c38b4c60638b37c9b389ff05238963b31386169bc38460891384526e537235dc336c9134d36c2c61036b4acd836b3e9813695bf18365c1b03361b784d3602158435fff72035eac76035eabe0035a094a8357a787a3539ee0d34dbcbf6347ab70e33ca805633aaa627338ad1503352c39633386e2b33153461
  | 7, 6 => 0x4afb42544ad77a584aa167104a07da0049dd75b7498c6bec496f69e7496638ed4950925948a0f85a4889f438485b9b8f48471d164838dfec47a1cc1a478b049c4776b23b474419f047135ca846dcc42c46866525461d81cd45ea104045e3014a45c9e80e458405e845805f4b4575c7ca45553f8845381c64444248e8443b71ab442856a0440525204387f5ca434e2aa44345d1d1433ac4fe42e5da0542a8460f428bfec142844824427d6d00424d1e51422a4e4241e127b141dca50e41c196ce417fc094413e9ec740ed9ca840e2dda140aba38040a42f69407c8821406732c9403b1c193ffaff393fec9e6d3fcdf0de3f883c963f81cf133f674cd43f66c3a9
  | 7, 7 => 0x59c7dc1a59b96e77593190ac5907a1d558fc3f3e58bae348585f81d55849e33e58349362581f7268580bbd955761663a57542c3157365bbb56113ad455eca32755e5f96d55999c0454ff35225497707f548f67125476faa3543b8d5a5432c21153fe502253ab03fa536a91e253416915533f520a52bede4352b2bba452b0354c5230629b5229e09251f3d5ae51bd311250d1a3e0509f5c8750767cff5048b8cf5025c54b500c4cd34fdc9dd44fd735c54fd24aa64f6337d84f10191a4eddeff44ed3e7264e7779904e04f6154deb8f024dd0041a4dcd86d54daf738d4d5c95d24cbf4ce24cb435194ca055284c83a5fa4c6223fa4bdef1464bd8e9f74b641866
  | 7, 8 => 0x6bc734426b956cd36b9178b06b7f01cc6b04a4196a5e80fa6a5d6d8d6a58b33e69673a656929db1068f7627768a0dc1b685f1858679d2e7c673ef01566e9484066cc128066c2d3ca66ada6f2662ec6246602d47965a07173659cd13d64e4a61b64320024637cb39062fa3f29629bae85625c43a86236c44d61e7721761b8fef361b055376101f15c60ab469e60927ba86039612a60171ebd5fe1b2e85fa4a91b5f7e4f5f5ee1b02f5ed23b835ec9c80b5e84028c5dd449385d81b6995d2039a05d02ad7d5cc82cfa5cbea7345c5f392f5c40e5725c13b8715c1131475be5a1115ba40c035b72c7095b2f385c5a9e3d925a8edd5c5a0cd1305a0910cb59cac03a
  | 7, 9 => 0x7d29f06f7d2177ed7cfc958b7cf068a87cb06cc97bf4613e7be6b32d7ba893367b87862a7b286e4b7acfa6757ac9fa527a33575079e874f879d20a5379bc33b4799459167946738f792b006d790c87ae7907e91678bfda4378804a33787a557c78632f647827639377f6ef0277f49f0d77919002764d160f76402316762185d975da3522758df98c74e005d2746f70fc73fad5ba73cf131873c3aba07378819a737288607318b35072bf372772562a0c721be5d9717a4b487165b75e713c407e7137565e705a60a2703d20ac6fc629b76f1395bd6ecd3cef6ea2cc196e94f3716e93a4626e2ca7766df490486dd475796d9e203b6cf2899a6c6c735f6c2baf5e
  | 7, 10 => 0x8d391bff8d2739828c4661908bbf66068bb145458b00c48f8a55d22689fc154188fddb6d88d0d83988856b3a884a06e7884634b087ef607b87bd0df287a8c8a6875cc5a786ef078086e9adc286d2dcde86cc72ee868b433b8687d5498645f25586359f8285eadf0485c8c0fd857c2dd8857a9b8084f56da284a1dbd08492fcc78481f63d847892e4845a8e8b84219e8283b4ea1f83a36f5382efcd1082a48f0e8266625e816397e8816145a28150ff1980fa3ff2809451947ffa9d427fee75a57feaedc87fdebf557f6653577ebd748f7e8f65687e89b94e7e8830077e59516f7e36f1407e1af66f7e0913087db005917dadb6747d8f9bac7d84755b7d7f39fa
  | 7, 11 => 0x9d7261319d1992939d12b76f9cf785229cbc98229ca0039b9c8253ef9bdba5659b78c7539b1fd6049b0d9c679a5d01ff9a552cae9a3e72399a1ee6d799dcb4f399a96ef6991dcefd98df513a98d826ea9757991a97457b0a970d5ff2970011f096c38503960b929895e6026195b6a31195738f3a956b36129412f55d93e0da4193c53f13937bc7e493646bf092cbdb9a92b856d6928f3749928e11b59248a434922dcc2591d10b0191c74ca491b934fc917638589172b7249144f39b913fc5b2913e8f9f910866ae90fc68cc90faa97290e37b61908f69029033c7bb901e67d39004c8ca8f6d2afa8ebddac68e70a8f48e51afca8e1d882c8e0c591b8dc931fe
  | 7, 12 => 0xb48a66c7b39cec44b32dd002b2ff64dbb26d0965b1d82ae6b1c24a7fb1a32fb5b1144080b08b28f8b013b2c7aff6235baedcd46badfba401ade1cdefaddf0f22ad49e388ac9d4b7eac65e7a8ac2d09c9ac2c6002abbcdabeabb90372ab8d39dcab825a3bab1e6490aa85986baa7e99a0aa660666aa3945d7aa2b5d25a9bea70da9ac6137a84bc8f8a76d6ab2a736751fa6b7216ca696b787a64064c5a5fb676fa5ecd2b1a5131d6fa4e5badaa4d55030a454e127a3f43a8ba2595a12a23c6f93a2349ef6a20951b7a0fc0317a0f4b989a0b36611a0801229a03c146b9fc25e919f73dc8d9f473ef19eeef80b9ecc3a379eb04ee49e9a6f8f9e5a14da9e57715f
  | 7, 13 => 0xc8c84686c87af868c7a849aac6f4f36dc620ae6ec5d78b1bc59b4121c55bb1dfc5464492c53154c8c51184a9c4aab6ccc4a55fa2c403ad38c38638e4c31e5a8dc25b691bc25696b2c24e5a2fc2392c1fc220d8d2c1f5c619c1ef4465c1d96180c1c74e5ec1788cc5c1322c55c0c99b53c0c41093c09b60e9c0659019c05b6139c0147bcdbfe9d392bf071140bebb03bdbe1065d6bdb254bebd8f8998bcdbee33bc83d1adbbf4ab4fbb70eca8bb69148bbb08f23ebae25455bace1b3bbab4f33cbaa380d7ba1fafb0ba1a5619b9b383c1b919beceb8f1c043b8e17e1bb87d3cc7b8326cf4b7d46b43b7993085b6fad843b64b2852b5a4d64fb5a3a737b51dcba2
  | 7, 14 => 0xe31dc2ace2134819e2079320e1e899f6e12c05f4e0df838ddfdd4bbcdf6a9961df565032de50faa1dceecd67dc9f5b07dc4ef789dc21e681dbaf6eeddb57c61adb354156db2e107ddb2aea41da222d67d9baf25ad9893cb2d899d53fd7b888aed755e02bd73a597fd6f55ebbd670a0d3d63f6913d61d082dd5fe0f03d5cab0aad4c61c2dd3e51f19d39c51fed2855fafd275bea4d16d7dc2d140a754d1384cedd10cbcb7d0f66627d0d23c34d0497d0acf64d7cccf5840c0ce2a00c4cd88a925cd2dcdf1ccddb61dcca371dacc9c318dcc057ca9cb8487dacaf61bb6caa8ac43ca522ce2ca2017aeca1b98ddca08d5abc952a32ec9434c31c92a3de0c90df1b9
  | 7, 15 => 0xfb914d86fb70e3a1fa979d7ffa67561afa157eacf9dc8960f992519bf8aa079bf853e3f6f81362c0f7cb9982f7c64833f71e18f8f6e9d742f5ffd47cf5c805f0f4ef846bf4ddef32f4216b0bf412e784f3ba0ee0f3afc81ef345da00f2536c16f2366f09f1ee5b8bf1e83668f0ca90eaf0bad013f067596cf04df056f01c5512ef728f91eece64ceee9f484bee937b89ee67cfafedb1d2a7ed235c24ecfa2806eca061deec85946aec63bf3beb477ce2eb1ea348eae07d5beab89a10e98525dfe87e4c4ee83f0724e7ce666ee6264571e619fd63e60affb8e603d098e5f107d1e5d3c32de5c06ca2e48c223be3e115d3e3bc0f17e392a152e3818e94e36622a8
  | 7, 16 => 0xfed42663fdd7a6affc585a69fc520f5b
  | 8, 0 => 0x2374e4992276c64521491ba6211ed87820d53b2f20d44a151f7a0c981f233dd11f1de2f31dedaf2f1d6cc1251d29cf891c4397801b5837d81afe09451a69146e1a19358c19cec221198c7073194af0fa191da0511884162218377b4417f479d317beeb92179e9253168f19c1166078f4165c071915ecdf7b14e4c638143b447a13e03d4013d5d67113525e141297dbf81203cd3d11984aaf10fb98ac10cf47f70f6354fd0f4b63b70e5087eb0e0815b50d0d0f390c3965cf0b0609310b006cfe0a1fa6d609c00ece0959750709362f25090539cd08132e7707db97c80630f1ee05dedabf0570b7a90455b239040b5797039fa6b501203cb500274461000825aa
  | 8, 1 => 0x41dca50e41bedf384129e34b40cb005240bb73744005044c3ff68f7c3fb6052e3f6bf1183f3c68383ef727893e95daab3e70b6583d156d413c9cdd8f3c82caf53c1a0eb13b7a38d33b6409d339a40a0839a231d3392c4c5d38fa1ff638b59803379bce5136703f89362d840b360b263135fd664935ca05f63539ee0d35099d5034f2412834ee810e3380ffa732c6f131322fe9df31b117213157935130f8a76830290db42fd2b83c2f407caf2e1d54c32dba14ed2d8fa4172d4e2c012c6d94d32c54b4db2b6edaf12b61d0852a68cb132a23fcd82a134ad9299e18fb2946da2728e43b1e263c19f42603f20d25b8ea7e24bbdf5924582c84242898c823c8f7f1
  | 8, 2 => 0x612176f46087bb9c5ffebdc45fe8db155ee1b02f5ed814615e46c38d5e10b92b5dfdfb1f5d220a4f5d16d8ca5cd9d4965ccd19515c5f392f5b77f64b5b4e31865b104e755b0a368f5b03cc9f5aec5f875abc8ed05ab1743c5a659f5159ad0f6d58d9d41758afec955863acf856f6dacc5566f34b55229a355497707f5398c6f2536d36bc53203740530624a652ffcd5b52f4ce40526dcb4f52307e3351b693ab50cbe8454fd860234ef8d9b44d6518eb4d625a1e4d0926484c976bcf4bb054c54b8cf7014b7de2204a46c81349d14abc48c49ed048812873485d335648262bfc46a7880d465611ed462e36a14553225e455186bb454ab35b451c491b446905d6
  | 8, 3 => 0x790c87ae78f08c7778684b4e781bbe88781b5a2d775fe21d7656ba3b7610422375ae762f757c98e974e40e3c73effae773c806ee737eae2a730253f47289c442728000f8726fb1a871ed8a39712eded371246430709007b36ffb47d66fc23a426f96aa0c6f7703606e9f6f316dc9ac696d7021b16ce1db266ccea5ed6c9dac1a6c7d91a16c7230226be59fe46bc50eb06ba5f3e66ba28d866b6945db6af684036a865dcd69a020e9698745fb68cac957686b79bd67fe436467d1ec95679d2e7c66a00faf66963696661c891c65bf9eef65b7cff065a3f96a65a071736589e6d0657e3cb1655ad617648b31c7638c7ff96342d33f630983e0619d587e6151ec74
  | 8, 4 => 0xa23a47c4a1227608a01ea369a018ddf29fdffdca9eb37de09e6b37349e57715f9dbed3489d5b548d9bdba5659b35b8879b2729919af4a6149a24df759a1ae87b99563c299953801d980b97869749932f973ed5bb971b78fa93ef512a90bb5efa902524eb9016997d8feaa4688fb8059a8f2bc7448ebfc4d98e9eb3de8e51afca8dc667328d0962348ca08ee28bd5dd3d8b0f80e88a80765f8a31c075890870db887fc3178870e3ea873a7812872cbe0d87229b2985d3cf8785096e758379858d8335bccb8324efd282f60cfb8245fc6c7f4e6f717e5546467e29b6107e29734e7dc3de7e7dbe67387be224367b71e4607b6994847b4f81ea7a73dcc57a55ec89
  | 8, 5 => 0xcf83d0f6cf5840c0ccaea0ebcca371dacb56f0a8cb29cfb9caea6e3dca5fb61aca4e20e1ca30b375c95ae30ec87dfbd2c8056c20c4c3a943c3db673fc3c94e1ec34e16adc30c1d85c2938dd3c2797b39c24a4dcbc2054b3fc15b53dbc13ca045c0b1d38bc01f313fbffa6377bcd86f7ebcb47917bc61b383bc493651bbec2fc5bb73ec4ebb6cf243bb3c7291baf6b536ba7e2584ba6412eab91526ddb873dd03b7f3667ab77b7096b7709ca2b6b87180b5c96880b38bd90ab36f1e86b359fd8cb1c7f7b8afdf0f0dae0840e0adb40031acd12ef0ab8d39dcab8343f3aa8f5ebaaa085ec7a9167427a7da70eca570bcdca5131d6fa503ab16a2dc573ea2856c09
  | 8, 6 => 0xfe1aa226fe120a71fbb7c077fa551912f88aecd1f83aaf27f65a6128f5fca222f2301733f06e3af4eeed5df8ee9ef714edc89cd9eda38237eb96dffceb6e52dfe956365ee8d3dd55e8975068e60659a2e5b3348ae4fa4eb6e4a76f22e48b24f7e2079320e1424fc0dfdc66f4df3590d5de1a2cf5dcdb46dbdbfc84aadb194a79d8bf007fd8a058a1d871b4d9d8233b4ed7575791d7202886d64c5e49d5785759d513864bd4f48d21d303e22ad2ffd68cd2093797d1c2410ad134612bd0a58c92
  | 9, 0 => 0xf4ea3e47c45d8fa7c2f82f95b777c4cfac905a35aa83b7faa4f402a5904481bd8e70a8f44d8b8bdc475dbbe83d421e4436c21e2330be63352eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffffecc00000000fffffecc00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f00000f0f00000f0f00000f0f00000fffffeccfffffeccfffffeccfffffeccffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f0000000f0000000f0000000f0000000fffffeccfffffecc0000000000000000
  | 0, 1 => 0xffffffffffff00000000000000000000ffffeeccffffeeccffffeeccffffeeccffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000fa000000fa000000fa000000fa000000ff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 2 => 0xffffccccffffccccffffccccffffcccc0f0fffff0f0fffff0f0fffff0f0fffff00331133003311330033113300331133ffffccccffffcccc0000000000000000fafafafafafafafa0000000000000000ffcceeccccccccccffcceeccccccccccffff000000000000ffff000000000000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xff00ff00ff000000ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafeccfecceecceeccfeccfecceecceecc05ff05ff05ff05ff05ff05ff05ff05ffff00fa00ff00fa00ff00fa00ff00fa00ffcceeccffcceeccffcceeccffcceecc0fff0fff0fff0fff0fff0fff0fff0fffffffcccc00000000ffffcccc00000000
  | 0, 4 => 0xffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000eecceeccffccffcceecceeccffccffccffccfeccffccfeccffccfeccffccfeccfeccfeccccccccccfeccfecccccccccc0000ffff0000ffff0000ffff0000ffff00003333000033330000333300003333ff00fa00f000f000f000f000f000f000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffcc00000000ffffffcc00000000ffffeeeeffffeeeeffffeeeeffffeeeeffffccccffffccccccccccccccccccccffcceecc00000000ffcceecc0000000000000000ffffffff00000000fffffffffafafafa00000000fafafafa00000000ffffffff000000000000000000000000
  | 0, 6 => 0xfa00fa00fa00fa00fa00fa0000000000feccfeccfeccfeccfeccfeccfeccfecc0000000000000000ffffffffffffffffffcceeccffcceecceecceecceecceeccff00ee00ff00ee00ff00ee00ff00ee00fa00fa00f000f000f000f000f000f000ffffffccffffffcc0000000000000000fa00fa00fa00fa00fa00fa00aa00aa00
  | 0, 7 => 0xffff0000ffff0000ffff000000000000ff00fe00ff00fe00ff00fe00ff00fe00eecceecceecceeccffccffccffccffccfefefeccfefefeccfefefeccfefefeccfa00fa0000000000fa00fa0000000000fffffffffa00fa000000000000000000f000fa00f000fa00f000fa00f000fa00fffffefefffffefe0000000000000000
  | 0, 8 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaffffffff00000000ffff000000000000fafafafafafafafafafafafafafafafaffff0000ffff0000000000000000000000000000fffffffffffffffffffffffffffffa00fffffa00fffffa00fffffa00ffff0000f0f00000f0f00000f0f00000fecceeccfecceeccfecceeccfecceecc
  | 0, 9 => 0xfffffffff0f0f0f00000000000000000aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000fa00fa00fa00fa00fa000000fa000000ff00ff00ff000000ff00ff00ff000000fe00fe00fe00fe00fe00fe00fe00fe00fcccfcccfcccfcccfcccfcccfcccfcccfeccfeccfeccfecc0000000000000000
  | 0, 10 => 0xf0f0f0f000000000f0f0f0f000000000ff00fa00fa00fa00ff00fa00fa00fa00ffffaaaa00000000ffffaaaa00000000ffffffffffffaaaa0000000000000000f0f0f0f0f0f0f0f0f0f000000000000000000000ffffffff0000ffffffffffffffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000
  | 0, 11 => 0xffccccccffccccccffccccccffccccccff00aa0000000000ff00aa0000000000eeeeeeee00000000eeeeeeee00000000ccccccccffffffffccccccccffffffffff00ff00ff00ff00f000f000f000f000ff00cc00ff00cc00ff00cc00ff00cc0000ff00ff00ff00ff00ff00ff00ff00ffffff0000f0f00000ffff0000f0f00000
  | 0, 12 => 0xff00ff0000ff00ffff00ff0000ff00fffffffafaf0f0f0f0f0f0f0f0f0f0f0f0ff00aa00ff00aa00ff00aa00ff00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00ff00ff00ff00ff00ff00ff00ff00ff0ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ff00ff00f000f000ff00ff0000000000
  | 0, 13 => 0xffffccccffffccccff00cc00ff00cc00ff00aa00aa00aa00ff00aa00aa00aa00fffffcccfffffcccfffffcccfffffcccffff0000fafa0000ffff0000fafa0000ffff0000f0f00000ffff000000000000ff00ff00ff00ff00ff00cc00ff00cc00fffffffffa00fa00fffffffffa00fa0001330133013301330133013301330133
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f0000ffffffffffff0000ffff0000ffff0000f000f000f000f000f000f00000000000ffffffffffffcccc0000000000000000fffffefefffffefefffffefefffffefe00000000ffffffff0f0f0f0fffffffffff00ff00ff00ff00ff000000ff000000
  | 0, 15 => 0xffcceecceecceeccffcceecceecceeccf000ff00f000ff00f000ff00f000ff0005050505050505050505050505050505ffff0000fa000000ffff0000fa000000ffffaaaaffffaaaaffffaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000fffffffffafafafa0000000000000000
  | 1, 0 => 0xffffffccffffffccffffffccffffffccff00fa00ff00fa00f000f000f000f000fa00fa00ff00ff00fa00fa00ff00ff00fafafafafafafafafafafafa000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000fffffa00fa00fa00aa00fa00fa00fa00aa00fff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 1, 1 => 0xffff0000ffff0000ff00000000000000fcfcccccfcfcccccfcfcccccfcfcccccffffaaaaffffaaaa0000000000000000ffcceeccffcceecc0000000000000000ffffffffff0000000000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 2 => 0xfffffffff000f0000000000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ff000000ffff0000ff000000f0f0f0f0f0f0f0f0f000f0000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffffffff00000000fa00fa0000000000fff0faf0fff0faf0fff0faf0fff0faf0
  | 1, 3 => 0xfa00fa00fa00fa00f000f000f000f000ff00ff00f000f000f000f000f000f000fafafafaaaaaaaaafafafafaaaaaaaaaff00fa00ff00fa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f0000000ff55ff00ff55ff00ff55ff00ff55ffccccccccccccccccffffffffffffffff
  | 1, 4 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ffffffff00000000fafafafa00000000fa00fa00fa00fa00ff00ff00ff00ff00ffffccccffffccccffffcccccccccccc0000ffffffff00000000ffffffff0000fafafa00fafafa00fafafa00fafafa00fffffafafffffafafffffafafffffafafffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 5 => 0xfeccfecc00000000feccfecc00000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f000f00000000000f000f0000000000000000000ffffffff00ff00fffffffffffffffffff0f000000000000000000000fa00fa00fa00fa00fa00aa00fa00aa00f0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 6 => 0xf0f0f0f0f0f00000f0f00000f0f00000f0f00f0ff0f00f0ff0f00f0ff0f00f0ffafafafafafafafaaaaaaaaaaaaaaaaaffffccccffffccccffffcccc00000000fffff0f0fffff0f0fffff0f0fffff0f0ffff00ffffff00ffffff00ffffff00fff0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f000f000f0f0f0f0f000f000
  | 1, 7 => 0xffffffff00000000f0f000000000000000ff05ff00ff05ff00ff05ff00ff05ff00ff00ff00ff00ff00ff00fffffffffffafafafafafafafafafafafaaaaaaaaa0f000f000f000f000f000f000f000f000f0f0f0f0f0f0f0fffffffffffffffffaa00aa00ff00ff00aa00aa00ff00ff00ff00fa00ff000000ff00fa00ff000000
  | 1, 8 => 0xffff0505ffff0505ffff0505ffff0505ffff0000ffff0000ff000000ff0000000000ffff0000ffff0000ffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0000ffff0000ffffffffffffffffffff00ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000fefeccccfefeccccfefeccccfefecccc
  | 1, 9 => 0xfeccccccfeccccccfeccccccfeccccccf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffaaaaffffaaaaffffaaaa00000000ffffffff0000000000000000ffffffff0000ff000000ff000000ff000000ff00ffffffffffffffffffffffff00000000ffffaaaaffffaaaaffffaaaaaaaaaaaa00ffff0000ffff0000ffff0000ffff00
  | 1, 10 => 0xff000000ff000000ff000000ff0000fffffafaf0f0f0f0fffffafaf0f0f0f0fafffafffafffafffafffafffafffafffafa0000fafa0000fafa0000fafa00000000fafa0000fafa0000fafa0000fafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 11 => 0xfafafafaaaaaaaaa0000000000000000ffffffffffffffffffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0ffffff00ffffff00ff00ff00ff00ff00fffffffffafafafafffffffffafafafaffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffff00005555000055550000555500005555
  | 1, 12 => 0xffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffff00000000ffffffff0000ffff000000000000fffffffffffffffffffffffffcfcfffffcfcfffffcfcfffffcfcfafaaaaafafaaaaafafaaaaafafaaaaafffffafafffffafaaaaaaaaaaaaaaaaafffffffff000f000fffffffff000f0000f0f0f0f0f0fffff0f0f0f0f0f0fffff
  | 1, 13 => 0xccccccccccccccccffffffffccccccccfffafafafffafafafffafafafffafafaaaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0f0f0f0f0f000f0f0f0f0f0f0f000fcfcccccfcfcccccccccccccccccccccaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaafafafafaaaaaaaaafafafaffff00000fff00000fff00000fff00000
  | 1, 14 => 0xffffffaaffffffaaffffffaaffffffaaccccccccffffccccccccccccffffcccc000000ff000000ff000000ff000000ffccccccccccccccccccccccccffffffffffffff00ffffff00ffffff00ffffff00ffffaaaa00000000aaaaaaaa00000000fcfcccccfcfccccc0000000000000000aaffaaff00000000aaffaaff00000000
  | 1, 15 => 0xaaaaaaaaffffffffaaaaaaaafffffffffaaafaaaaaaaaaaafaaafaaaaaaaaaaafefeeeeefefeeeeefefeeeeefefeeeeeffffeeee00000000ffffeeee00000000ffffff0000000000ffffff0000000000ffccfcccffccfcccffccfcccffccfcccffffaaaafafaaaaaffffaaaafafaaaaaffffffffff00ff00ff00ff00ff00ff00
  | 2, 0 => 0xf000f000f000f000f000f000f000f0ffffcccc000000000000000000000000fa00fa00fa00fa000000000000000000f0f0f000f000f000f0f0f000f000f000fafafaaafafafaaafafafaaafafafaaaffff0000f0000000ffff0000f0000000fff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaaaaaaaaaffffffffffffffff
  | 2, 1 => 0xffffeeeeeeeeeeeeffffeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffccccccffffccccffcccccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000fff0fff000000000fff0fff000000000
  | 2, 2 => 0xfa00aa00fa00aa00fa00aa00fa00aa0000ffffff00ffffff00ffffff00ffffff05050505050505050000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000fffffffff0f00000fffffffff0f00000
  | 2, 3 => 0xfffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ffffffffff00000000ffffcccc000000000000f0f00000f0f00000f0f00000f0f00505050505050505ffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffffff00ffffff000000000000000000fffffffffffff0f00000000000000000
  | 2, 4 => 0xfffff0f0fffff0f00000000000000000ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000fcccfcccfcccfcccccccccccccccccccffffccccfcfcccccffffccccfcfccccc0000ffff00ffffff0000ffff00ffffffff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaffaaaaaaffaaaaaa
  | 2, 5 => 0xafafaaaaafafaaaaafafaaaaafafaaaaff00ff00ffffffffff00ff00ffffffff03330333033303330333033303330333faaafaaa00000000faaafaaa00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaafffffaaafffffaaafffffaaafffffaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffaaaaffffaaaafafaaaaafafaaaaa
  | 2, 6 => 0xaaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00fa00fa00fa00fa00ffffffff00000000ffffaaaa00000000ff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 2, 7 => 0xf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff0000000000ffff0000ff000000ffff0000ff00f000f0f0f000f0f0f000f0f0f000f0f0ffffffffff00ff00ffffffffff00ff00
  | 2, 8 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0fafafafafafafafaffffffffffffffffffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaffffffffffffaaaafffffffffaaafaaafaaafaaa0000000000000000ffff0000ffff0000fafa0000fafa0000fcccccccfcccccccfcccccccfccccccc05050505555555550505050555555555
  | 2, 9 => 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaaffffff00ffffff00ffff0000ffff0000ffeeeeeeffeeeeeeffeeeeeeffeeeeeeaaffaaaaaaffaaaaaaffaaaaaaffaaaaff05ff05ff05ff05ff05ff05ff05ff05000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff00000000ccccccccffccffccccccccccffccffcc
  | 2, 10 => 0x5555000055555555555555555555ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcffffcccc00000000cccccccc00000000ffaafaaaffaafaaaffaafaaaffaafaaa00333333003333330033333300333333fffff0f0fffff0f0ffff0000ffff0000aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 11 => 0xffff0000ffff0f0fffff0000ffff0f0ff0f0f0f0f0000000f0f0f0f0f0000000ff00ff00ff00cc00ff00ff00ff00cc0000ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00ff00ff00ff00ffffff00ff00ff00ffffffff0f0fffff0f0fffff0f0fffff0f0f
  | 2, 12 => 0xaaffaaffaaffaafffffffffffffffffffafafafafaaafaaafafafafafaaafaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffffffffffffafafafafafafafa00003333ffffffff00003333ffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeeeeeeffffffffeeeeeeeeffffffff
  | 2, 13 => 0xff00ff00ff00f000ff00ff00ff00f000fffffafa00000000fffffafa00000000fa00fa00aa00aa00fa00fa00aa00aa00ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffaaffaaffaaffaaff0000000000000000fffffff0fffffff0fffffff0fffffff0
  | 2, 14 => 0xffffffffffff0000ffffffff00000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffcccccfffcccccfffcccccfffccccc00555555005555550055555500555555fcfcfcccfcfcfcccfcfcfcccfcfcfcccff00ff00ff00ff00f000f000000000000000000000ff00ffffffffffffffffffffff0000ffff0000ffff0000f0f00000
  | 2, 15 => 0xffff0000ffff0000f0f0000000000000fafafafafafafafafa00fa00fa00fa00faaafaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccccccccccfffffffffffffffffffffffffafafafafafaaaaafafafafafafaaaaa05000500050005000500050005000500
  | 3, 0 => 0xfffffffffffffffff000f000f000f000fffff000fffff000fffff000fffff00000003333000033330000000000000000f0f0f000f0f00000f0f0f000f0f00000ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ccccccccffffffff0000000000000000fafafafafafafafafafaaaaafafaaaaafff0fff0ff00ff00fff0fff0ff00ff00
  | 3, 1 => 0xfffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00fffffffffafafffffafaffffaaaaffffaaaaeeeeeeeeeeeeeeeefffffffffffffffff000f000f000f000f0000000f0000000ffffaaaa000000000000000000000000f000f000f0f0f0f0f000f000f0f0f0f0
  | 3, 2 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffaaaaffffaaaaaaaaaaaaaaaaaaaa0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffccccffffccccfcfcccccfcfccccc000000000000000000000000ffffffff
  | 3, 3 => 0xffff0000f0f00000ffff0000f0f000003333333333330000333333333333ffffffffffffffff0000000000ff00ffffffffffff000000ffffffffff0000000f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffafafffffafafafafafafafafafa00000f0f00000f0f00000f0f00000f0fffffccccffffccccffffffffffffffff
  | 3, 4 => 0xffcccccc00000000ffcccccc00000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000fcccfcccccccccccfcccfcccccccccccff00ff00ff00ff00f0000000f000000000005500000055000000550000005500f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 3, 5 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffaaffffffaaffffffaaffffffaafffafafafafffffffffafafafaffffffffffffff00ffff0000ffffff00ffff0000ffffffffffffffffffffccccffffccccffffccccffffffffffffccccffffffff0000555500005555ffffffffffffffff
  | 3, 6 => 0xffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fccffccccccffccccccffccccccffccccfffaaaaafffaaaaafffaaaaafffaaaaaaaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ffff00ff00000000000000000000000000
  | 3, 7 => 0xffffccccffffccccf0f0c0c0f0f0c0c0f000f000f000f000f0f0f0f0f0f0f0f0ffffffffffffffff000000000f0f0f0ffff0ff00fff0ff00fff0ff00fff0ff00f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffff0000ff000000ff000000ff00000000005555000055550000000000000000
  | 3, 8 => 0xcccccccccfcfcfcfcccccccccfcfcfcfaaaafafaaaaafafaaaaafafaaaaafafa00ff00ff00f000f000ff00ff00f000f0fcccfccc00000000fcccfccc000000000000111100001111000011110000111100000000ffffffff00000000ff00ff00fffffffffff0fff000000000000000000f0f0f0f0f0f0f0f0fff0fff0fff0fff
  | 3, 9 => 0xccccccccccccccccffccffccffccffccffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000505000005050000050500000505ffffccccccccccccccccccccccccccccaafaaafaaafaaafaaafaaafaaafaaafa
  | 3, 10 => 0xff00ff00ff00ff0003033333030333330303333303033333ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccfcfcfcfcccccccccfcfcfcfc00fa00fa00fa00fa00fa00fa00fa00fafffffafaffff0000fffffafaffff000000ff00ff0000000000ff00ff00000000
  | 3, 11 => 0xf0f0f0f0f000f000f000f000f000f000ffffffffff00ff00ffffffff00000000feeefeeefeeefeeefeeefeeefeeefeee000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00fffffffff0f0f0f0f0f00000f0f0f0f000000000fafaeaeafafaeaeafafaeaeafafaeaeaff00ff00ff00ff00ffffffffffffffff
  | 3, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc05550555055505550555055505550555
  | 3, 13 => 0xffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00ff00ff00ff000000ffaaaaaa00000000ffaaaaaa0000000000ff00ff00ff00ff00ff000000ff0000aaaaaaaaffffaaaaaaaaaaaaffffaaaaff0fff0fff0fff0fff0fff0fff0fff0f
  | 3, 14 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffff00ff00ff00ff00ff00ff00ff00ffffffff00000000ff00000000000000ff00ff00ff00ff00ff00ff00f000f000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fffafffafffafffafffafffafffafffa
  | 3, 15 => 0xff000000ff0000000000000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffffffff00000000ffffffffffffffff0000ffff0000fffff0f0000000000000f0f0000000000000ffffffffffffaaaaffffffffffffaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaafafafafa000000000000000000000000
  | 4, 0 => 0xff00f000ff00f000ff00f000ff00f000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000000000ffff0000ffff0000
  | 4, 1 => 0xffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000fffffffffffffffff0f00000f0f000000000ffffffffffff0000ffffffffffff0f0f0f0f0f0f0f0f0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffff0000000000000000000000000000
  | 4, 2 => 0xffffffffffffffffffffffffffff0000ffffffffffffccccffffffffffffccccf0f0f0f00000000000000000000000000f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffffffff0f0fffff0f0ffffffff00000000ffffffffffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x1c0b02403401c0a0240340080801400401c0601403400804004034
  | 5, 0, 0 => 0x20680c088035000020200508403500002034200400350000207c09078145000020341d03003500002034060240050000205c050700350000205c1b014035000020341a064035008180180500c1360000205c08058035000020340c0540350000201805050135000020341203003500011020090400f5000020380d030035
  | 5, 0, 1 => 0x20200500c1450000203432040035000020b40a024315000020100b0240350000d0c02f0402850002e0b40d03003500002020050b0035000020342b0300350000d0680c0a803505c060a40500c2860000d02027040265000020100a024035000020340c094035000020100601403500002034240300350000203423030035
  | 5, 0, 2 => 0x2034400300350000d0202f0402850003f02009040285008170200500c2860000205c3e014035000350080d0f40c5000020343c0300350000d0ec090403a5000020e4100880350000205c0601438500007034080240350000d0dc0904028500002034360040350003500817020055000020340c0d00350002e03433024035
  | 5, 0, 3 => 0x21080104003500002010080140350000202041040035
  | 6, 0, 0 => 0x602410078521118000d4020343d01809600011018090401e03d800034511140904050605c0d01829024030a1c000080d020090404f6000350080d1380c0418000344d030100782860003f134090401e0a18000080d130090400360001112c090401e03d8000080d12849024036000020340602403121800008170184701403600046018450241011180010c3f018090401e6
  | 6, 0, 1 => 0xd180090401e0a18000344d0bc10078286000020345f0200900d8000080d1780c04003600043034060bc10079800034060245d17003600002034080242c00d8000342716c100782660002e0345a0241e00d80005c06114050a80360003f02410078590a18001600615c100784f600002034560241000d8001540d018090405460000d018450bc100a18000340614c10078286
  | 6, 0, 2 => 0x170fc060241e0a18001a40d0ec090400360000202005040031118000080d020091a00360000d13445024100a18000346702410078036000020341a0240c00d800008420180504003600002034650401900d8000080d0186604003600002034651901000d80003436020090a803600002034100786300d800118090401e1644460000d1880c0401e1858000082d03406024316
  | 6, 0, 3 => 0x20346f0241e1418000080d1b80c040036000021080a0241000d8000080d0200900c14600017118060241e1118000080d0c02f040036000021b4060141e00d8000086c020090400360000d0bc10078590a180010c0d134090401e6000021940c0402200d8000b8170340c07803600002018451041000d8001ac0602410078286000020343b0301000d8000080d1a809078146
  | 6, 0, 4 => 0x2034061000900d8000080d06c101dc0360003500817034080258000080d1284903003600017034060bc1e0a1800008170280907831600002034080407600d8000607501809078036008170340c07828141c00034061d01007828600018034060241e1cd8000087205c060140360000d01810078710998000080d1c00907814600017034510241e1418000080d06809164036
  | 6, 0, 5 => 0x2034800301000d8000084202c09040036000020347f0180900d80004406030100780f600002024100702200d800008451f8100880360000205c060147d00d8000087c020090400360007b0340615c1013d8000081b024100880360000d018291e81000d800018570401e0884f600079044080241000d80000808014100880360000203408024101e18000080d04077070036
  | 6, 0, 6 => 0x2034092181000d80003451020090400360000d214090402a00d80205c1f0241e00c28700002018360242200d8000340609c100782660000d1940c0402a00d8000d4020341a01809600002034060d87700d80003406210090402860000d018100788300d80005c0d1340907828600002034230200900d802034080141000c28700002018090401e2098000080d20409040036
  | 6, 0, 7 => 0xd024100702a00d8000188f02410078286000020348e0200900d8000341b024100a80360000d118060241023580000817034060243860000205c0d0cc0c00d8000080d0180900c8c60000d188090401e22d80003406024270401360000d020050402a00d80022811018090400f600002034890241007980003406220100780360080d01836024030a1c00008870b40d030036
  | 6, 0, 8 => 0xd188090401e25d80000808024960400360000d018360242a00d8000080e0340602403600002254080241000d80003406250100782860000205c061141600d80000817018470040360009303406024100798000080d248100780360000221c0d0cc0900d800034082440904003600002034370241000d8000080d2400c04003600002034080241003d8000081701829014036
  | 6, 0, 9 => 0x2034360241c00d8000080d0480602403600002034452781000d80003406274570404f60004601810078771118000080d27009040036000020340826c1000d800008061140508403600002034360200500d8000080d0209a040036000020340c0409900d8000080d020090400360003f01810078770a18000080d018091a0036000020342406c0900d800260350080d020096
  | 6, 0, 10 => 0x2034a50241000d80000817020090880360000d134740401e0a18000080d23808014036000a40fc060241e0a1800018090401e28c0360007b11806024101118000080d2880c0400360000d14410078771418000080d0180905403600002284170180500d8002800d02057040036000020340927c1000d80000817034081dc03600046018090b01e1118001ec3f01809040286
  | 6, 0, 11 => 0xd018570401e2ad80205c0d0200900c28700002034aa2681000d800008082a410088036000060bc10078220a18000080d020a80400360007b0345102410141800000020341a030035000021b4060041e00d800008170343e02403600011018a70401e03d800144090401e0885060080d0182902403051c000d402034080407760000d018a60241004d8000080a0241e050506
  | 6, 0, 12 => 0x2034451f81000d8000081701808014036000020341b0241000d800034622c01007861600002034af0200900d8000080d0182302403600002068060242200d8000080d0d8082b80360000d018ad0401e25d8000344d0401e1dc2860000d0184509c100998000080d0181d024036000020341a0187700d8001ec0d0182f040286000350080802410089800034090401e2b0506
  | 6, 0, 13 => 0x20fc080241000d800008062d81007803600002018450142c00d8000080d018090940360000205c06014b500d8002d00d018090782860000d1880c0401e25d8000081707c0907803600002034240180900d800008b3020050400360000205cb20301e00d8001ec0d134090402860000d018570401e25d8000080d0241007003600002034652c41000d800134090401e088286
  | 6, 0, 14 => 0x2034080bc1000d80005c0d018270782660000203408040bb00d8171880a0241e00c28700002034080401600d8000d40d020090402a6000ba0340609c100798000081701845004036000020340c040b900d8000080d2e009040036000020341a1940c00d800008171140516403600018034060241e03d800034270401e16426600817018b7078030a1c000081702808024036
  | 6, 0, 15 => 0x11018090401e22d8000080d0183601403600002034c00200900d800018092fc10078446000020100d0200900d800008b306c0504003600002034050401c00d8000080d020b104003600002034081e81000d8000080d024102f8036000020341b0141000d800008170200b0240360000d02410078bd0a180000817020090140360000d018bc0bc100a1800008061140500c146
  | 6, 1, 0 => 0xd0182f0401e0a18000080d018362b80360000202410078c800d8000345102410078506034060a405040030a1c000081731c0602403600051318090401e141800018090401e3142860000d01810078c40a18000fc060241007828600002020101dc2200d8000080d02836024036000c31180602410079800034090401e3086160000d304090401e0a18000080d06c0c040036
  | 6, 1, 1 => 0xcd03406024100a18000340602410078cc6000021ec0d0680c00d800008170301e32c0360000205c062dc1e00d817034620241e0a05070000d134090401e0a18003280d0200904028600002034060241404d8003243f0180904028600002034651240900d8000080d0301e0505060000205c0d1940c00d8000084202005040036000020343602c0900d8000080d020a9040036
  | 6, 1, 2 => 0x20100d0180900d8000080d0d8081dc03600002034080242100d8000080d06cd204003600002034080245c00d800008d1024100780360000221c2d0280900d800008170340907003600002034300241000d800008060401e3400360000205c0d06c0900d8000080d33c080240360003f0180c0401e0a18000080d0d8091640360000205c0d020ce00d8000081703408014036
  | 6, 1, 3 => 0x205c0801403500002018a9040d300d8000080d068060300360080d0d808024030a1c000080d0183c02403600002034651240c00d8000fc06114090402860000205cd40200900d800008170180934c0360000205c450200500d80205c061140500c287000020d8080242200d8000fc060bc10078286
  | 7, 0, 0 => 0xdb034060a40904003700002034da0401e1dc50700002018090401e0880f7000d90080d03010078037000020340603010360037000791540d018090400370000d01810078190a80370000d0245b0401e0a8037000022c8090401e35c037000020188e0241e088037000023580d01809040037000ca0340603010078287000ca0fc06024100782870000d0184529809040037000350080d018090407d7000020340635409040037
  | 7, 0, 1 => 0x2034060301000c137000021540d02410164037000350080d01810078bb700002034060241000cdf7000021ec0d018090400f7000023780d0180907814700002254060401e1dc037008171d4060241e00c28800002034dd0401e164267000020346202009040037000020344b0401e1dc037000020340609c100782670000203445020101dc0370003503406024270401e700002034dc03010078037000021ec0d0188e024037
  | 7, 0, 2 => 0x350080d0182f0401e70000239c170340602403700002018960401e1dc037000020340602005040037000e60340602410078037000e50080d018090401e70000239017018050780370000228406350090400370000d018e3024100a80370000203406024100784f70000205c8a034060240370000205c0d018b10780370000205c060141e00c267000020340602410388037000e1034062b41007803700002034060401e380037
  | 7, 0, 3 => 0x237806030100784470000d01809040ed0a80370000004406024100780f6000021140802410088037000023780d02009040037000980d402034060787770000603010078220a803700002034063b0100780370003500817018090141e70000d0245c078590a80370000203406024eb0780370000203406030103a80370000203406024103a403700002368090401e0885070000205ce8018090780370000221c0d16809078037
  | 7, 0, 4 => 0x80d020101dc036000020340c0401e3d40370000203406024100789770000203406024f4078037000023cc0d194090400370000203429024101640370000203406024103c8037000021ec0d3680904050700002034060241e00cf170000205c0d1880c078037000020340606c09040037000022c80d030100780370000203406024103c0037000ef0080d018090780370000212c090401e08803700002034ee01809040037
  | 7, 0, 5 => 0x23ec0a024100780370000203406014102d4037000020340621009040037000021ec950180904003700002034fa01809078037000e10340615c10078037000023e458018090400370000203406114a9040037000021ec0d12c0904003700002034f802410078507000023dc0d194090400370000205c0d134090780370007b03406030100a80370000203406024100700370000d018093d81e0a8037000020341f02410078037
  | 7, 0, 6 => 0x2034650240c040037000980d4020180907822700002034063f80c040037000020b4180340602403700002034063f48e024037000020340612405078037000350088a03406024107000350080d018b10401e700002030100782232c037000021b40d0180c078037000020401e1dc59088037000020340837409040037000020340611c101dc03700002034452a010164037000023f01703406024037000ba0080d018dd0401e7
  | 7, 0, 7 => 0x20340a020090400370000205c0d018dd078267000980d4021ec0d018097000024080602410078037000000080802410088036000020350102009040037000ca034060bc100782870000203406114a704003700098400350080d0180970000203406040ff1dc037000021ec0d04077164037000023cc0d1140c040037000a00340615c100784f7000e10346203010078037000021ec0602496040037000020600d0181e1dc037
  | 7, 0, 8 => 0x2035080301007803700002034a80401e41c03700002034060241e0a014700002034060241e00d06700002034060241000d05700002034060301e084037000020189a0401e088037000020340641010078037000020184702410088037000350080d1880c0401e700002034060305c078037000020340640c090400370080d018b70401e00c28800806024010401e00c44800002034650241000c5070000205c5503406024037
  | 7, 0, 9 => 0xd0189d024100a80370000201809040ff088037000021ec0904059088037000021ec0d0189a0400370000243d0e0340602403700002434950180907803700002034090401e43003700002034060401e42c0370000203406354a8040037000020189b0401e08803700002034060241042803700002034060241000d09700002060060241e088037000020b417034061dc0370000d1180603010078037000350080d134090401e7
  | 7, 0, 10 => 0x2034064501007803700002160060301007803700002034080241000c287000023cc0a0401e1dc0370000d44c06024100a8037000021ec0d0189b0400370000244806024100784470000203406444090400370000205c0d0182902403700002034450301000c507000020607b03406024037000ca03406114090402870000221c170340c0780370000205c0d4040c078037000020344501410164037001100340615c10078037
  | 7, 0, 11 => 0xa0018570401e0880370011b0080d0180904003700002034090411a164037000020340611401040037000020340c0401e00d1970003500855034060241070000205c060787708803700002034622c010078037000020b417018090880370000203406024100791870000d01845040770a8037000020340645c09040037000023cc090401e458037000022900d0180907803700002034060241000d1570000203406030102d4037
  | 7, 0, 12 => 0x2018090401e488037000a01ec0d01857040037000ca0344d02410078287000020346502410164037000021ec0d48409040037000024340d018090780370000248006318090400370000205c7b034061dc0370011f0080d018090401e703462028090401e00c28800818034060241e00c288000024780602410078037000020340612447030037000433280d018090401e7000174740d018090780370000205c060241e470037
  | 7, 0, 13 => 0xd018090401e0a80f7008110180c00410078038000023cc7b0280904003700002034064a009040037000350080d0182902410700002018050401e00d277000023780611409040447000350080d4040c0401e70012603406024100780370012503406024100782870000611409040220a80370000203406031240780370000d0188e0241e0a80370000248c0d01809078037000023cc5f0280907803700035034060245c0782a7
  | 7, 0, 14 => 0x35008060401e1dc2270000205c0d0184501403700002034a70401e16403700002034450301016403700002018a90401e4700370000205c7b018090880370000203520018090400370000205c06030010780370000d0180915c100784f70082d05c0d0180900c28800002034064b00c0400370000205c0d4ac060240370007904406024100780f7000024a80d0180c040037000020340802405040037000024a40601410078037
  | 7, 0, 15 => 0x20188f02410078037001370080d01809040037001360080d019350401e700002034454d0090400370007b4cc0d01809040037000350087b0340604077700002035320241007803700002034064c409040037000022840d02410164037001000d40203406040777000020340802c09040037001300080d0180904003700002034060412f1dc0370000d4b80c0401e0a80370000205c0d0184533803700002034060241e4b4037
  | 7, 1, 0 => 0x20193b02410078447000ca034090401e164287000023cc0d02009040037000020340611409170037000021ec0d018a804003700095018090401e0a8037000790444b024100780370000d12c090401e0a80370000203406238e30240370000d11408024100a803700002018090402234c03700002018090401e4e80370000d368090401e0a850700002018a80401e08803700002034064e41007803700138034622c010078037
  | 7, 1, 1 => 0x350080d01845014107000020340602410500037000020353f0401e16403700002034060241e050507000350087b0180904022700006024960401e0a8037000020340904059360037000350093e0340602410700002034060401e4f40370000d118061140904003700006318090401e0a8037000024f00602410078037008171ec0d0180900c288001000d402018090402270000205c0d01865024037000020340611409084037
  | 7, 1, 2 => 0xa00353215c100780370000203406025480780370000205c0d01947078037000020347026810078037001460d4020340602410700002034062c010078617000025140d01809040037000020340625010078037000025100d0180904003700002034700241007803700002034060241000d43700002034080ec090400370000205c0d2a01e1640370000201845508090400370000203406504090780370000d0401e1dc590a8037
  | 7, 1, 3 => 0x20600602809078037000090401e164220a80370000d0189a0401e0a80370000228417034060240370000d01847024100a8037000021600615c1007803700002034061244502403700002034090401e5285070000203406030100784f7000025240d018090780370000205c0d018a70780370000205c0d01845030037000020249616c100780370000003408024100a8036000023cc170340c078037000021600611409040037
  | 7, 1, 4 => 0x20340653c09040037000025380d03010078037000350080d2a010078597001380080d02009040037000020340603010078977000022840d018d204003700002034060407700c8d700002034060401e0640370007b03409040590a80370000d0189b0401e0a803700018034060241e0a8037000350080d01865024107000020354d17c06024037000020340602410530037000020354b024101f403700002378090401e164447
  | 7, 1, 5 => 0x2034062f009040037000350080d0184503010700035008f30340c0401e70000203553018090400370000205c0d018093600370000205c060281e1dc0370000d368510241007850700002034060241e548037000020b4170180a024037000025440601410078037000ca05c0d01809078287000020fc060401e1dc0370000205cb20241e164037000020340611c1006403700002034621240c078037000020340602410540037
  | 7, 1, 6 => 0x2034091701e16403700002034060401e1dc61700002408060301007803700002018090402200c8d700035008a103406024107000020340602556078037000021ec0d068060240370000205c06114d402403700002034060302c078037000350080d019550241e70001703406078770a8037000022cc7b018050400370000205c060241e4580370000203406025540780370002d05c0d018090a80370000205c060241e32c037
  | 7, 1, 7 => 0x21ec3f018090400370000203406024f60780370000205c0d018093a80370000201847030100880370000d118090401e164037001000080d0180c0400370000205d5801809078037000f3028090401e0a8037000020345f0180c0780370000203406024103b4037000020340907859084037000000340609c1007826600002034060241055c03700006144c6024100780370000203408024101640370000203406374102d4267
  | 7, 1, 8 => 0x350080d01809040d87000020340657810078037000000081701845014036000020354b114090400370000205c7b0180a0240370000205c0d5740907803700002034090401e5700370000d018090401e56c0370000203406114b00400370000205cde01809078447000350080d03010078507000020355a024100780370000204406114050400370000203436114080240370001701809078220a8037000020355902410078037
  | 7, 1, 9 => 0x350080d0180904013700002034490241e16403700002034060241e58803700002034060241058403700002035011240c0780370000d018095805c0a80370000d018270401e1dc03700002060060240507803700035034060401e1dc2a70000205c0d0301e1640370000203409040b51640370000257c060241007803700002160090401e16403700002018090401e0886170000d0185102410078037000171ec0d018090a8037
  | 7, 1, 10 => 0x350080d01809040ea70000203406114090404f7000000080d0d80802403600002034a8040ea164037000020340802457040037008170180a0241e00c2880000d018a80401e0a80370080d018470301000c2880000231c0d01809040037000020344d1d0100780370000203406598b004003700002018090407d08803700165018090401e590037000020356302009040037000022903f01809078037000021ec0d01809040617
  | 7, 1, 11 => 0x7b0340602427040037000170344601809078037000351ec0d018090402a70000201810078bb0880370016c018090401e5ac037001000d40d018090402a7000020340615c100784f700002034060256a0780370000205c0d0180802403700006024270401e0880370000205c060141e1dc03700002034090405900d69700035018090401e0882a7000020b41701809014037000025a00d03010078037001670080d01809040037
  | 7, 1, 12 => 0x205c750180907803700002034060301e4b4037000025c00602410078037000020356f02410078037000025b80d018090400370000203408024101f4037000022280d018101dc03700002034065b4090400370000d0185102410078507000022cc0d02009040037000020344b024100780f7000020182f0401e088037000021ec0d018102ec037000020440629c1007803700002034060301e00c147000350080d03010078597
  | 7, 1, 13 => 0x350080d01808024107000020357501809078037000350080d018091701e7000024388a0340602403700002034620401e0640370000205c7b018090140370000203406114090b00370000203532030100780370000203406024105d003700002034065cc0907803700002034095c810078037001100440602410078037001710080d018090401e70000205c0d018092d40370000205c5801809078037000021ec0d0182f040037
  | 7, 1, 14 => 0xb3018050401e0a8037000021ec0d018b104003700002368c6024100785070000203406024100780f705c0d018620241e00c28800138034090401e30803700002034d502410164037000020340640cb1040037000020344d0401e1dc037000020345f01845024037000022280602410088037000690080d0200904003700002018b10401e08803700002034b00401e164037000350080d01809078217000020357603010078037
  | 7, 1, 15 => 0x2034090401e1644f700002134090401e088037000350097c034060241070000205c0d1140916403700002034065ec1e1dc0370017a0080d01809078037000023cd13028090400370003500817034060301e7000021880c0401e08803700002034700301007803700002034065e40904003700002034065040c0780370000203406024105e0037000020352e0301007803700817018090141e00c288001770340602410078287
  | 7, 2, 0 => 0x170180a0241e0a80370000d01847030100a803700002034062dc10078037000022540602410078037000020340c040ea164037000021ec0d13409040037000020340612445030037000023cc0d1240c07803700002034066049a0400370000203580030100780370003f018090401e0a803700002018095fc10078037000021ec0d1880c04003700002034065f8090400370000203406024105f4037000350080d018490241e7
  | 7, 2, 1 => 0x2034060241e00d857000020340661010078037000020340653c0c0400370000d018090401e0a8617000020340c0401e32c037000350080d0184e02410700002034060a4101dc0370000205c0d018b00780370000d0180c040ff0a8037000020180925810078037000022d00d01809078037000022cc0638c050400370000260c0d018090400370000d018090782a00d82700002035010401e0640370000d0184d02410078287
  | 7, 2, 2 => 0x203532114090400370000203406124010780370000205c0d018090784f7000020345f0241e16403700002034060241000d897000020340626810078037000020182902410088037000024040c0401e088037000020340638c0c0400370000d019880401e0a803700002034090b01e164037000020340961c1007850700002034061140900c14700002018c626c10078037000350080d11409040597000026180601410078037
  | 7, 2, 3 => 0x20340663c100782670000203406178090400370000d0242716c10078037000026380602410078037000021ec06040770880370000d018090bc1007828700002634090401e32c037000026300d0180904003700002034d52a0101640370018b2600203406024037000020353215c100780370080d1880503010078038000020347062810078037000020340626c10078037000021ec0d4040c040037001000080d02410164037
  | 7, 2, 4 => 0x2034060301065803700002034060401e65403700002034060401e650037000023900d018ce078037000000080d1940c04003600035008170340611409700002034701140904003700002034490301e16403700002034060241064c037000022cc0d06c090400370000203429020090400370000203406648100780370000201991024960780370000d018090401e6402870000d01851030100780370000203406114101d8037
  | 7, 2, 5 => 0x205c0638c090140370019c034620241007803700002034090785900c14700002034090401e2f403700002034060401e66c03700100008170340602403700002034066680904003700002034062f02f040037000353bc02034060241e700002018050401e6640370000203406194101dc0370007922811018090400370008a03406024100a8037000020184501410088037001980080d0180907803700002034060241065c037
  | 7, 2, 6 => 0x203406680100780370080d018450141000c2880000d188090401e0a050700002034062a01007803700002018090401e67c037000350080d018090b01e700002034060241e6780370000201865024100880370002e05c0d01809078037000022cc06238050780370000225462024100780370000205d130180a0240370000203406024100799d700002034061141006403700002035130180c040037000023cc0d0401e064037
  | 7, 2, 7 => 0x21ec0d2a0101640370003f018090401e00c287000023240d01809040037000020341b11409040037000020340668c09078037000350080d17c060241e70000203406024104bc037000020180910410078037000020340968810078037000020340602410684037000022a0100785908803700002034d402009040037000022840d018101dc03700002034060241034c037000020344502005040037000350090e034060241e7
  | 7, 2, 8 => 0x1a9034060241e0a8037000023cc7b0340c04003700002034061b809040037000ca034060401e1dc287001a80080d0180904003700002035a7018090780370005503406024100a8037000020344502410070037000020340669810078037000a0034060a4090400370000d018dd0401e0a826700002018450301008803700002034066941007803700002034062380c078037000023cc0c0401e0880370000d019a402410078287
  | 7, 2, 9 => 0x80d06c09040036000ca018090401e088287000350080d018490301e700002034066b810078037000020340611c05040037000026b40d018090400370000d018511140904003700002034066b00904003700046018090401e00c447000000080d02005040036000026ac0a02410078037000350081703409078597000026a80d018090781470000203406040773600370000203406024100a08d7000022840602410088037
  | 7, 2, 10 => 0x2034066c41007803700002254060301007803700002034090414c164037000ca1ec0d0180904028700011018090401e0a04470000203406040ea1dc0370000211806024100784470007504406024100780370000205c0d4c809078037000000080d024100700360000d018090401e1c40370080d018450301000c28800002034c10241007803700002034da03010078507000020340c0401e00db070000203406040776bc037
  | 7, 2, 11 => 0x2034e3024101640370000d0182f0401e00c2870000201809040ea0880370000203406025b5078037000980d402034060301e700002378060242c07844700002035b4018090400370000d144090401e00c50700002034060d8450240370000203410078191640370000d024103fc590a80370000203406024106cc037000022840d0200904003700002378060401e1dc4470000203406024106c80370000203410078192ec037
  | 7, 2, 12 => 0x2034065ccb107803700002034061701e1dc037000026dc0d018090408d70000d018570401e6d80370000216006024100784f7000000080d01836024036000020301007859088037000020348001809040037000021ecde01809040447000350080d02009040037000350080d01931024107000020340603010078037000020fc06024100780370000203451024100785070000205c0d1c009078037000354c00203406024107
  | 7, 2, 13 => 0x20340602410079bd700002018090401e31403700002035bc030100780370000d118060401e1dc037000020247e0401e08803700002034060401e310037000021ec0d0301016403700002034066ec100780370000205c0d024ea164037000026e80602410078037000020340607877084037000021080d02009040037000020b40d0180908403700002019b9024100780370000203406020101dc03700002034060241000db87
  | 7, 2, 14 => 0x20340602410079c17000021ec0d0180917003700002034061241e1dc0370000d1880c0401e00c2870000203406040b51dc03700002034060401e700037000020b4170340603003700002018080241008803700002018091701e0880370080d18809004100780380000203406025bf0780370000205c0d0181e0640370000d144090401e1640370001703406024ff0a803700002034062384502403700002034066f810078037
  | 7, 2, 15 => 0x225406114090400370000205c060301e0880370000201809040b50880370000d0fc0602410078287000790440629c100780370000d018090401e7080370000d018a70401e0a803700002034060401e2ec03700002034da11409040507000023cc0a03010078037000350080d024103a85970000d134090401e00c287000351e411018090401e70000203409041961640370000205c0d018e3024037000021ec0d01809084037
  | 7, 3, 0 => 0x980d40203406114097000022cc060401e058037000020344504077164037000021ec0d018490240370000221c2d0340602403700002034090401e71403700002034061bc090780370000203406710090780370000205c7b034060300370000203513024101640370000205c0d0180970c0370080d018080241000c28800002034066281007803700002018490241e088037000350080d0245b0401e700002034060bc10078037
  | 7, 3, 1 => 0xca0080d020090400370080d018097241e00c288000023243f01809040037000984000203406024037000021140904059088037000020348e0241e1640370000d018290241000c2870000203406024107200370000203406025c707803700002034062c41007803700817034060301e00c288000023700a0241007803700002560060401e1d80370000201809041c60880370001703406144090780370000d1180602410078447
  | 7, 3, 2 => 0x350080d73c060241e700002028090401e3d40370000d018090401e739cd70000205c0d44c0602403700002018dd258100782670000205c62028090780370000203408024101dc037000020344d02410078037000020346211c0c040037001cc0d40203406024107000021ec0d019cb0400370000205c0d018330240370000203406024107280370000203406598090400370000239c1803406024037000022840d06c09040037
  | 7, 3, 3 => 0x23340d018090400370000205c0611409088037000350080d0189d0241070000203490018090400370000203406238450140370000203406025d3078037000023cc0a2c410078037000023cc0a1140904003700002034450241074803700002034060257b078037000027440d0180904003700002254090401e164037000a00340611457040037000020340c0401e7400370000205c0d018451dc03700817034620241e00c508
  | 7, 3, 4 => 0x2018452a4100880370000203406114a8040037000000fc06024100782860000261806004100780370000205c060241e058037000020344702410164037000020fc06030100780370000221c1702809078037000020350111c0c04003700002034060b01e1dc03700002034060301000c8d700002034060241e7580370080d018ad0041007803800002034090401e755d470000203406014101f4037000020180a0241e084037
  | 7, 3, 5 => 0x20b41703409164037000021ec0d018090b003700002034060241026403700002034067681007803700002034a8030100780370080d018570041007803800002018090b01e0880370000205c95018090780370000205c0d019d90240370000205c0d1140802403700058018090401e0a803700817034061140900c288000020345f0181e1dc0370000205c0d36809078507001d80080d75c090401e70000205c060280c078037
  | 7, 3, 6 => 0x20340677c10078037000024f80d01809040037001de0346202410078037000020340802410070037000020341102009040037000020340677449024037000020340c0401e7700370000203406030101f403700002034061241e0640370080d07c090401e00c2880000d0187a15c1007803700002035db024100780370000217c060241e0880370080d1880c004100780380000205c0d07877164037000020340629c100780f7
  | 7, 3, 7 => 0x20fc060bc100780370000205c7b034091640370000203409278100780370000003451024100785060000205c09078590880370000205c0d01847024037000021c0090401e00c4470080d018090b01e00c288000350080d12c090401e700002034060241078803700002018090141e0840370003503406030100782a700002035e101809078037000020340602410780037000000081703408024036000021ec0d17c06024037
  | 7, 3, 8 => 0x20340679c1007803700002034060d80802403700002034a80401e16403700002035e6024100780370000d018b00401e0a8037000021ec0d018490300370000203406288090400370000205c060140c07803700002034067100c07803700000034060bc10078286000022cc06114050400370080d01809078030a1068001e5034060401e79003700811018050301007803800002018490301e08803700002034060241078c037
  | 7, 3, 9 => 0x2019390401e088037000024c8090401e088037000c3008de018090401e7000000080d0680602403600002034090401e7a8037000350080d01809040ff70000203406024107a40370000205c0602845024037000023cc17028090780370080d018490301e00c288000023cc0d11c0c0400370003500818034060241e7000020fc0611409040037000023cc0d0301007803700002035320401e1dc03700002035e80401e2ec037
  | 7, 3, 10 => 0x21080d018090400370003503406114090402a7000020180a0242c07803700002034103a8771640370000d018092fc100780370000205c0d018a80780370000d018570401e0a026700002035ae0401e164037000000344d02410078286000026b40d02410164037000021ec0d1940c04003700002035eb01809040037000021ec0d4c809040037000020344d03010078037000020fc4d0241007803700002034060a405040037
  | 7, 3, 11 => 0x205cb201809078037000020340638c101dc037000020340c0401e164037000020fc090401e1640370000205c0611409014037000020340c0401e2ec03700002024103a85908803700002034061142f04003700002034096d41e1640370000203406024107b40370000203406114102ec037000022cc050401e1640370000203406114100580370000203406024106bc037000020340611c0104003700002035ec02410078037
  | 7, 3, 12 => 0x2035f002009040037000020355a0401e1dc03700002018e3024100880370000203406114b104003700002018090401e7bc0370000205d580181e1dc037000020344d0bc1007803700002034061147a04003700002018090401e7b8447000021ec0d0181006403700002034091f810078037000021ec0d018640400370000205c0a0241e164037000021b40d01809078037000020344703010164037000020181007819088037
  | 7, 3, 13 => 0x203410078bb1640370000205c3f0180907803700002035f4024100780370000203406030107800370000205c0d019f307803700035034090401e1642a7000021ec0603010088037000021c81703406024037000020344d11409040037000020340677449030037000021ec0d06c0904003700002018090401e7c803700002018090142c07803700002034090407d16403700002034090401e7c4037000022cc1701805078037
  | 7, 3, 14 => 0x87b034060301000c28800002034061940c0400370000203513018101dc0370000203408024100880370000203406024102e40370000205c090141e16403700002034062a0103a80370000203406025c907803700002035f602410078037000020342f0401e1640370000203406124470240370000d019f5024100780370000203406300450240370000205c0d01847030037000020341a01865024037000022840d01805040037
  | 7, 3, 15 => 0x2018450407708803700002034062381e1dc0370003505c0d018090782a7000020345f44c060240370000203406024107e40370000244c06024100880370000203409041c816403700002034b10401e16403700002034060241000df870000205c060240107803700002035011140c0400370000205c0d018091f4037000024a80d0180904003700002284b30180504003700002034067dc09040037000020340602410718037
  | 7, 4, 0 => 0x205c0d0182f07803700002034061d0100780370000205c0d0181e2ec037000022840d0180c040037
  | 8, 0, 0 => 0xd018090401e1642a00e000008063740925810078038000020340603010078031120000080d018090401e7400380000203406144090401e00e0000080d019870301007803800002034060249b0401e00e0000000203406024100784f700002034060249a0401e00e0000000205c0d01845024037000022280d044060241000e0000080d04406114090400380013803406024100782a00e0000080d018090401e73803800002034090401e1dc5900e0000080d0180c0401e064038
  | 8, 0, 1 => 0x3532802034060241007a0001e40d04406024100780380000040002034060241000dc00000020345f0180907803700002034060401e1dc0309a0000080d0188e024050780380013803406188090401e00e0000080d018090401e7b8038000000080d018090b01e00dc007e8021ec0d01809040038000000d4020340611409041c002800d0180915c100780380000205c0d018090787700e000008de034062681007803800002018090401e0896b00e0003280205c0d01809078038
  | 8, 0, 2 => 0x21ec0d018090400309a000008062a4090401e088038000021ec55034060241000e0000080d018a802410078038000020340602410079fc00e0000087b03406024d20400380080d0180a024100780309a4000000205c0d0241e16403700002018090401e0880309a0000080d018090401e00c0f80000203411024100785900e0000080d36806114090400380000203406025fb0401e00e0000d4020340602410078778000020340602410079b600e00003406024570401e0a8038
  | 8, 0, 3 => 0x205c0d044060241e00e0000080d0180c0401e0a8038000000080d0180907803051c00670020340602410078038001360080d018090401e00e000000350080d024100785970000203406030100782200e0000080d019d702410078038000020340602410079e400e00079402034060401e1dc03800002034da02410078031420000080d018090401e770038000a00080d0180c0401e00e0000080d7a00602410078038000000080d018490301e00dc002cc0d018090401e0a8038
  | 8, 0, 4 => 0x350080d044060241007a0000080d018090401e00dff8001fe0d402034060241007a0000080d7c00611409040038001770080d018090401e00e0001e402018090401e0880380000263406024100782200e000008b3018090141007803800002034da024100785900e00000986034060241007803800035009fd034060241007a000000020353202410078037000020340602410078281420001e402034060401e1dc038000980d402034060241e00e0000080d018090401e754038
  | 8, 0, 5 => 0xa00080d018570401e00e0000000d01809040ff0a8037000350080d800060241007a000280020340611409040038000021ec0d018650241000e0000000203409040ea1640370000203406134090401e00e000000790440602410078037000020340611c090301000e0000080d01862030100780380013800895018090401e00e0000080d1880a02410078038000000d40205c0d01809079c0000002034700241007803700002034062740915c1000e0001e4021ec0d01809040038
  | 8, 0, 6 => 0x20340602410078bb00e0000080d018090401e058038000026ac0d018090401e00e000008a11ec0d01809040038000000080d018e30241000dc000080d80406024100780380000203406114090402a00e0000d402034060401e1dc0380000203406024100799900e00003406024100782a00c2680000d0180915c10078030a20000d40203406025350401e80000203406114090402200e00000817034da01809078038000000080d018100781900dc00008de0340603010078038
  | 8, 0, 7 => 0x3406144090401e00dc000080d01809258100780380000203406024100799000e0000d4021ec0d01809040038002030080d018090401e00e0000087b03406024103600380000203406024ad0401e00e000400350080d018090400380000203602018090401e00e0000080d2540602410078038000000087b034060301000dc000080d018090bc100780380003500806024100782200e0000080d0180a030100780380000000806030100782200dc000080d4040603010078038
  | 8, 0, 8 => 0x23780d018450241000e0000080d02410078590a803800002034620240c0401e00e0000000203406274090400370007903406024100782a00e0000080d0241007859088038001d80080d018090401e00e0000d4020340602410078448000000080d018090419600dc000080d01862114090400380000203604018090401e00e000034063740909c100780380000203406024b10401e00e00028002034090401e16403800002034061e8090401e00e0000080d0180c0401e00c288
  | 8, 0, 9 => 0x23cc0d028090401e00e0000000201845024100880370000203501018450241000e000000020340623809078037000ca0080d018100787700e0000080d018a80401e164038000a000817034060241e00e0000080d019a402410078038000026180d0180c0401e00e000818020340602410078038002050080d018090401e00e0000000203406114101dc037000020346202410078031420000080d018050301007803800002018090401e0891c00e000000020351301809040037
  | 8, 0, 10 => 0x3528002034060241007a000328021ec0d01809040038000020440602410078031120000080d018450241000c28800002018090401e1dc2200e0000080d01a0702410078038000000080d368090401e141c000081703406168090780380000203462024100785900e00032802018090401e0880380000205c0d018090782a00e0000080d40409030100780380000205c0d018090782200e000008f30340603010078038000000080d018090401e03dc000080d0180a11409040038
  | 8, 0, 11 => 0x260350080d01809079c020340602410078030a2089000430080d018090401e00e0000000203410078771640370000000806024960401e00dc000080d3700602410078038000350080d018090401e08a000008de034090401e164038000d90080d018090401e00e0000d40d018090401e0a8038000021ec0d018090407700e0000080d018090401e5ac03800002034090401e165d000e000000022540602410078037000000080d114080241000dc000000d0180c0401e0a8037
  | 8, 0, 12 => 0x20340602410078f500e0004e0020340602410078618000020340a024100785900e000008170340618809078038000020340615c050401e00e000000020241007859088037000000080d0189a0401e00dc000080d404090401e164038000022c80d018090401e00e000000020340611c09040037000028240d018090401e00e0000080d01845024050400380000205c0d018090782100e000000000080d020090400360000203406024270401e00e0004e0020340603010078038
  | 8, 0, 13 => 0x82d05c0d0180900dc000080d018090401e590038000022cc0d018050401e00e000008f3034062c410078038000023cc0d018450241000e0000080d018a9024100780380000203411018100787700e000008173780d018090780380000203406030ad0401e00e00000806024100782232c03800002034060401e1dc0382a0000080d018090401e35c038000025600d018100787700e000000021ec0d024101640370000203406030100785900e000000020340626c10078037
  | 8, 0, 14 => 0x221c17034060241e00e000008170350101809078038000020340615c0c0401e00e0000080d0fc06024100780380000204406024100782200e000000023cc0a024100780370000203508018090401e00e0000080d018450240c040038000023cc0d0240c0401e00e0000090e0341101809078038000350080d018620241007a000000a00340615c1007803700002034090401e164030a20000080d2a0090401e1640380000000817034060787700dc001e40203406024100780f8
  | 8, 0, 15 => 0x80d018a80401e00dc0203411018090401e00c28900002034060241007a0b00e0000d40203406374090401e8000022cc0d0180c0401e00e0000080d02410079d5164038000020340602410078034660000080d024050401e164038000000d402034060401e1ddc0079402034060241007803800000008171ec0d0180900dc001e4020344b0241007803800002034060401e1dc7600e0000087b03411018090400380000205c0d0180a0241e00e0000000205c060241e088037
  | 8, 1, 0 => 0x350080d018090401e0a20000081703406024ce0780380000205c0d018090141e00e0000080d0240c0401e1640380000d4b806024100782a00e0000080d0184502410164038000023cc0d024100785900e0000080d0180983010078038000000d4021ec0d01809041c000080d368060401e1dc038000350080d0180a0241007a0000080d6340602410078038000000d402018090401e089c000d40203501018090401e80000203406024010401e00e00000817034060241e00c288
  | 8, 1, 1 => 0x80d044060240c0401e00e40000002034060241000c8d7000028340d018090401e00e0000d40203406024050401e8000023cc17034060241e00e0000080d3a00602410078038001360d402034060241007a000000022cc0601410078037000350080d019d70241007a0000080d018450245704003800002034f8018090401e00e0021d40d018090401e00c289000020340658c450241000e0000087b034da018090400380000203406024100790700e000008da018090401e088038
  | 8, 1, 2 => 0x20340602410078037360003280d018090401e00c288000350080d018090301007a0000000203406024101f4037002100d402034060241007a00083c02034060241007803800035008f3034060241007a00038402034060241007803800000008170180a0241e00dc000080d018090401e838038000000080d018470301000dc000080d01845024101f40380000205c0d018090301e00e000008110180a02410078038000022cc0d018450241000e000000020fc0602410078037
  | 8, 1, 3 => 0xa00087b034060241000e000008b3034090401e164038000354e002034060241007a0000000205c0602405078037000a000806024100782200e0000081101809014100780380000203406024100791c00e00000002034060bc100780370000205c0d018090785900e0000080d0181007877088038000000080d01810078bb00dc0000817034060241e00c148000350080d018090401e1420000080d024570401e164038000a00080d018100787700e0000003503406024100782a7
  | 8, 1, 4 => 0xd0440602410078030a20000080d018450a409040038000022cc17034060241e00e0000080d018620401e1dc038000020340615c100780309a000000020344d0241007803700002034064c8090401e00e0000080d018090401e00e088000000080d1880c0401e00dc005b002018090401e0880380000205c0d0180915c1e00e0000087b0340602410088038000000080d018b10401e00dc000080d0180c00410078038000025a00d018090401e00e000008de018090401e00c448
  | 8, 1, 5 => 0x20340602410078cb00e000008a12cc0d018090400380000203406124090301e00e0000080d0180a0401e1dc03800000008060401e1dc2200dc000080d404060401e1dc038000022c80d024100785900e0000080d018090401e848038000028440d018090401e00e0000080d01809040ea164038000000080d018290241000dc00000020350103010078037000021ec0d018620241000e0002800203532024100780380000201862024100782200e0000080d0187002410078038
  | 8, 1, 6 => 0x80d018450141000dc000087b0340602809040038000000087b018090402200dc000087b035010180904003800002034060401e1dc030a20007f80203406024100780380021400817034060241e00e0000080d17c0602809078038000020180a024100782200e00000901018090401e088038000025600d018090401e00e000000021ec0d018101dc0370000203406114d40241000e0000080d024100785935c0380000203406024100780384e0000080d018090401e458038
  | 8, 1, 7 => 0x80d018450301000dc00000023cc0d030100780370000203406025350401e00e00000002034a80401e1640370000203406024100787600e000008e405c0d018090780380000203406014100787700e0000087b034060241000c288000000080d018650241000dc00008a1034061140904003800002034060258f0401e00e00203406028090401e00c28900002018090401e088030a20008540203406024100780380080d01862024050401e00e4000080d7a0060401e1dc038
  | 8, 1, 8 => 0x23cc06024100782200e0000080d024100785941c0380080d0180901410078030a2400000020340602410360037000de03406024100782a00e0000080d0180c0401e1dc038000003280d018090401e0a1c000080d018090401e064038000ca0080d0180c0401e00e000328020fc0602410078038000023cc0d018100787700e0000087b0340602405040038001380080d018b00401e00e000000022840d01809040037000021d40d018090401e00e00000806024050401e088038
  | 8, 1, 9 => 0x80d018090782100dc00000020340602009040037000000080d018091701e00dc0000929034060241007803800002034060401e1dc5900e00032802034060bc100780380080d0180903010078030a24000080d01810078772ec038000000080d030100785900dc000080d0184502009040038000020340602410078036c20000087b034060240c040038000000080d01809040ea00dc00008060240c0401e088038000023dc7b034060241000e000008f31ec0d01809040038
  | 8, 1, 10 => 0xca0080d024100785900e000008b31ec0d01809040038000022cc06024100782200e0000080d44c0602809040038000000080d114090405900dc000080d018e302405040038000023cc06028090401e00e000008b3034060401e1dc038000ca0080d134090401e00e0000000203406124090780370000000817034060301e00dc000080d6f00602410078038000021ec0d018090405900e0000080d01845024101dc038000ca0080d018450241000e000008060241007859088038
  | 9, 0, 0 => 0x80d0180915c100780380080d018090401e1640384e00203406024100780380000d018090401e0a80370080d0180903010078038008f303406024100780380080d01809014100780380080d018090401e00c288000021ec0d018090400370080d0180a0241007803800002018090401e0880370080d40406024100780380080d018dd0241007803800002034060401e1dc037008de03406024100780380080d0186202410078038
  | 9, 0, 1 => 0x80d018090401e0880380000205c0d018090780370080d044060241007803800002034090401e1640370080d018090401e1dc0383280203406024100780380000203406114090400370d4020340602410078038000020340603010078037008b30340602410078038
  | 10, 0, 0 => 0x20340602410078037
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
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
  | 0, 0 => 0x3ffffffff807800ff000ffe1fe001ffc3fc000007f8000000ff00001fe0003fffffffffffffffffffffffffffffffc00000000007fff000000001ffffffffc00000000000000000000001fe0003ffffffff80000000000
  | 0, 1 => 0xffffffffe000000000000000000ffffffcffffffff9fffc0007ffff8000fffff0001fe000000003fc0000007f80ff0001980000003300000007f8000ff0000001fe0000003fc3f0007f87f8c00ff0ff19fe000330003fe8660007fd0ff
  | 0, 2 => 0x1fffffe1bffffffc37ffffffff00ffffffe01ffffc03fff800798180000f30300000003fffffc37800000000000ff999ff5ff7800000000000000f0f0cf0dfffe19f9ffc0000000000000fffff0000000003c3c33c37f8786786ff0
  | 0, 3 => 0xf001fe0000003fc0000007f871cccccaccb599995996b300007e7867e7ffcf0cfffff9fffccfffc01799fff802f000001fe001ff43fc003fe87f8000fff0cfcffffe19f9ffffffffffff807ffffff00fe000000000000007fffff86f00
  | 0, 4 => 0xfffe00000000003fc3fc60007e000ff0ff18000000000000007ff867ffffcf0cfcfffe0003ffc33ffffff867fffff0001e1e19e1bff3c33ffff87fff00000fffe00001fffc03fff800000790000000f2000000000003fc0000007f80ff
  | 0, 5 => 0xfc001fe1fe3003fc3fc6007800000000001ffffffffc0038e7fffffe7fffffffcfffe0003fffffc37f8786786ff00000000000003ffc33f3f800000ffffffffe000000003fc3fe000000000ccffaffbc01fffc0000000000000000000
  | 0, 6 => 0x198001ff4330003fe8000000fcf0cfffff9e19fffffc000000000000ffffffffffe0003ffc33f3ffe7867e7ffc0001fe001f9c3fc003f387f800000000ff0000001fe03ffc007ffffffff00000000000000330003fe8660007fd0cc
  | 0, 7 => 0x1ffffe0003ffffc000000000ff000ffe1fe001ffc3fc0007e7867e7ffff0cfffffe0003f3ffbffffe7ff7fffff000000000000330003fe8007fffcc000ffa000000000000000000007fd000000ffa1fe1ff3ffffffff80000000000
  | 0, 8 => 0xe3999995ff6b3332bfed7fffff000000001ffffe0000003fe667fd7fdeccffaffbdfe0003ffffc000000000000000001fffffffffffffffffff8000fffffffa1fffffff43fc000007f8000000ff00001fe0003f3c33f3ffe7867e7fff
  | 0, 9 => 0xfffe01fe1fe3000000000000000cc000cca1fe001ffc3ffc007f8007ff0ff000ffe000000330003fe8660000000fff001fe0000003fc003ff87f8000fc000ffe1f8001ffc3fc000787867feff0f0cffdffe0003f3c33fff80000000000
  | 0, 10 => 0xfc000000000003fc3fc6000000cc000ffa1fe001ff43fc38e000000000fffffccb401fffffffff32d000000000000fc001fe1fe3003fc0000000000ffffffffe00001fffffffff800000000ff000ffe001e003fc003ff800000000000
  | 0, 11 => 0x1ffe19e1bfffc33c37ff8000000000001fe00199400038e000000000fcfcefcfe000003fffffffff8786786ffff001fe001ffc000003fc07f8000ff000f0c1fe001e183fc3ff807ff800f00fff001e00000003fc00007ffff8000ff
  | 0, 12 => 0xf00001ffe003ffc003ff80007fc00ff0ff1801fe1fe33fc0007f8006650ff000cca1fe1c0003fc3fc4007f87f88ffffc1fffe001f3fffc003e007800000000001fe001ffc003fffff8007ff000000000001e00000003fc07f8007ff000
  | 0, 13 => 0x1fffffe1bffc003c307f8000cc000cca1fe0019943300007ffffffeffffffffdffe000333fe80007ffff8000ff000001fe00003ffffc000007800ff000ffe1fe001e183fffffe60007fd0ffffffffffffffc0c3cc00001879800000
  | 0, 14 => 0xf03ffe01e01cffc03c039800000ff00f0001fe01e000003ffffffff8000fffff0001fe000000003fc0000007f8000fffffffffe1bc000000000007fcfffffffffffffffffffc0007ffffffffff00f00e7ffe003fc003ff87f8000000ff
  | 0, 15 => 0x1f9e19f9ffffc33f3ffe780000000ffe000001ffc3ffc01998028021330050042000003300000007ffff8000ff0e39fffff996bfffff32d7fffff00ff0ff1801fe1fe33ffffffffff8000fffffffffffffff33febfef00000000000
  | 1, 0 => 0xf001fffffffffffffffffff8000ff000ffa000001fe03fc0007f8007ff0cc000ffa1fe1ff333febfef667fd7fde00f03e01fe1fe33fc03c039ff8000fffff000000001fffc00000660006650cc000ffa1fe1c03fffc332c7fff86658ff
  | 1, 1 => 0x1ffffe0003fc000000000000f0ffcf0dfe1ff9e1bffc38e7ffffe65a000000000000003ffc33f3f80000000000fffffe00000000000000000071cccccaccb5fffff996b303ff807ff800fff000ffe1fe1f83fc03c039807f87f8c00
  | 1, 2 => 0xfffe00001fe0000000000000000fffff000001fe00003fc0007f8000000fffff0001fe1f8003fc3fc6000007f80000001fffffffffffffffff80001f0000fff060001ffe0ffffff800000000cc000ffa0001f83fffc3fee7fff87fdcff
  | 1, 3 => 0x198001ff4000003fc07ff80000000ff0000001fe03fc3fe66665665accffaffbd980003fc003fe87f8006650ff0fc001fe1fe3000003fc07f87e000ff0ff1801fe00003fffff807ff99af00fff335e000003c3c33c37fffffffffff
  | 1, 4 => 0xfc001fe0000003fc3fc67fffff00000000199ff5ff7800000660007fd0ff000ffe1fe0003fffffc37ffffff86ff0ffffffffe000000003fffff8000ccffaffa199ff5ff43fc3fe7ffffffdefffffffbdfffffc03fc3fc67ffffffffff
  | 1, 5 => 0x3f3c33fff80000000f00ff1801e01fe33fc00000000000000000ff00000003ffffffff807ff800ffffffe01fe0000000000000000000cc000ffa1980019943fffff807f87fff00ff0fffffe1ffc03ffffc7807ffff8fff
  | 1, 6 => 0xfc001fe0000003fc00007ff81f00ff000e601fe001cffc3fe667fd7fdeccccaccb5980003fffffc37ffffff86f000fc1ffffffe33ffffffc67f87fffffff001fffffe003ffc000007f87f8000ff0ff01fe1f8000003fc0007f87f8cff
  | 1, 7 => 0xfffe00000000003fc0000007fff00fff005e01ffe00bc003ff807ff800f00fff001ffe1ff333febfef667fd7fdeccf001fe00001c3fc00003800781fff00f00e7ffffffffffc0007f8007ff0cc000cca1fe0003fc0000007f8007fd0ff
  | 1, 8 => 0xf007ffffe0087ffffc010ff8000fffff0001fe0000003fffff800007fff00000ffffffe07ffc03c039ff8078073fffffe00001ffffffffffffff87ffffffffffe01ffe003fffc007f8007ff0ff0000000000003f3ffbc37fe7ff786fff
  | 1, 9 => 0x1f9e19e1bff3c33c37ff800000ff0f01801fe1e033fc38e7ffffe65afffffccb401fffc00000000000000000fff00000001ffc000003ff8007ffffffffffffffffffffc0038e7ffffe65afffffccb599e00003fffff8007fffff000
  | 1, 10 => 0x1ffe000003ffc0000007fc00ff0ff19fffffff7bfc3ffe67ffffdfccfffffbffe000333fe8000667fd0000ff0ff800001ff7800003fef00070000ff0cc1001fe19823fc3ffff800000fff000001ffe1f83fc03ffc67f807ff8c00
  | 1, 11 => 0xff999995996800000000007ffffffffffffffffe0003ffffffffffffff00ff0ff19ffe003fffffff87f8007ff0ffffff99ff5ff7bffffffffffffffffffffffffe001ffc3fc3ff807ff800ffffffffffffe38c00000cd28000019a500
  | 1, 12 => 0xe3999995996bffffff3fe67fff000000001ffffffffc00000000007fffffffffffffe1f83fffffff7fffffffefff0e3999ff5996b33feb32d7f87fcfffffffbd99995996b33fff800007f80fffffffffffe07ffc03ffffff807807300
  | 1, 13 => 0x1e1e19e1bffffffffff807fcffffaffbdffff5ff7bfc38e7fe657ffaccccaccb5fe1f8003fc3fc0007f87f8cff0001e1ff9e1bfc3c33c37f807ffccfffccbf99fff997f3038e7fe67e67bccccaccb5980003fffc00007fff80000ff
  | 1, 14 => 0xfe39fffffffebfffffffd7f8000ffffff0dfe1e19e1bffc3ff80000000f00000001e000003c3c33c37f8786786ffff001fffffffc3fffffff87f871c00000000199995996800000787fe786f000000000001ffc00000000667ffe65f00
  | 1, 15 => 0xe39fffffffff3332b32d7f871cccccaccb599995ff6b3038e7e7ff7e7ffcffefcfffe1c70000000007fffffe7f00f000000000003fffffff8000000fff0cffdfffe19ffbffc38e667fd665afffffccb5fffffffc003ff87f8007ff0ff
  | 2, 0 => 0xfc001fe0003003fc000600000000000000000000000000000660007fd000000000000000000003fc0007f87f80ff0e3999ff5ff6b33febfed7f8000000000001ffffe0003ffff07fff87ffcffff0fff9fe1c733332b32d7ffffffffff
  | 2, 1 => 0xe39f9f9df9ffffffff3ffe0000f0f0cf0dffffffe1bfc00007ff86786fffffff0dffe1ffc03ffc007807ffffff00f03ffe01e01cffc03c03980071cccffaccb599995996b3038e667fd665a00000000001ff80000000007fff87ffc00
  | 2, 2 => 0x1980019943300033287fffff00ffffffe01ffffffc03c01998028021000000000001f8003fc3fc6007f87f8cff0e39ff995996bff32b32d7ffffffffffffffffffe0000003fe667fd0000ccffaffbdfffffc03fc00007ffffffffff
  | 2, 3 => 0x3ffffffffff8000fffff001fffffe0003fffff800000000ffffff0de001f8000003fc6000007f8c00f0066600a0087ffffffffff87ffccfffccbf99995996b33c007fffffff000000000001ffffffffffc600000000000
  | 2, 4 => 0xfc1ffffffe3000000000007fff000000001fffffffc003fff807f87f8cffffffffe000003c3c33ff7f8786786ff00001e1ff9e1bffffffc37ffffff00ffffffe00001fffc03c007f8007ff0ff000cca1fe1c73fffff32d7fe65665aff
  | 2, 5 => 0xe39ff99f996bff33f32d667800ffffffffffe001ffc3fffff8787980100f0f30020001c7000000000666657fda000e39ff995f9ebff32bf3d7f871cfffffffb5fffffff6bfc3f0007f87f8cfffffff19fe1c73fffff32d667fd665aff
  | 2, 6 => 0xe39fffffffffffffffffff87e000ff0ff19ffffffffffc00000000000000ff0ff19ffe003fc003ff8660007fd0fffffe000000003fffff32d00780000000ff01fe001ffc3fc38e66665665accffaffbdfe1c733332b32d7ffffffffcc
  | 2, 7 => 0xffe01ffffe3c03fc3fc67f871c000000001ffffffffc03c0fff8078073ff00f0000000003ffffc0007fff80000ffffffffffffffffc0000007fffff00000ffe000001fffc003f0000007f8c00000ff19fffffffc003ff87ffffffffff
  | 2, 8 => 0xfc001fe1fe3003fc3c067f87fcccffaffbdffffffffffc38e7f8006650fffffccb5fe1c73fffffffffffffe65aff0e3999995ff6800000000000000fffff000199ff40003fc00078786786ff0f0cf0dfffe00ccccd4cd299802802133
  | 2, 9 => 0xe3999995996b3332b32d7ff800fffffffe1ffffe0003fc38e7ffe77e7ffffcefcfffe1c7333fff32d667ffe65accf007fe00bffc7fc017ff8ff800000000000001ffe003c00000000000000ffffffffe000003ffc33ffff8786786fff
  | 2, 10 => 0xf1c6000006694cccd4cd2998000f0f0cf0dfe1e19ffffc000078786786ff0ffcffdffe00000000000078786786f000e39ff995ff6bff32bfed7fffff000f30f20001e61e40003f07ffffff8cfffff0001fe1fff3332b32d667ffe65fcc
  | 2, 11 => 0x1ffffe01cfffffc0007f87e000000000001fe1fe33ffc007f8007860ff000ffe1fe1fffffffc03f807ff800f000001ffffffffc000000007ff800ff00fffe1fe01fffc3ffc007f8007fffff000ffe1ffe07fffffc039fffff8073ff
  | 2, 12 => 0xfff99fff997fffffffffff87fcccccaffb599ff5ff7bfc0007fffffffffffff0001fe0003ffffc000000000000fffffffffffffff33febfef7fffffffffffffe000001e43fc38e66665665accfffccbf981c73fffffffffe7e77e7fff
  | 2, 13 => 0xf001fe001fe03fc003ff87f87fc000000001fffffff7800000660006650cc000ffa199fffc00003ffffffffffff00fffe00000000000003fff800000f0ffff0dfe1e19e1bfc03ffe67ffe65f00000000001ff83fffffffe7fffffffcff
  | 2, 14 => 0xffffffffe0003ffffffff807fe0ffff0fff801fe1fe33fc0007fffe786fffffcf0dfffe38c00cd4cd28019a99a5000001e1ff9ffbfc3ff3ff7fff800ff000ffe000001fe0000000007ff800fffffffffffe0003ffffc0007ffff8000ff
  | 2, 15 => 0x1ffffe000003fc00000007fcccffaffbd98001ff43fc38e666657fdaccccaccb5981c733332b32d7ffffe65aff0001ffe1fe1bfffc3fc37f80000fffffffffffffffffffc3fe667fd665accffaffbdffe000cc00001019800002000
  | 3, 0 => 0xffffffffffffc00003fc07f8000fffffff01ffffffe03fffff80000079000000000000000003fc0000007f87f80ff0e3801fe19823fffff32d7f8000ffffffffe000000000003fe667fd7fdeccffaccb5ffff83fc003ff87fff87ffcff
  | 3, 1 => 0xffffffffffffc03fc3fc6000000fffff0001ffffe0003fffffff8007fffff000fffffe1ff3ffffffef7ffffe65aff0e39f9f9df9ffffffffffff800000000ff00000000003fc38e00000000000000000000000003fc3fc6000007f80ff
  | 3, 2 => 0xfff99995997f3332b32fe6071cfffffccb599995996b33c007f8078070ff00f00e001e07ffc03c039ff8000070000e3999995996b3332bfffe607e000ff0ff1801fe1fe33fc0007fffff86ff0ffcf0dffe000000000000000000000ff
  | 3, 3 => 0xfffe00001fe3000003fff807fff0f0f30f20000001e403fffffffffffff00000000001fffffc0000007fffffffffffffffe01e01fffc03c03f8007fcfffffffbd99ff5ff7bffc0f8000000730000000e6000003fffffc37fffffffffff
  | 3, 4 => 0x3ffc33c378007e000ff0ff1801fe1fe33fc3ff807f87f8c00fffff1fffffffffffffffff8007ff0000001e1e19e1bfc3c33ff7f87800ff000ffe0000000003ffc000000019a0000003340001f8003ffffc7807f87f8cff
  | 3, 5 => 0x39fe01e014bfc03c0290007e000fffff1801ffffe33fc3fffffffe65ffffffccbffe1ff3ffffffffe67fd7fdefff001ffffe0003fffffff87fffffffffffffffffffe1bffc0007ffffffffffffff0dfffe38c00000cd2fffffffffff
  | 3, 6 => 0xffffffffffffffffff32d7f8000ff00f00e600000000000000787fff86ff0ffff0dfe01c73fffeb32d7fffd665aff0e3f9999f996f3333f32de6071cffccaccb599995996b303ff807f87f8f00ff0ff1fffe0000000000000000000000
  | 3, 7 => 0x1fffffe1bc03fc3c067f800000000ff0001fe1fe33ffffffffffffff00000000001e003fffc3ff87fff87ff0ff0fc001fe1fffc03fc3fc67f8000fffff0001ffffe0003fc0007f8000000ff0000001ffe38c00000cd280000000000
  | 3, 8 => 0x1ffe1fe1ffc3c33c37f807fcccccaffbd99995ff7b303ff807f8000c00fff001e00000000000000787867fef00f1c6000000600000000c0000000ffffffffe000000003fffffffff87ffc00000000001e07ffc03c039fffff807f00
  | 3, 9 => 0x1e1e19e1bfffc33fffffffffffffffffe000000003fc0007ffffffff000000000001c73fffff32d7ffffffffff0fc001fe1982003fc3fc67ff8030000000420000000840000078786786ff0f0cf0dfe01ff333feb32f667fd665ecc
  | 3, 10 => 0x3fc003ff87fffff0f0030f201e0061e4003ffffffffffff00fff001e001ffc03ffc007800000000000001e1ff9ffbfc3c33c37ff87fc00ffa001c01ff40038003fe7ffff8000fffffffbdfe1ffc00000000007ff800f00
  | 3, 11 => 0xfc000001fe0000003fc07fffffff000ffe1ffffffffc0038e7e7e77ffffcfcefffffe007c0003c00180007800300f001fe001ffc3fc003ff87f87e000ff0000001fe1fe300038e667fd7e5eccffafcbdffe003fc003ff87ffffffffff
  | 3, 12 => 0xfc001fe1fe3003fc3fc67ff800ff000ffe1fe01fffcffffffff8078073ffffffffe01e07c000000007f807807300f1c66600a6694cc014cd280071cccccaccb599995996b3000078786786ffff0cf0dfe1e38ccccd40129999a802500
  | 3, 13 => 0xfffe00001fffffc03ffff80000000000000000001fffc0038e66665665accccaccb5ffe003fc003ff87f8007ff0ff0e38000000003ff32b32d0007ff00fff001e01ffe00000038e7ffffe65accccaccb5ffe07ffc03fff9ff807fff3ff
  | 3, 14 => 0xffc601fe1feb403fc3fd6fff800ff000ffe1fe001ffc3fffff800000000ff000000001e003fc003ff87f8007ff0ff000001fe1fe3003fc3fc67fffff00000fffe00001fffc003ff807ff800f00fff001e01fff3fffebfff7fffd7ffeff
  | 3, 15 => 0x1fe000000000000000000000fffff0001ffffffffffc000000000000ffffffffe01ffffffffffff800007fff00000000000000003fc0000007ffffffffccb5ffffffffffc3fe66665665accccaccb5981ff00000000000000000000
  | 4, 0 => 0x1fe001fe03fc003fc07fffffffffffffffffffffffffffffffffffffffffffffffe1f83fffc3fc67fff87f8cfffffffffe1fff3ffffffffffffe0ffff0fff9fe001ffc3ffff0007f87f8cffff0fff9fe0000000000007ffff8000ff
  | 4, 1 => 0xfffffffffffc3ffffffffff800000fff001e000000000003f0000000000fffffff1801ffffffffffff807f80000ffffffffffffffc00003ffffff81fff00f00e6000000000003f07ffff8000fffffff19fe00000000000000000000000
  | 4, 2 => 0x3ffffffffffffffffffffffffffffffffc37fffffffffff0fc00000000000000000000781fffffffffffe01e01cffffffffffffffffffffff19fffffc000000007ffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff5555f55ffffffffffaafa48ff550ffe1feaa1ffc3fc2402aff82a8055ff05501fffffffffffffffffffffffffffffffffffffeaaabeabfd57fffaaaafaaffffffffffd540002aaa82a80555505501ffffffffffffffd5557d57faa
  | 0, 1 => 0xffffffffffffeaaabeabfd55fbfffffffdffffffffbfffe2497ffffaa80fffff5501fe890155543fc02aaa87f80ff0001baaa0aa03755415407fc000ff5505501feaa0aa03fd3f02aff87f8c55ff0ff19fea92375543fe86eaa87fd0ff
  | 0, 2 => 0xab6ffffffebbffffffd77fffb7faa00faaff5401f55fc01269000518100000a302000156dffffffd77d5557d06faa5ff9bbff5ff7a22aaaaaf555b2dfaf0cf8ffffeb9fbffd6249555578000fffff5500aa4497c3c33c37f8786786ff0
  | 0, 3 => 0xf491feaa1ffc3fd543ff87f8f1cccccaccb599995996b31db6fe7a67f7ffdf5cfffffb56dc8aabc01791557802f00d491feaa1ff43fd543fe87fdb2dfff5cfdffffeb9fbfffeedfd5557807faaaaf00fe0156deaaabe837ffffffaef55
  | 0, 4 => 0xffff5555f55ffffffffffaaa7e055ff0ff18015415432a8d96fefae7efffcf4cfcfffdedb7ffd73ffffffae7fffff76dbf1e19f5fff7d73ffffabb6d00000aafe0000155fc01524000000510000000a2001a923fd543fe87faa87fd0ff
  | 0, 5 => 0x4fc0abfe1fe3157fc3fc67fffffaaaafaaffffffffffd56fdfffffffeffffffffdffff56dffffffd77fd7d7f86ffab65b5541951ffffd73f7faa8000555505500000000002a97fe44555555eddffaffbcabfffeaaabeabfd5557d57f00
  | 0, 6 => 0x5491baaa1ff4375543fe87fbb6dfdf5cfffffbeb9fffffc000000000000555505500ab6cb7ffd73f7fff7a67e7ffeb411feaa1fbc3fd543f787faa48dd550ffa1baaa1ff43ffffffffffffffaaaafaaff54a92375543fe86eaa87fd0ff
  | 0, 7 => 0x8925ffffeaa03ffffd5407ffa48ff550ffe1feaa1ffc3fcd96fe7a67e7ffdf5cfdfffafff7f7ffbffffefff7fffff549110001554375543fe82afffffffffffff5555f55fea95242aaa87fd055550ffa1ffffffffffffffd5557d57faa
  | 0, 8 => 0x5eb9bbbb5ff6b7776bfed7fffffaaaafaaffffffffffd557fe6effd7fdeddffaffbdff124bffffd540555578000aa0000aaaa0aa01555415407feedafffffffa1fffffff43fe2497ffffaa80fffff5501fe6cb7f7d73f7ffefae7effff
  | 0, 9 => 0xffffffffffffeaaabeabfd50a08cc440cca1baaa1bb4377d247faa87ff0ff550ffe1fea92375543fe86eaa87fd0fff491feaa1ffc3fd543ff87fba48fd550ffe1faaa1ffc3fd9b2fafae7feff5f5cffdffeedb7f7d73fffd4506557faa
  | 0, 10 => 0x4fc001541543157fc3fc62aea48ff550ffa1feaa1ff43fe7cf55557c45afffffddb4abffffffffffffd5557d57faa4fc0abfe1fe3157fc3fc67f8000555505500000000002abfffd5557d57fffffffffeabe923fd543ff8550005570aa
  | 0, 11 => 0xa24bffeb9ebbfffd73d77ffca08aa00088a1feaa1bb4154f9ed4547547ffcfcefcfea84497d7d73d77f8786786ffaf491feaa1ffc3fd543ff87fd000ff550f5c1feaa1eb83fc2db80557800f00aaf001e01124bffffd5407ffffaa80ff
  | 0, 12 => 0xf4915400155c3fd543ff82aeffefffffffbdfffffff7bfe5047faa86ed0ff550dda1fe9f0157fc3fc42aff87f88ffbb515554001f2aaa8003e007a48aa000aae1feaa1ffc157ffffffffffffaaaafaaff55e923fd543ff87faa87ff0ff
  | 0, 13 => 0xab6ffffffebbffffffd77ffca08ee440cca1feaa1bb4377bfbfffffffeffffffffdfff124bffffd5407ffffaa80ff8925ffffeaa03ffffd5407ffa48ff550ffe1feaa1ffc3fffffffffffffffffffffffff12480828c00001051800000
  | 0, 14 => 0xb03f5401e01cea803c039804012aa00f00015401e000003ffffffffffffffffffffffe890155543fc02aaa87f80ffffffffffffffeaaabeabfd57ffffffffffffffffffffffc0002aaa82a8000000000155e923fd543ff87faa87ff0ff
  | 0, 15 => 0xb65bfde99f9ffffd73f7ffeba4855550ffe0aaaa1ffc3fe80191002802122005004201124bffffd5407ffffaa80ff9f3dfffffbb6bfffff76d7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd5557d57faa
  | 1, 0 => 0xfffffffffffffffffffffffea48ff550ffa1feaa1ff43fd5246eaa87fd0dd550ffa1febff377febfef6effd7fdeffb03ffeabeabcea803c039d54492fffff55015555e0002a95246eaa87fd0dd550ffa1ff3e23fffc376c7fff86ed8ff
  | 1, 1 => 0x8925ffffeaa03ffffd5407f95a5f5ffcf5dfebff9ebbffe7cf7ffffeedaaaaaf88b5556cb7ffd73f7fd5506547faaffffffffffffeaaabeabfd54f9eeeeefccb5fffffbb6b742db80557800f55fff551eaa9f8002a82a862aff87f8c55
  | 1, 2 => 0xffffffffffffeaaabeabfd54492fffff5501ffffeaa03fe2497ffffaa80fffff5501fe9f8157fc3fc62aff87f8cff0000aaaa0aa01555415407fa2575555fff06aaabffe0ffffffd5557d57fffffffffeabbfa3fffc3fee7fff87fdcff
  | 1, 3 => 0x5491baaa1ff4375543fe87ffa48ff550ffe1feaa1ffc3fd7fe66775775eddffaffbdbba923fd543fe87faa87fd0ff4fc0abfe1fe3157fc3fc67fa7e055ff0ff18abfe1fe33fdafb80557912f00aaf225e004497c3c33c37fafae7aeff5
  | 1, 4 => 0x4fc0abfe1fe3157fc3fc67fffffaaaafaaffffffffffd555246eaa87fd0dd550ffa1ff56dffffffd77ffffffaefff76daaaaa1fffc00002abfd52ed8ddffaffa1bbff5ff43ff7ff7ffffffdefffffffbdfffffffffffffffffffffffff
  | 1, 5 => 0x76db5141955fff7d73fffaaa36055f50ff18abea1fe33fd12000000550055550ff00aa000155541540000000000aaffffffffffffeaaabeabfd52a48dd550ffa1baaa1ff43fdff6aaff87fff55ff0fffffe9fdd57ffffc7aafffff8fff
  | 1, 6 => 0x4fc0abfe1fe3157fc3fc67f9c8d55ff055e6abfe0abcffd7fe6effd7fdecceeaeebddd56dffffffd77ffffffaefffcfe5ffffffe33ffffffc67fc5b7fffff551fffffeaa3ffd3602aff87f8055ff0ff01fe9f8157fc3fc62aff87f8cff
  | 1, 7 => 0xffff5555f55ffffffffffaa95b700aaf005e0155e00bc002db80557800f00aaf001e00bff377febfef6effd7fdeffb0115400001c2a800003800581faa00f00e7feabeabcd545046eaa86ed0cc440cca1dda923fd543fe87faa87fd0ff
  | 1, 8 => 0xa927ffffeaa87ffffd550ffc492fffff5501ffffeaa03fddb680000557f00000aafe01607ea803c039d500780730076da0000155fd55543fffaa85b755fff551e0155e003eabd247faa87ff0ff550ffe1fe56d7f7ffbd77fefff7aefff
  | 1, 9 => 0x224bfbeb9ebbff7d73d77ff85a055ff0f518abfe1ea33fe7cf7ffffeedafffffddb5fffffeaaabeabfd5557d57f0074900000155c000002ab8007ffffffffffffffffffffffe7cf7ffffeedafffffddb5fefb6802abeab800557d57000
  | 1, 10 => 0x9240155e000002abc000006ffefffffffbdfffffff7bfd7ffeefffffdfddfffffbffe124377fe95406effd2a80ff56d800001557800002aaf00078055ff0dd10abfe1ba23fe092ffaa82a8fff550551fff8dcaa803ea8655007d50c00
  | 1, 11 => 0x5ff999dd5dd7a22aaaaaf447fffffffffffffffffffffffffffffffffffffffffffffffb6bfffffff87fffffff0ffffffffffffffffffffffffffffffffffffffffffffffffc2db80557800f55fff551eaac1840000089280000112500
  | 1, 12 => 0xbf7fddddfd9ffffffff7feeffffaaaafaaffffffffffd54000000000000555505500abdfdffffffff7fffffffefff1f39bbff5bb6b77feb76d7feffefffffffbdddddfdd7bbbfffffffffffffffffffffff607ea803c039d5007807300
  | 1, 13 => 0x224be1e19e1bfd7d73d77faeffcffffaffbdffff5ff7bfc78e6eeed6edaccccaccb5dc9f8157fc3fc62aff87f8cff2b4bebff9ebbfc3eb3c37fd0fbfcceefccbf99ddf997f3078e66665665accccaccb5991203fffc15407fff82a80ff
  | 1, 14 => 0xffbdfffffffebfffffffd7f9125f5f5cf5dfe1e19e1bfe809280000000f00000001e004497c3c33c37f8786786ff0fdb5fffffffc3fffffff87fcf9eaaaaf88b5ddddf996910ad2faffe7aefa0aaca0df543efe22abe22fe6777e65f44
  | 1, 15 => 0x1e39bbbb5bb6b3332b32d772f5cccccaeeb5bbbb5ff6b74fdefefff7efffdffefdffff7efeaaabea3fffffffeff55fdb55555f55c3fffffff82af365fff5cffdfffeb9ffbffe7cf7ffffeedafffffddb5fffffffffffffffffffffffff
  | 2, 0 => 0xb4001540003002a800060055b7aaaafa0df5555f41bc015246eaa87fd088000aaa1549b0157fc3fc02aff87f80ff5fb9bbff5ff6b77febfed7fc492fffff5501ffffeaa03ffff47fff87ffcffff0fff9fe3c733332b32d6eeed6edadd
  | 2, 1 => 0xbf7ffdfdff9ffffffff7ffed5b7fafaff0dffffffebbfd6adbffffffaefffffff5dffe16dc02abc00780557800f00b03f5401e01cea803c039800f9cddffaddb599dd5996bb87ce6effd6eda88aaa88b555ffa2aaa82abe7fff87ffc55
  | 2, 2 => 0x1411baaa1bb43755437687fbfff00aafaafe0155f55fc02801910028021220050042009f8157fc3fc62aff87f8cff9e39ffbb5bb6bff76b76d7ffffffffffffffffffffffffd7fe6effd7fdeddffaffbdfffffffffffffffffffffffff
  | 2, 3 => 0x1555415402ac492fffff5501ffffeaa03fffffd5557d57fffffffffeaa8d8000002a8600000550c00a0064400a0085dd555550aa8fbfcceefccbf99ddf997f33f6d7fffffff0aaaafaae155ffffffffffffd5557d57faa
  | 2, 4 => 0xcfe5ffffffe32aaabea86557fffaaaafaaffffffffffd57ffffffffffffffffffffffecd97d7d73ff7f87867d6ffaab6ffffffebbffffffd77ffbb6d00000aafe0000155fc03d247faa87ff0ff550ffe1ff3e7bfffff76d7ffffeedaff
  | 2, 5 => 0x9e3ddd99f996bbb33f32d667a48ff550ffe1feaa1ffc3fe64d0505180100a0a3002000bd722222aaad6eeed7fda55be39ffbb5fbebff76bf7d7fefdefffffffb5fffffff6bff3f97ffffff8cfffffff19ff3e7bfffff76d7ffffeedaff
  | 2, 6 => 0x1e39bbbb5bb6b7776b76d7fa7e055ff0ff18abfe1fe33fc000000000000555505500abe923fd543ff87faa87ff0ffffff5555f55ffffffffffaafa48ff550ffe1feaa1ffc3fc78e66665665addddaddb5ba3c733332b32d6eeed6edadd
  | 2, 7 => 0x4feeabffffe3d57ffffc7ff8f1c8888a88b5bbbb5bb6956c0fd50078073aa00f00e601124bffffd5407ffffaa80fffffffffffffffffffffffffbb6d00000aafe0000155fc011b02aaa87f8c55550ff19fffffffffffffffffffffffff
  | 2, 8 => 0x4fc0abfe1fe3157fc3fc67faffcddffaffbdbbff5ff7bfe7cf7ffffeedafffffddb5ff3e7bfffff76d7ffffeedaff5eb9bbbb5ff6a2222aaad554492fffff5501ffffeaa03fc892fafae7aeff5f5cf5dfff400ccc45445091002802122
  | 2, 9 => 0x1e39bbbb5bb6b7776b76d7ffedafffffffe1fffffffc3fef9efffef7efffffdefdfffe3e7b33bbf32d66777e65accf497feaabffc7fd557ff8ff800000000000000000000000892d0506506ff5f5cf5deaa4497d7d73d77f8786786ffa
  | 2, 10 => 0x60c200000449444440cd2889125f0f0cf0dfe1e19e1bfc0892f8786786ff5f5cf5dfeb56deaaabe837fd7d7f86f50deb9ffbb5ff6bff76bfed7faeda000a30a20001461440033f97ffffff8cfffffff19fe3eff33bbf32fe6777e65fcc
  | 2, 11 => 0x8925ffffeaa03ffffd5407fa7e055ff0ff18abfe1fe33ffd247faa87ff0ff550ffe1fe16dc02abc00780557800f000000aaaa0aa0000000000557a5aff55fffe1feabfffc3ffd247faa87ff0ff550ffe1ff727fffffd579fffffaaf3ff
  | 2, 12 => 0x1f7f99ddf997f77fff76feeaffcddffaffbdbbff5ff7bfe2497ffffaa80fffff5501fe000155541540000000000aafffffffffffffffffffffffaa48555505f20000001442a878e66665665accccaccb5987cf7f7f7bf7ffe7e77e7ffe
  | 2, 13 => 0xf491feaa1ffc3fd543ff87feffeaaaafaabdfffffff7955524662207750dd550ffa1bbfffeaaabeabffffffffff5576da0000155fc00002abf801125f0f0cf0dfe1e19e1bfc07dfe6777e65f88aaf88bf11ffebfffffffe7fffffffcff
  | 2, 14 => 0xfffffffffffffffffffffffffe8ffff0fff9fffe1fff3fead2ffffe7aefffffcf5dffec38c00894892801129125006fcbebff9ffbfd7ff3ff7fffa48ff550ffe1feaa1ffc3fc000000000000555505500ab124bffffd5407ffffaa80ff
  | 2, 15 => 0x8925ffffeaa03ffffd5407faffcddffaffbdbbff5ff7bfd7ae6eeed7fdaccccaeeb5dc3c733332b32d6eeed6edadda26ff5e1fe1bfebc3fc37f81125f5f5cf5dfebeb9ebbffd7fe6effd7fdeddffaffbdff40008800001011000002000
  | 3, 0 => 0xfffffffffffffffffffffffe6d2fffffff01ffffffe03fd524000000510000000a20009b0157fc3fc02aff87f80ff9f3dfffffbb6bfffff76d7f9125f5f5cf5df4141941bea97fe6effd7fdeddffaffbdffffa3fffc3ffe7fff87ffcff
  | 3, 1 => 0xfffffffffffffffffffffffc492fffff5501ffffeaa03ffdb6ffaa87fffff550ffffffbffbffffffef7ffffffdeff3e7bf9f9df9fff7f7bf7ffea24055550ff00aaaa1fe03fe7cf55557c45aaaaaf88b400890155543fc02aaa87f80ff
  | 3, 2 => 0x1e7b99995997f3332b32fe64f9efffffddb5ddddf996bbac0d550078070aa00f00e001607ea803c039d50078073001e3999995996b3332b32d6667f2fffffff19ffffffe33feadbffffffaefffffff5dffe00000000000000000000000
  | 3, 3 => 0x76da0000155fc00002abf802a48050500f200000014402bffffffffffffaaaafaaff55fffffffffffffffffffffffb27f5401e01fea803c03f806ffefffffffbdfffffff7bfcc068000000730000000e60156dffffffd77ffffffaefff
  | 3, 4 => 0xa24b5541941bfffd73d77aaa7e055ff0ff18abfe1fe33fd3fbaafffff8f55fffff1ffffffffffffffffffffffffff66cbe1e19f5bfd7d73ff7fafa48ff550ffe1feaa1ffc3fd820000001120000002240009f8157fc3fc62aff87f8cff
  | 3, 5 => 0x903d5401e014aa803c0290027f255fffff18abffffe33fe7dffffffeedffffffddbffebff377febfef6effd7fdefffdb5fffffffc3fffffff87ffffffffffffffffffffffffeadbffffffaefffffff5dffec18400000892aaaa83ba555
  | 3, 6 => 0xfffffffffffffffffffffff800000000000000000000000adbf87d7f86ff0faff0dfe13e73fffeb76d7fffd6edaff1e3f9999f996f3333f32de64f1cffddaddb5dd995996bb93f2aaff87f8f55ff0ff1fffe922a8002ab855000557000
  | 3, 7 => 0xab6ffffffebbffffffd77ffa24055550ff00aaaa1fe03ffffffffffffffaaaafaaff55fb23fffc3ff87fff87ff0ff4fc0abfe1fe3157fc3fc67fc492fffff5501ffffeaa03fe2497ffffaa80fffff5501fec1840000089280000112500
  | 3, 8 => 0x224be1e19e1bfc3c33c37f82f7cccccaeebd99995dd7b302db80557800f00aaf001e00cd9682832ab7fafae7fef55408000000040000000080000000555505500000000002abffffffffffffaaaafaaff55607ea803c039d5007807300
  | 3, 9 => 0x224be1e19e1bfd7d73d77fafffffffffffff5555f55fea80002aaa82a80000000001553e7bfffff76d7ffffeedaff4fc0abfe1fe3157fc3fc67f900100000004200000008402adbfd7d7f86ffafaff0dfe03ef333bab32f66775665ecc
  | 3, 10 => 0x1555415402aea5a0a0030a2014006144003ffffffffffffaaaafaaff5416dc02abc00780557800f00224bebeb9ebbfc3c33c37fd05b400aaa001c015540038037ff7ffffffdefffffffbdfe16dc02abc00780557800f00
  | 3, 11 => 0x4fc0abfe1fe3157fc3fc67ffffffffffffffffffffffffdfbefefef7ffffdfdefffffe005c0003c00180007800300f491feaa1ffc3fd543ff87fa7e055ff0ff18abfe1fe33fc7de6effd7ededdffafdbdffe923fd543ff87faa87ff0ff
  | 3, 12 => 0x4fc0abfe1fe3157fc3fc67ffa48ff550ffe1feaa1ffc3fffffd5557d57fffffffffeab607ea803c039d5007807300e0c64400a449488014892804f9eeeeefccb5ddddf996b32892fd786786ffff5cf5dfeb428c8889401291112802500
  | 3, 13 => 0x76da0000155fc00002abf8000000000000000000000000078e66665665accccaccb599e923fd543ff87faa87ff0ff9e3955115116bff76b76d2a85b700aaf001e0155e003c0078e6eeed6edaccccaccb5dde97ffd57fff9ffaaffff3ff
  | 3, 14 => 0x6fc2abfe1feb557fc3fd6fffedafffffffe1fffffffc3fffffd5557d57fffffffffeabe923fd543ff87faa87ff0ff4fc0abfe1fe3157fc3fc67fbb6d00000aafe0000155fc002db80557800f00aaf001e01fff3fffebfff7fffd7ffeff
  | 3, 15 => 0x8001feaa0aa02a8000000554492fffff5501ffffeaa03fc000000000000555505500abffffffffffffd5557d57faa090001540000157fc15402afffffffffffffffffffffffd7fe66775775ecceeaeebd98bff222aaaaaf44555555e00
  | 4, 0 => 0xc481feaa1fe03fd543fc07ffffffffffffffffffffffffffffffffffffffffffffffff9f83fffc3fc67fff87f8cfffffffffffffffffffffffffffe8ffff0fff9fffe1fff3ffff47fff87ffcffff0fff9fe0000000000002aaa82a8055
  | 4, 1 => 0xfffffffffffffffffffffff8000000000000000000000033f955557d50cfffffff18abfffffffffffffffffffffff76daaaaa1fffc00002abfd5581faa00f00e75401e01cc033f97ffffff8cfffffff19ff124aaaabc00055557800000
  | 4, 2 => 0x3ffffffffffffffffffffffffffffffffffffffffffffff4fc001541543002a82a8600581fff55f55e75401e01ceabffffffffffffffffffffffffffeaaabeabffffffffff55
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 93 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 93 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 534 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 534 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 534 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 534 then wireAt i else 0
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
  | 4 => 1
  | 5 => 16
  | 6 => 229
  | 7 => 839
  | 8 => 444
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x73a75b58
  | 5, 0 => 0xff031de3ecb621b1ebd91fbfeb4d3ac0e38112799e6f619e98c4330a70a3597d682c24585ebe237b5979390a56fda2b13554ddde3263963107503d6002326670
  | 6, 0 => 0x2f8407dc2e8298612dc350492db092bb2d5d3ef72d05baa12b1a3cf22a7904972a1db707295071f8274de056270d9af6251e2c4d2495a00a232f8d6f22ff153e22dfb6ad21fe232b21b7d722213c20d7207120d22001e4a01c8bfb3f1c1dc3f11c0f4fba1ac877751a7343021a26b2821a17f57219e4ccb419d7d27919b4cf7a187305c017be1f98175fd78d172f504a16acae381486977c14820ea5137f6384136587f311e8a7331135b87b1119b1840f16fb550ec867210b7a9a260a85b7b109d210e409b6c202075a15f80750ceff06ba9d9006615761064bdab5047c4d1004426fbe0425aabe033fbd9402decfb902223f6201e21a6a00b9569b008059e5
  | 6, 1 => 0x6a01ee9269cc4a926986089d68d0e9c466b128a364642ada645b748862a288d5623697af60ed73465e62a3b85cf1ad3e5caaa6775b3254f15a76dac3590d6bd158353748538d40894f75fb3b4f2c73cc4e08d8df4c8f0c1649ded55f489d6984487d011347135ca846d9b8fa4657780c45c57ac745b50381457ae7c6442f1a90441694994391af1343335759432c53cb417bd81940ed9ca8406b17813f8ac88b3f77c0e33f2141823df952803d2f7e003c637e093bc586cc3b96a0e839d3a6b03979cb6c37ea9a4a37aecd14377a830837537f84369662fe3651b6773554ddde351a2db43462974a33354f043313d60730e3552e3099fb2a2fe70c722fcb057b
  | 6, 2 => 0xbdf8c20abdbdd455bb1f3753bb1c93a7b884f408b4e6d22bb4b3c42eb3d8e370b1f6bee9b07aad55af6d16feaf2a9c3caec237eead6b7ad7aab9d2a0aa0902ada8abec3ba381ef8da00603259e9b80d79bac10fa977245b1972f554e960ce59f94e1951191cf06cb90f9bbb490f7884c90babc6890b76cb38e35c8978df247078d6d18d98d32b0d48c98cfbe8c9852738c3c3bf389b9a845893e351688b5194f87f6335987b1fa848583e3f98491c3b8835c6bb182f1844381e679a8816397e8812efffb81044057805114827ffab6327edd2d267a7fede97a392a687a2d37507a11cc447771444077672ddd75ab413a72a6bb4f71a32af96f1395bd6cf76ed3
  | 6, 3 => 0xfe7e3586fbbe1c20f74b0d6af4c312b7f25eb04cef96e431ee39ddceee160735e90320b3e34217c4e043ab03ddec45d7dbaf29badb91e86ad95e1cb6d5a299cfd593472ad439b108d1ef4e40d11b52b3d10beb48ce66b984cd7e540fccfc804ecc4a022fcc307adac9a8fbc6c520c3d7c4b985c3c38638e4c3468e30c3072339c18e6182bee1cd56becb5088be8764b1be34ffef
  | 7, 0 => 0xbffd62a0be626c50baad0170ba10a2d0ae507220ad0f4b90ac65b250a8910280a7485a10a614bb00a5779500a448bfe0a3ba75e0a35e04f0a27a3d70a03ee0d09fcc31209d4292b0940c29208ff991c08ff05a508f199e80898c72f087b508f0877c8980877477e085434c00853a23f080ed280079c6dbe07778738076ca8b507689f95072b8fbc0728576d0693111506702c4b05f4b6be05f3d597056c0a58053fd13904f27c6e04f1a1fe04b784ae0469870f03fadbe403ac647f039d8bc8032be63502c0323a02af43b60285c8da0230888001d9bbc601b90754016262400151c79900e3454100ca600300c6e6fa008fd607008cadbf0071cadb002483ea
  | 7, 1 => 0x19edad7f19d2bfb619823467196f8b13190d62d61885cd5418780cfb1874ded018277459181305c3180efdfb179f56e01775642817115e6916f48f3c16ac241d16672ff0166030cc165248d915cdc5e31597775a14eff6b114a271321467593813db80c413c0d0781380f38d137d159a13675ed81363aba613525e14133722061305d17812e3be4f128de7e81268610c124b489e12344f22120d0f3e11bef23911baf47f119d4f861184775f1170a81410a1038e1050cf87102d929410215d4f0ffd77280ff995ac0fd0eae90f950e8e0f34d85c0efe9d130d9fcfca0d8014360d314a0d0cf334f70cdaac260cd582ae0c902a490c88f8110c51f0e90c2204c6
  | 7, 2 => 0x25c807b925b09a14259602d124d9435124a7126b2490f636241e76af23f78d4323cbd7ca23bd7fd6238c1e2822e324e622e2f89f22dfb6ad22c02b9a22b8d0112271615e222e29c821b89a8621aab8b82182218f21811b9d2179fbd5214a7dcd21491ba620b16fa020ae5540208cfc25205b4efb20525893204a2fe5203fc949202c095d1fe61bc21f5c86281f53d4e01f3b8bc11f384a711f0ffb8b1ea4bd111e40eba91e2ef8a01df2033f1db97ebd1d47b5bc1d1df0f71caf01861c5b2ca51c1b4f211be3ded31be289bb1bdec9bd1b6db82a1b69c1021b45f92f1b17bd011afe09451ad7126d1aa030a61a8ed1bd1a7d1fc81a48c7521a1cd7b01a05dbac
  | 7, 3 => 0x2fb12da92fa364ae2f3605002eecde952ea2529b2e8bd2fe2e51cea52e2d98992e22eb642e08965c2de207d32dd7bb7d2dd1e7c02d9ef2452d7306ce2d72c6fd2d62ead42d3c4e342d3aff422d36a8552d0d3d162cfc5ec32cbc7aba2cb24ee02c46766c2c1e15492bdfc8002bc41b672b92157d2b2ee6b12a6230c029e0b7ed29ce02d529aa2f7d29a144a8296ceded2931c029290187df28fb3b4428e7344628b5cf0b289e16f428727a4428538302283e128928370b722829122c27daf61927c49a3a278b7ca527848d532773b8db277030e4272ca486272a958826cf67d3268b58172686edaf2647d3f2263fbf252616ccf42604191425f32dae25c8bcd8
  | 7, 4 => 0x3e9e3d9f3e7ea2cb3e4b1ee13e492b2e3d4c1ae43d3953f53d2f48c03cf23fa03c7613233c58ab683b8dcaae3adc471f3a15bdcf3a12801f39caa02339c3ebeb39886664393070e13927368d3926d0fb390fcfdc389862be388b98203833d259377e35a037364ba436e9b4de36e9061036b585e236a54b323690aaee368c4a3b3652973f3649fda235d2ac593582d567356865c834fde58b34ee810e34d5f65034b1ebf2346607f833a7fd0033a14aa8336609f733444f0032efd1de32607e9c325fc7243233e70f31fa49f931bf4deb31b11721312906ef30fdb59830fc9c9530ea050630d7469130cc821c30be6335301a41eb300b87312ffdb8462fd35c22
  | 7, 5 => 0x4f30de944f29e0d14f24f7484f10b6a24eec50ff4edfaee24e663a524e6491014df9a1684d993b704d00fea84cdfb5ec4cdeec904c940c4e4bf172314bef3d264bbb31544b8fa11e4b4226204b38e61c4b0b215c4af7ca634ab3b23d4a77870c4a476bf949e29aeb49af2347497468f2494dc8ea491384b748f03d5148dad2384842a79c47ea74944784e905474f6aeb4728684e4685813f466e980e46250cd2461b34f445f52fd445d8022045cebaee43c02be1438657244361a93f42ea6715426080094251943e4238d4a842281bed41f4c3ec412ec8843fbaa9753f939def3f85770b3f61959f3f4384b93f3928bc3f0ca2f23ecaee313eb2fc8a3ea2494b
  | 7, 6 => 0x5ec9502f5e7a48b85e79d2f75e3ef37e5e0842b65e0501665dfd2e695ddd122b5d557ca95d448e255c8581a55c7829765c75eba05c6f06355c4483305c19f3645bf9ce315bbae5095bb5aa935a82492a5a5d84855a518d535a3f1ea55991b0c8598fc8a5597b1e4458ff5b21582ec0965821f3d6581dde97580087c357b36da457896fd0570331b856f8a74456b3e7e056b3893555e8acb955e79f9b5584b287552531245506e36754ff0d66549851f0545a9bac5422d80d53f4d42853da855c53877f1853874a4752c77985529eb8125283bea751f84f4f51bceae651aa5b7b514ae523511fbe8b50c727dd50a69b45506bb8a34fc893494f9b58fd4f464ae1
  | 7, 7 => 0x722f97e572226be5720aae977145a06f70f06965708c04e07047e4446fe36aab6f7ac8ff6d2332576d0f56f16cec92016ce793366c9c42da6c7d91a16c51769d6c4f90426c0ef7276b2975c86aeacc3e6ac2dd036ac05b686a77f32169e2c96068c9207468c73c9868631a7e6809bf0f67887f6667681402670e1cb866dbb4016689ded765cee4de650b3db36507beae64e99403644556d463e0daa363bc7298630a18df630983e062e9a1cf62ccf2c46257128662369c91620cfb8261f528b461cd6111619bbb0c61644d16615a61ae612176f46105ed1760834485603d677f6039df885ff834195fc444005f97c6c95f80e1005f739b2f5f4ccf1d5f261085
  | 7, 8 => 0x8afb01f28af0edc38adf24788ac96ee18abe93008a6c67b3898c180c897430fa8959ec9e88eb1ddf885e3dac868ac88b864f6fe98607c49c851263eb84f1a8d884deea4584d3cffb84a63bd983bdb7d783b60a8a83a1def0836a57f8835fada38255a15a82433bf58168d1ec8141899c7f34ac6f7f19fcc57f16c98d7f0d5c5f7dcbe3de7dbea5f77d475ee27c8e66227c7c8b577bad60697b3c6fc47b2246947a71e25979cd94e07923b56e78975718776d562d7679e2cb76186542760302997570a5497567283f755d61e3751f57d874ef5a9e74d73a4a74c24d2f74ac33e3747bc02e7464f891743ee0ce73a5f5c372fb49e772f8aabc728f054a726aa55e
  | 7, 9 => 0xa0ba5741a0761805a018ddf29fac8b849e522e459df6a5c29d693aad9d66ebda9d1cd3b69d1992669cbee8b19b680f909aff38ec9ab24c079aa4855f9a9ff5899a3a2cdd9a323d87998ff080998c1a0098f0df749874de72979656a297826af996908a209675137a965f42d8961a947894b45690944921389414be269254013c92184db791a1805b919a97cf91945fd991748ace91607a00915194519117501e9112ac209110daea9085ce4d903084ac90274c78902524eb8feaa4688fcd1de58f4736618f212ce38f0d1f5a8eb7a4f68eaee2548e1e8e358de4625f8d9952318d4c72af8d321c798d0962348c7d73028c54985a8c3f7de58bee0bd78b05909f
  | 7, 10 => 0xb777c4cfb7709ca2b732f888b6c8c0d0b63d3effb5d99231b55bb435b5179399b51290e2b4f05d68b471f2e3b3e0c6e7b363f10bb34a013ab3184682b2c13eabb26cad1bb21132e4b1e481e1b1714e6bb16bf22fb151df95b134eff2b1227ec1b0b64245b0632387afba7b93afa095e0ae88d311ade8777fadc0bf04adadf1bbac2a84c5ac16f3faab4a57d0ab2fb116aafa63baaaf3757eaa1d5a1caa0902ada9ff5d3ea9ff50dfa9873909a96d16baa964a337a94040b6a8aa1022a89ba768a85bb22fa629ffb4a626a7f1a5a8c2cda5196083a501b0aaa4f402a5a4a1ccdca4086663a314a13ba2d7f20ba2d4b0bba1f04adca14e09a6a113d58ea0ef8ea5
  | 7, 11 => 0xd545c405d5221d85d417075ad40fa247d2abcf64d2a1eb78d1c2410ad1b12bfdd168923cd10f5981d10f2d3ad0e5cc5ed066fb3cd020475ccff37eb9cf83d0f6cf8088dcce4fd9a5ce08cc85cd55dc3ccc312688cb82671bcb03894cca4e20e1c9f1aed5c946e21fc8c44279c89041a3c7f61b65c795ac68c73cdfefc639282cc5f95e5cc5c6048cc59afce5c53386e3c506b13dc45d8fa7c3f6374ac34e16adc31e1ff9c1d83ae8c1816788c0f7b388c047c27ec03691f8bfb8d8f8bf4e00cbbf4c849dbf3a9d18be0edd4dbd343ab3bd0f724abba71e6fbb1f6992ba2d1138ba1050b3b99cedabb95c4acbb9381a76b8d43dedb89c9b0fb83022a8b7b5fe2f
  | 7, 12 => 0xf9d88315f848e711f7aedcd5f785e04af766e720f6be407ff5ef30d3f4cad83af3e928d1f3d6b070ef55f99cee6e484dee5ea42fee0f2c2aecea6ecdebf5478ceb936030eb07a909eab87239ea55b66ae9d2a346e991a7eee986cc0de9685b51e8d3dd55e8bdf12de8b96856e8975068e8551ca6e7014dfae592816be3efa473e3ec191ce330be7de243d4c0dfa25f33df7434b4df55726dde96f6d5de635fcdde1a2cf5de096a95dd499543dd191330dcf620c1dca10135dc3ecb7bdbb49797dbb068d3db8828b0db640746db126aabdaee975dda3b0116d90c5cb6d8d29febd8c02ba6d8b3a6c1d8211faad8114532d786c149d74b9fccd723b091d621e117
  | 7, 13 => 0xfdc784e3fd1e2335fb44f4a7fad9257cfacdb0a8fa6f72cdfa01c57b
  | 8, 0 => 0x13741cbf13172ba712afea60127e08431212504612034bf411aa665d11337061100673930f5b4b4d0f3ad1d20f0eb80d0e1ba54d0d82bce40d1f0d050ce9471e0ca67d530c96cc030c8c6ab90c7be21b0c773f860c6a0e1c0c5d09e50c0d30c80c00dc9d0bfe0a830adca4e30abeb7b10ab35a530aa809520a7b81a90a6e173a0a4627ff0a2c156509de22d10958a757092d7b59089092cb085d45d5072f7f9a06f8520306eb5efe069910f8068a02260681adb405133d1404f0cf2c04d9263804c06354048b09aa03976f44033fbd94030b9f2e02b2e7c002364b0c0207384501dbcf08018e46f8012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x321af59831cd2cc2316461b0315b8c38314800192efb36e42ee480802ecb0af82e5ad0f42d9c2f0a2c6412602c3f58a52c07c3d52b7606152b745f432b6276682b57d14a2adb030f2a709c152a03bd0c29c14690298a64c929488055292cd5a028f77bf628d33cda28c7ba932770017726e82b0126bb185826404a902629e4ba254a64ef252c39f925050bbd24b67c90247c3e7f2417f12f2406283b23d8dc0a23d66c0123511c7e22e2f89f22cbe4a5212b6303209f67772073dbac20413c611f6c42e51f598dcd1ee09f861ebe6d631d12c60c1cf51ab41cb620801c4f9d401aea0a4d1ab270b819056fde18d249fc17d0b1b81795e8971472a59a1398ef50
  | 8, 2 => 0x4f67b15a4f47666b4f3dc68f4f23b3f54d5b0f1f4d1f0d0a4b8bd0864a65ae6f4982a83a4974c04748729a874824f9f147aa8650479eb2bf4745eed14729fcca4719203d460f732745c4a49d44cc331244bce07c44a1f9124273a13c4210a9cf41f729fd416b83fa40fbaa5140656172404f1c0b3f96d4a93f2f8ff33f22939f3ef803273e050c1e3db6d5af3d79f0be3d4653de3d421e443cecc7523ceb48163cc3a4413bec44403a9b4ae03a93fdb63a909cad39b5888337db8c59378e462f37839df3375cae67367490733670394336650291357b370535758c3a351f28e73517af45346df1223415ef49340a2dc333fa8a6f33af252d331bd8e2330faf92
  | 8, 3 => 0x6f18262b6deb298d6ddf9bf86db8b9526c6fb5386c3fb0cc6c21c35c6c0355d96bdfc9916ad2bbe86aad1ab56990f250696c7d4d687be4eb6865a01267c3833567887f666718f764670c27f9668492776673a3f365cf86ba650d018564fe0ced641f140363e0daa3638ebfe4623d59bb61cbcfb861c4ca0961aab76f611f4c9560e2837260de9ed75faa0f485f42f66a5f0070025ecd2f0b5c99a7b05c09abb45b642e405b0107145ad971495a9e160e5a4f1bf45a3189ca598a10785843cc14583fe4dd57b36da45709eed655432b3054faa4b6547a381d53af9a6d52d9dbb352c743405288adbf528778155214412e51e8ca485184b1505146eedb4fb65641
  | 8, 4 => 0x924c0e44922391349117501e909eb996904481bd8f0d1f5a8ebcff4e8e53f6198e446f9c8e2a5d028d2ca4e58cf9d90f8bf9ac1f8af699a08addefd28abc432d891d8b73890a170988895147882cc92987d44ae6878f7c00878bfb7786df1b5f86a9c1b5863e8dca848e733984515c62843c130382fcaaae82bdd06b817a4a4980f8674380bf2f297f3218677e66cd0b7e439ce07e1a41d17d8efbe07b34b1e67b0410d47aa961167a915ed17a72d5957a71e2597a4a86af79eed83c79d6d6de789c2ad67824a817769239d87652482575f5044775a3384475799391755088bc7433b9e773f1f2d173e2a59b739aba4d723112c2722f1a6071219ea57014b70e
  | 8, 5 => 0xc28895cfbef6fdbcbeaa9bedbe46a967be3cff8dbd919daabccc0212bcb2b5c1bcb08eaaba9b07fdb988c5cfb9797ea2b95c4acbb8e99161b8d96746b5f3d32ab55cf615b4e46663b4ca53c9b21132e4b1209a82b07988ffafe6373aaf29480eaec60e88ae42d19aae0204a9ac905a35ac36fad4ac03c689aae6729eaa0ea173a9dcb0daa9950cc8a9873909a87d0737a81a4110a7b45779a729c84aa6ca2c42a51d260fa443ceb6a4219285a3bc95ada37e26e0a1f939249f7083209eb0b8559ea809f79d4346a7988a940b97c1956c971d1063971b0b0c971576b396bfd52d961097e39575775e9535e3b294be327a948b2054943c37c093c5d466936e5d7d
  | 8, 6 => 0xff42f187fdae81a5fcfd74c7fc481500fa3b72c5f7984b9cf6b1a46cf65271f2f4ea3e47f4e5aef1f4abbd70f4a87c20f3af6996f29f9c74f1551f9cf0fd7c3cf062e301f02010b5ef83ac5cecd2ff23eb9a0147eb2abf7be9c11186e955a311e90c618ae8a34a82e7ee5fdde7b46f4be5b9d19ce4c3df4fe3693597e2699555e11b01c6e052c65fe0197569de2863bfdd82e64bdd4e61d9dcae7700db22e5a3da3e4308d980a4dad8a178c2d4a765cad2cc32a8d1866965d12c9509cdaa8891cd6a2309ccf611f9cc498e70cba16045cb22ca65cb0bf4d2c7b2b977c6fce2b0c550af1cc401c7bcc3de79fcc32161eb
  | 9, 0 => 0xfbb07c3fddcd7784cd087d4bcbc2a3a1be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77085e9baae6aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422725b09a1415d5932113753dcd06b831c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8419d210c1400
  | 5, 0 => 0x9c104c4301000841640e3003719d210c1400001c1211143000000e60484300451c4621154000019d210c1300001d0604843008118845115400480d5210d44002118c45115400000c136084300001c4604843005611c654844000001e604843000001260484300
  | 6, 0 => 0x9c104c430100084260063000018445115300001c4620d13000009464095301001884511530000184451153010009c610d53000001a058843000000e210c130000000038842000008403894300001d0534d4301001d0534d430100000018842000001e210c13000018c451153010001e210943000018c451153000018445115300000842600e300001d52604130100190210c13000018c45115301001d4434d03000009464095300001c4620c5300001d0604c53010001e260413010010c560d1300001c8604c53010001d05884300
  | 6, 1 => 0xc8210c1300000d936084300000006048420000084631153000019015055301000d8420913010019036084300001506115130000184451153010010c620d130100094640953000018845115301001941405130100188451153000018c45115300000d5260413010009c610c9300001d4434d030100188451153010009464095300000dc65484300000d92109430000194140513010009805841301001c164084300000840580e300001506315130000000604842000018c4511530100194210c9301001844511530100114210c1300
  | 6, 2 => 0x1941405130100000211142000009c104c43010009464095301000002148420000000104c42010018845115300001086309130100084310c1300001d0604843000000e604843000019526041301001c462115300000002100e2000014c460d53010019021055300000840581230000090650913000015062151300001901505530000188451153010001a60484300001506315130100000604842000014446055300000000688420000184451153000008465091300001c83048430100012210c130000000048842000001221094300
  | 6, 3 => 0x15c434d03000009464095301001901505530000090210c13000009803841301000992101630000158420913010000006884200001d0534d4301000980384130100190210c93000018c4511530100012604843000000626041301000002101220000000260412010000e068843000015062151301000002100620000084620d53000000000000002000006508420000189210c1300000980584130100158420913000000060484200001d4434d0300001506115130100181450843000009c4508430000084650853000014864095301
  | 6, 4 => 0x9803841301000d0620d13010019015055301001d4434d030000016210c930000118210d530000000018842000001a210c130000019210123000000626041301000000688420000099210d4300000c9210c13000019d210c1300000552604130100000210c42000011c534d4301001852109430000085058843000000036484200000d5210d43000019414051300001906448430000188451153010019015055300000843048530000090650913010008445115300001c462115300000006048420000000210c82000018445115301
  | 6, 5 => 0x1086509130000085068843000000060484200000c8650c93010000e26041301000842600e3000018c451153000001e2604130100181210c83000000006884200001c1210c9300000000000000100019210d43000009c105153010015c64484300001d90180a30000000000000000008560484300000006048420100000210c92000018845115300000dc210c1300000001600e200000d036084300001c121090300000842641230000084264543000001e26041301001c83048430100000018842000009c104163010018c21051300
  | 6, 6 => 0x60484200000003248420000000210c12000000000000000001d4434d03000009c1049530100099210c43000008436485300001813608430000000360842000001e260413010000060484200001c8604c530100114621153000009c104c43010000e210c93000018821051300001941405130000084621153000008405894300001c1360843000001e210c93000008403885300001844511530000000210c12000001e60484300000984504130100094640953000000036084200001c8304843010009c068843000000021484200
  | 6, 7 => 0x1045605130100084630913000018c45115300000000000000200181210c4300
  | 7, 0 => 0x42091201000001640e200000006404120100000048912000000021085201000000000e100000006548420000000610c920000000314c420100000000000000000045041201000004500a200000000000000000000210c1200000006409520100000000000010000021094200000000180a201000001440a200000000000000100000620d1200000004540a201000003605520100000640c120100000630952010000015055201000005605120000000304842010000060454201000000480a20100000310c12000000003806200
  | 7, 1 => 0x1890200000006215120000000210952010000060450201000000000000100000604c820000000000000010000063151201000006109520100000210902000000034412200000000000a10000000360552000000003806201000000000000000000038c120000000604d4200000001640a20000000650c1201000000000000000000534d4200000002105420000000604d0200000000380a20100000610d520100000604d4201000002109020000000604d4201000001405120100000604d420000000000000010000061115200
  | 7, 2 => 0x104c4201000000580e200000003040a2000000000000000000003040e2010000000000000000000580e2000000002894200000000389020000000450c1200000001505520000000068c120100000140512010000026055200000003040a200000002600e200000000001610100000038062010000000000000000003045120000000104062010000064406200000006400e20100000604c820100000604c8200000000380a201000000588420000000610d1200000003040620100000210c9200000000180a2000000060484201
  | 7, 3 => 0x42091201000003608420000000650c12000000000000000000000580a20000000058062010000000000000000000585120000000000000000000026006201000003040e2010000005915201000004500a20100000210852000000021085200000004605520100000560d1201000000480620000000058122010000060412200000006048420000000038412010000062115200000000000000000000460d520000000210942000000006841201000004511520000000324c8201000000008410000000000161000000060484200
  | 7, 4 => 0x604c420100000610d120100000644062010000021041201000002100a20000000210c92010000030494200000000580e2010000063091201000002605120000000620d12010000026041201000000488420100000534d4200000001640a201000000480e200000001640a20100000650c12000000000084100000000580a200000002600620000000210d120000000210c1200000006048420000000038062000000001885200000006115120100000450162000000021094200000000000000000000620c1201
  | 7, 5 => 0x60412200000000000000100000610d5201000002604120100000018d1201000000480e2000000026406200000000588420000000620c1201000000000000000000451152000000000000001000000000610000000210c920000000068c1200000000580e20100000650912010000010495201000000180a20100000000000000000064095201000000000000000000604c520100000610c920100000000d410100000360552010000045115201000004540a2000000003885200000002605120000000630952010000000084100
  | 7, 6 => 0x3040a20100000000841010000000000000000006109520100000434d020000000210412010000026416200000000480620100000210512010000003806200000000189520000000058c12000000000000000000000000000000000620d520000000068c1201000006215120100000460d52000000005894200000000380a20100000610d5201000000480a2010000060484201000000000000000000018c920000000068c12000000021094201000002109020100000000000010000045115201000003041620000000620d5200
  | 7, 7 => 0x210c9200000002101620000000534d42010000000000000000000480e2010000000000000000000000000000000038952000000026041201000004209120100000640c12010000000084100000000640a20100000604842000000006884200000003051520000000150552010000000000001000004501620100000260552000000000000001000001640a20000000304d1201000000000000100000038c920000000210c120000000314c4201000003605120000000434d02000000001855201000003440e2010000060412201
  | 7, 8 => 0x5915200000004511520100000018d520000000620d120000000604842010000005884200000000001210000000038842000000002895201000000480e20100000640412010000004841201000002604120100000304552010000021085201000000000000100000324c82010000063091200000000000a100000002100a201000000000a100000006311520100000000000010000030412201000000385520100000210942000000000000001000000480a2000000064484200000006048420000000610d12000000006884200
  | 7, 9 => 0x60454201000006041620100000360512010000026041201000004605520100000038162010000010406201000000581220100000640952000000061091200000003540e200000001640a201000006409520000000460d5201000002105520000000460d520100000018122000000000000000000006540e2000000000000000000003040620100000264062000000026041201000002109420100000018162010000003884200000000000000000000210942000000003806201000005415120000000304842010000065091201
  | 7, 10 => 0x1040a20100000610c920100000058842010000004806200000006048420000000620c12010000000084100000000480a2010000026041201000000640a201000003640620000000460552000000000000001000000000000100000560512000000003841201000002100a200000002604120100000000000000000000000000000000000000000000611152010000000006100000003041620100000104c42010000045115200000000381220000000104512010000004885200000003040e20100000260062010000006416201
  | 7, 11 => 0x560d12000000000000001000000688420000000000000010000036051200000006109120100000210d5201000006211520100000604c520100000604c420000000420912010000021090201000000489520000000604d420000000000000010000021006200000002104120100000210c9201000002604120100000604c4200000006409520000000048c920000000460d520000000058952010000006884200000002111520000000068c1200000000000000000000434d020100000344122010000060412200000001640a201
  | 7, 12 => 0x18512000000065041201000006309120000000019152010000063095200000005605120100000048842000000065091201000003040a200000006440e2010000052095200000006309120000000068c120100000620d12000000000000000000002605520100000000000010000004884200000002109420100000520952000000054151201000000180e200000001440a20100000038842000000005884201000000000000100000604842000000064484201000000000000100000604c8200000000485520100000210c1200
  | 7, 13 => 0x30515201000000000000000000650c1200000002100a2010000005841201000000580a2000000064095200000000380a200000000380620100000038512000000015055200000005605120000000000000010000003915201000004605520100000000000000000005891201000000641620000000534d4201000000180a20000000104c4201000000640a20100000048d520000000450062000000021085201000003605520000000000000000000060484200000000180a200000006041620000000324c8201000000000e100
  | 7, 14 => 0x560512000000000000000000002604120100000018c120000000354412010000021091200000000000000000000210c1200000006041620100000000841000000026051200000000000000000000210d02000000061095200000002640e2010000000000000000000180e2010000004841201000000688420000000644c1200000006041620000000420912000000026041201000000380a20000000610d520000000604842010000000000000000003040a20100000610912000000000000001000004500e20000000640c1200
  | 7, 15 => 0x210c9201000006500e200000004500e201000001640a2000000026051200000000580a20100000058062000000062115200000001640a20100000038c1200000000000000000000560d12010000065412201000000588420000000000c110000000650c12010000045006201000006540a20000000324c820000000058c120000000038c120000000620d52000000000000001000003040e20100000324c82000000003884200000001405120000000210d1200000000000e10100000018c120000000604d02010000000000001
  | 7, 16 => 0x3605520100000620d5201000000480a20000000000000010000000000000000000000000000000039152000000000000000000000388420000000451152010000005855200000003540a201000000180a200000000000e101000000580e20000000260512010000001915200000003041620100000650c920100000450c12000000006884200000001040a20100000210952000000000084101000003051420100000620d1201000001640a2000000015055201000000000000000000450c12000000006884200
  | 7, 17 => 0x46055201000004209120000000324c820000000304c82000000000000000000000189520100000048c120000000604c4201000006311520000000304c82000000063115200000000000e100000000008410000000260412010000006884201000002100a20100000604c820100000064122010000061095200000000000610000000314c4200000004209120000000018c120000000534d42010000003884200000000640a20100000314c42000000000000001000006544120100000000000010000064095200
  | 7, 18 => 0x388420100000304952010000000016100000006409520100000610d1201000000000000000000434d020000000000121000000021051200000003440a200000000000000000000604c4200000002640620000000000c810100000000841000000060484200000000389520100000610d5200000000001610100000068842010000030484201000002109020000000610912010000000084100000000289120000000460d520100000000d410000000604c52010000003884201000000580620000000650912000000004894200
  | 7, 19 => 0x480e201000005605120100000000c410100000610c9200000000641620000000344c1200000000000000000000000000000000010406201000000180a200000002108520000000604c8201000000480620100000310c120000000058842010000006884201000000000000000000304912000000063091200000000640a201000006111520000000304842010000052095200000000000e1010000061115200000002600620000000604d420100000038842010000005812200000002100e20000000260062000000004816200
  | 7, 20 => 0x460d52010000063091201000000380a2000000026041201000001405120000000260062000000052095201000000688420000000018c12000000026041201000000000000000000000000000000015055200000002604120100000210c92000000003841201000000688420000000314c42010000062115200000002100a20000000624c1200000002100620000000000000000000021090200000002100a20100000304122010000003841201000000380a200000002605120100000534d420100000650062000000000000000
  | 7, 21 => 0x580a2000000000050100000002108520000000210c9201000001640a20000000604c4201000000380a2010000003806200000006048420100000560d12000000030406201000000000000100000644c1201000000000000100000104c420100000260412010000026006200000000000a10000000210c8200000000688420100000038842000000021085200000002605520100000210852010000060454201000003605120100000038c1200000000180a2010000000000001000000640a20100000324c82000000006412200
  | 7, 22 => 0x610d52000000002885200000003648420000000000161010000021085200000003040a200000000000000000000000c410000000210c920000000210c42000000000000000000006109120100000324c820100000000000000000006841201000002104120100000610c92000000036055200000006540a201000000000000000000000000000000021012200000000380a201000003040e20100000000000010000021016201000000000000100000450842000000003884201000000001210000000038c1200000003040a201
  | 7, 23 => 0x604162010000060416201000002100e20000000000000000000030485200000000000000000000000c5100000003240a2000000004806200000001640e2010000003806200000004511520000000620d520100000104162010000000084100000000008410000000620c52000000021085200000000180a20000000304c820000000260412010000063115200000000485120100000000c810000000210c92000000000000001000001640a2010000026051201000006109520000000450c1200000001640a20000000314c4200
  | 7, 24 => 0x2100e201000006041220000000610c920000000604842010000003884201000006408420000000324c12000000000000000000000000a100000006311520100000310c1200000002640e2000000026041201000002100a20000000000000000000063095201000004508420000000611152000000000000000000000000000000000018c120000000210c92000000026006200000002111520100000314c4201000006311520100000620d1201000000688420100000560d12000000005812200000000480e2000000000000000
  | 7, 25 => 0x1600a20000000310c12000000003806200000002111520000000631152000000006412201000006211520100000610c920100000210852000000006884201000001051520100000450842010000065412200000006111520100000210c520000000620c12010000026006201000006048420000000000000010000065041201000000581220100000210c920000000210c120000000604842010000000084100000006211520000000611152010000006412200000001040a201000000684120100000058d120100000068c1200
  | 7, 26 => 0x68c1200000000380a200000006211520100000260412010000046055200000001040e2010000026041201
  | 8, 0 => 0xe100000000008510000000000841010000000055100000000005010100000000000010000000084101000000000a10100000000551000000000006100000000000e100000000000a100000000004110100000000d5100000000009010000000000000010000000006100000000000610000000000c1100000000008410000000000c810000000000d510000000000000010000000012101000000000e10000000000c11000000000050100000000001210100000000000000000000000000000000000610000000000d0100
  | 8, 1 => 0x16101000000000610000000000d01010000000095100000000011410000000000c9101000000000a1000000000000001000000001210100000000c51010000000000000000000000e1000000000041101000000000610000000000c81000000000006100000000000e100000000009110000000000851000000000016101000000001610000000000541010000000085101000000000000100000000c11010000000012101000000015110000000000c810000000000121000000000084101000000000e1000000000016100
  | 8, 2 => 0x1210000000000c9100000000009510100000000c110000000000c11010000000084101000000000610000000000c1100000000000000100000000d0100000000000610000000000c91000000000041101000000000a101000000011410100000000851000000000012100000000000a100000000004110100000000d110100000000c4100000000001610100000000841000000000016100000000000000000000000c4100000000000a101000000000e100000000000a100000000000000100000001141000000000115100
  | 8, 3 => 0xe1000000000000000000000000a1010000000091100000000008410100000000911000000000051100000000001610100000000061010000000055101000000009410000000000c110000000000c810100000000c910000000000841000000000054101000000001210000000000d510000000000121000000000094100000000000e100000000000000000000000841000000000012100000000001210000000000d410100000000061010000000016100000000008410000000001511010000000084101000000000a100
  | 8, 4 => 0x8410000000000d110100000000000000000000000001000000000a100000000000000100000000511000000000041101000000004110100000000411010000000006100000000000e1000000000000000000000000a100000000000000100000000121000000000000000000000000000000000000c11010000000016101000000000a1000000000000000000000001610000000000121000000000084101000000000e101000000001610000000000d5100000000000a101000000001610100000000c1100
  | 8, 5 => 0x6101000000000a101000000000e10000000000851000000000115101000000000a1010000000006100000000000e10100000000061000000000016101000000001210000000000c510000000000d51000000000012101000000008410000000000161010000000006101000000005510000000000c510000000000c91000000000000000000000000e101000000009010000000000911010000000050100000000005110100000000061010000000084100000000000e100000000005010000000000d010100000000d4100
  | 8, 6 => 0xd110100000000c410000000000501010000000012100000000008410100000000d01000000000006101000000000610000000000d4101000000008410000000000c1101000000000a10100000000d51010000000084101000000000e1010000000012100000000000e1000000000114100000000000e1000000000090101000000000a100000000000e100000000000a1010000000012101000000000610100000000951010000000016101000000000e1010000000095101000000000e10000000000c8100
  | 8, 7 => 0x5510000000000511010000000006101000000008410100000000c4101000000000e100000000009010000000000c8101000000008410000000000d510000000000c51010000000114101000000000a1000000000000000000000008410000000000c9100000000000e1010000000114100000000000a1000000000006100000000000000000000000d01010000000016101000000000000000000000c11010000000000000000000000000000000000c81010000000054100000000000e1010000000085101000000000e100
  | 8, 8 => 0xe101000000000e100000000001610000000000841010000000055101000000000000000000000c1101000000000e101000000000610000000000c41000000000016101000000000a100000000000000000000000c9101000000000e100000000011410100000000161010000000095101000000000000100000000c110000000000c1101000000009510000000000061010000000041101000000000610000000000c110000000000c1101000000000e10100000000c41010000000000000000000000e1010000000016101
  | 8, 9 => 0x121010000000094100000000001210000000000c11010000000016100000000001610100000000c810100000000c1101000000000e10100000000851010000000041101000000000a101000000000e1010000000055101000000001610000000000c510000000000c5100000000008410000000000061010000000084101000000000a10100000001151000000000000001000000008410000000000841000000000006101000000005010000000000000000000000041101000000008410000000000000010000000090101
  | 8, 10 => 0xe10100000000c8101000000000000000000000161010000000090101000000000e101000000000610000000000c9101000000011510000000000c41010000000006101000000000e10100000000841000000000006101000000001210000000000c4101000000000000100000000c51010000000006101000000000e101000000009510100000000911000000000050101000000000a1010000000150101000000000a10000000000841000000000041101000000005110100000000d110100000001141010000000094101
  | 8, 11 => 0x100000000c110000000000000000000000006100000000000a10000000000d010000000000c110000000000841000000000114101000000008410000000000c4101000000000a101000000000000100000000c11000000000000001000000000610000000000c8101000000000e1010000000085101000000000a10000000000000000000000084101000000000a1000000000006101000000000000000000000000010000000094101000000000610000000000c1101000000000a100000000008410100000000c1101
  | 8, 12 => 0xa10000000000c11010000000084101000000000e10100000000000010000000012100000000000a1010000000084101000000008410000000000000010000000006101000000000a1010000000006100000000000a10100000000000000000000084101000000000000100000000841010000000000001000000008410000000000c9101000000000000000000000d5101000000008410000000000c110000000001141000000000000001000000004110100000000c4101000000000e10000000000000010000000006100
  | 8, 13 => 0xa101000000000a1010000000115101000000000610100000001151010000000084101000000000a1000000000084100000000000e10000000001151010000000041101000000000a10000000000c110100000000c1100000000000e10100000000c410000000000c51010000000012100000000000e10000000000c11000000000006101000000004110100000000061000000000085100000000000a100000000008410000000000841010000000115100
  | 9, 0 => 0x100000000000010000000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000000000000000000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 51 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 317 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 317 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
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
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1028 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1024 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1028 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024)))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 432 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282342592940811444375267683281666048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104897__k11_aux

theorem PEqualNP.Outside.V_meta_104897__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282342592940811444375267683281666048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282342592940811444375267683281666048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104897__k11_aux.upper, PEqualNP.Outside.V_meta_104897__k11_aux.lower⟩
