import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104864__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffcccccccc00000000000000000000ffffcccccccc00000000000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccfcfc00000000000000000000ffffccccfcfc00000000000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f0f00000f000f00000000000fffff000f0f00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffcccccccc0000aa00000000000000ffffcccccccc0000aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000f0f00000fa00f00000000000fffff000f0f00000fa00f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccfcfc0000f000f00000000000fffffcccfcfc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcccfcfc0000fa00f00000000000fffffcccfcfc0000fa00f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(18, 82), (34, 98), (48, 112), (50, 114), (66, 82), (66, 98), (80, 82), (80, 112), (96, 98), (96, 112)]
def r1sG : List Nat := [18, 34, 48, 50, 66, 66, 80, 80, 96, 96]
def r2sG : List Nat := [82, 98, 112, 114, 82, 98, 82, 112, 98, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88246016041554]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 80, 84)] (by decide +kernel) (by decide +kernel) low_114

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (20, 84), (28, 60), (28, 92), (36, 44), (40, 44), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (68, 84), (76, 92), (76, 108), (80, 84), (80, 112), (88, 92), (88, 120), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 20, 28, 28, 36, 40, 48, 52, 52, 56, 56, 68, 76, 76, 80, 80, 88, 88, 96, 100, 100, 104, 104]
def r2sG : List Nat := [44, 84, 60, 92, 44, 44, 112, 60, 116, 60, 120, 84, 92, 108, 84, 112, 92, 120, 112, 108, 116, 108, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [96878229204052, 96980836822128, 61694393996332]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x65563edd
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001111111111111111000000000000000088888888000000008888888800000004400440044004400440044004400440202020202020202020202020202020211110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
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
  | 0, 0 => 0x1e3e77ff800f80fe18cd8b4c1ccf83c000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2befe77ffd4afd4febacdaf5cbddfd7dd4a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (25, 57), (26, 90), (27, 59), (27, 91), (34, 98), (35, 99), (41, 57), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (66, 82), (66, 98), (67, 83), (67, 99), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121), (96, 98), (96, 112), (97, 99), (97, 113), (104, 106), (104, 120), (105, 107), (105, 121)]
def r1sG : List Nat := [18, 19, 25, 26, 27, 27, 34, 35, 41, 42, 43, 43, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 66, 66, 67, 67, 74, 74, 75, 75, 80, 80, 81, 81, 88, 88, 89, 89, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [82, 83, 57, 90, 59, 91, 98, 99, 57, 106, 59, 107, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 82, 98, 83, 99, 90, 106, 91, 107, 82, 112, 83, 113, 90, 120, 91, 121, 98, 112, 99, 113, 106, 120, 107, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [115772343997026, 82580061381202, 98076034945648, 98180426392146, 115832237740656, 73887050840402, 81613696481618]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 7
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3cfa38e4
  | 4, 0 => 0x33e7cf0a094de0c8
  | 5, 0 => 0xf7656649e8dda7bde76a7c2976e9a0824acd9587406dc7aa003b76ee
  | 6, 0 => 0xd717d1f4c8901368c71ce7d48122bd3d569c0c2d3536a42f20203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303030303030303030303030303c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000f0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0a000a000a000a00f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000a0000000a000000c0c0c0c0c0c0c0c0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000f0f0f0f0f0f0f0ff0f0000000000000f0f00000000000000000000f0f0f0f000000000f0f0f0ff000f000f000f000f000f000f000f00f0f00000f0f00000a0a00000a0a0000a000a000a000a000a000a000a000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2615424304
  | 5, 0, 0 => 0xd2468524c685602485050468b5502a695502487550246355
  | 6, 0, 0 => 0xd24a6e624ca6e57024ae5060024685504a6eb56024f6e56024ae756
  | 7, 0, 0 => 0x24a6e56
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 32
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff0031c4100003ff38efbffffff00000003fc03ff03fffffff0034d3fc0003fffc000ff000000d00003fc00000
  | 0, 1 => 0xfffffff03cf333333036db6000000fffffc000003ff00000ffff0000ffc3c3c3c0f3c00ff000d80db03030000d34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0031c4115557ff38efbffffffab6baeabfd57ff53ffffffffffffffeaaabfffd4aaff55ffd4fd5557fe28aeb
  | 0, 1 => 0xffffffffffff33333176db6000000549452aaa803ff5140055550000afc3c3c3d2f3caaff55ffd4ff03030152d34
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x598e659c468b624615d508f2
  | 6, 0 => 0x60d528e84f0f0f5c41e4e9c000801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (20, 84), (21, 85), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (41, 45), (41, 57), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 57), (56, 60), (56, 120), (68, 84), (69, 85), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 112), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 25, 28, 28, 29, 29, 36, 37, 40, 41, 41, 48, 49, 49, 52, 52, 53, 53, 56, 56, 56, 68, 69, 76, 76, 77, 77, 80, 80, 81, 81, 88, 88, 89, 89, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [44, 45, 84, 85, 57, 60, 92, 61, 93, 44, 45, 44, 45, 57, 112, 57, 113, 60, 116, 61, 117, 57, 60, 120, 84, 85, 92, 108, 93, 109, 84, 112, 85, 113, 92, 120, 93, 121, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [98189016312916, 98084660194416, 97982035799124, 115574572330041, 61694408997164, 115574774184236, 98084658435184]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 2
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe6b5a68a6f74985a
  | 6, 0 => 0xeeaae7c2d61221bdce189fc0ab927ca7a22344f88b63455073bf584e3d78b30f37fc57c6
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc000000000000000000033003300330033003300330033003300cccc0000cccc000088880000888800033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00032003200320032003200320032003200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc00000003333333300000000333333330000000000000000cccccccccccccccf333333333333333222222222222222200cc00cc00cc00cc00cc00cc00cc00cc3030303030303030303030303030303c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ca2222222222222222222222222222222
  | 0, 2 => 0x33003300000000003300330000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x860940a4188205
  | 6, 0, 0 => 0x83805006218287818660a1c06690660a188330580620c2858188332140620cc9081883305076
  | 7, 0, 0 => 0x83305006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fc0000000f03c3ce039f3003fc0198198ffc000fffe00003fc0ffc1fcc0303c0031f30f003f1e07efffffff000000
  | 0, 1 => 0xffc03f003e03003fff0001ff000000ffffffffffff19b59a0fc3c31fc60cf0ffc0e1f810cfb33f1fb7ffccb33219b59a
  | 0, 2 => 0xf00000e03800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaffd795414cf53c3ceabff3aaffd7bde1dcffeaa8fffeb3aaffd7ffe1fcd5343c6abff35f157f5e1fefffffff95414c
  | 0, 1 => 0x550028001e0300155700014c0000006abeb3ffffffbdf5de0ac3c315400ca0ea80a1e010dfb77f7fbfffccb33239b59a
  | 0, 2 => 0xf52828eabeb3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 5, 0 => 0xdbdf8720
  | 6, 0 => 0xf476c5d5c3e03a50b31c75feaed23dd2328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x90100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (20, 84), (22, 86), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (66, 98), (68, 84), (70, 86), (70, 102), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 84), (80, 112), (88, 90), (88, 92), (88, 120), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 66, 68, 70, 70, 74, 74, 76, 76, 78, 78, 80, 80, 80, 88, 88, 88, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [44, 46, 82, 84, 86, 90, 60, 92, 62, 94, 98, 44, 46, 102, 44, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 98, 84, 86, 102, 90, 106, 92, 108, 94, 110, 82, 84, 112, 90, 92, 120, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [110330434966128, 96886852693076, 97076535252050, 63902007712812, 85994343902306, 110287653982818, 110330872081492, 96989460311152, 96886850726996]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 12
  | 6 => 71
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8d46c372
  | 4, 0 => 0x8bd5236a2f0e76e9
  | 5, 0 => 0xffe143fed8c02cb5c216299cc1c9f1177c20f55879faf88f78c026bf72526862654aed524550eb7f3ff8f2b7142b7c82
  | 6, 0 => 0xda62362dd6936ff5d53f521ed2f2f7e6cfe75956c0e5ddb8bf64e6d1b9965a73b6213bcdb43e61abb08fb199b03bfec1afefc63cafdfe764adb1ba19abe7c392ab9b8b0da83a19d8a419e3219fe2d8ea8894dcf88870eb76833ce430817553a18091dd527cb03c9e7bbf91bd77c76deb6c6c48bf6be1709766e5fbe45f2f28d55de93095589137cd576f6dfb575783cb5370c2775204903b51b857b64d54fdfa4b190a204900c2cb447971ea412bec663e29456d37c11af0365b9890360f600b3376c0a42f2285752e716b0e2e1ec7dc2cc3c19829ca8cad233de51b20b6c2f510878fbf0be9289f0bd32a630794ed70055a1b15050de290025151a70114de3f
  | 6, 1 => 0xfdfd1678f4708304f161cca3f0da0ac0ef9b86e2ef1d8f74dae7ab24
  | 7, 0 => 0xfb022fcef5aa3706ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb777b356663fab46e635d6ed14d54fdfa4900c2cb45cf79b544996c48407e18383b20f4e134e3af23183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b41414001414140014001400140014002222222222222222000000000000000050505050505050505050505050505050a888a888a888a888a000a000a000a00155555554000000015555555400000002a2a2a222a2a2a22280028002800280055550000555500000000000000000000
  | 0, 1 => 0x8888888888888888888888888888888955555401555554015401540154015402aaa80002aaa80002aaa80002aaa8000555555555555555500000000000000000000aaaa0000aaaaaaaaaaaaaaaaaaaa01540154015401540154015401540156800280028002800280028002800280055005500550055005500550055005500
  | 0, 2 => 0xaaaaaaaaaaaaaaaa44444444444444444444444444444446aaaaaaaaaaaaaaaaaaaaaaa80000000500050005050505050005000505050508888888888888888888800008888000000000001555555540000000155555556a802a80000000002a802a800000000055555555000000000000000000000000
  | 0, 3 => 0xaaaa0000aaaa0000888800008888000155555555414141415555555541414142aaaa222222222222aaaa22222222222444444444444444455555555555555550000aaaa0000aaaa0000aaaa0000aaab55555555555555555554000155540002aaa80002aaa8000282800002828000055550000555500005555000000000000
  | 0, 4 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0001555400000000000155540000000000000002aaa80002aaa800000000000000055555555000000005050505000000000aaaaaaaaaaaa0000000000000000000155540001555400015555555555555556a802a802aaaaaaaaa802a802aaaaaaa91111111111111110000000000000000
  | 0, 5 => 0xaaaaaaaa88888888aaaaaaaa8888888955115511551155115511551155115512aaaaaaaaaaaaaaaa82828282828282800550055000000000055005500000000aaaa8888aaaa8888000000000000000151515151515151515151515151515152aaa80002aaa80002a8000002a80000055555555000000005500550000000000
  | 0, 6 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555555555555500550055005500aaaaaaaaaa00aa00aaaaaaaaaa00aa0155551111555511115555111155551112aaaaa802aaaaa802aaaaa802aaaaa8055555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8600540840c04
  | 5, 0, 0 => 0x3543d231422044c05204480154244400554443d0014218f300508e10015423440cc52c2204154210a005508424015422070055
  | 6, 0, 0 => 0x843ca30065c23443ca608d3843cc608424f30063483c748c65c234424f65c22043db609a2043c060881193cc608811630060982043cc65c23481166348112305608d44430560883c7300654d2043d06
  | 6, 0, 1 => 0x3443ca48c634424f48c608d207305636110f48c62c22043cc62043db48c609110f6cc608810f300608d20432065c234810f608810f7cc67823493cc609d34810c670234810c634811648c608d44458c6
  | 6, 0, 2 => 0x5c235110f608810f32560883c76cc63481243cc608d10a305608d2161cc608d10930565c22043c0608d2043e3608811b30568822043cc634810f48c608810f400671708d204608e10f30060022040055
  | 6, 0, 3 => 0x35110f48c65c234810560843ca6cc6088a443cc608424f6cc6348a043cc635110f310608d11628c69e62043cc608d10958c608d20400562043d2300609110f300689708810f60881166cc65cd2043d26
  | 6, 0, 4 => 0x5c23483c7608d8443cc608d10fb0c608d2043eb608da893cc608810f6cc608810c0056
  | 7, 0, 0 => 0x8d98810f31c2c8d2043cc700d2043d2318008d4443cc609a34810f31c2c4d2043cc70022043cc01805c234810f60b034810f31c2348a843cc708d2043db31ef08d2043cc754234810f31c236e2043cc708d22d10f31c008d2043cc6
  | 7, 0, 1 => 0x8d10f28c600234424f318008810f6cc69c234810f31c008d20458c608d204d4f31c234810f48c70023483c7319708d2043cc708d2043cc41c008d204305608dd0810f31c234810f3007cc234810f31de08d2043cc7
  | 8, 0, 0 => 0x8d2043cc6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3fc31f87c4240003c000003c300033d80000001c03ce0783bdb0003fd80003c3ff00007fffc000003fd80003c300fc000000000
  | 0, 1 => 0x33de65b736e0fff0781c3e300fc007fe03fcffffff8000000ff03fffffffff1f1c0f87e3c1c0003c000003c3e0e3f0781c3e3
  | 0, 2 => 0x7fffffffffcc219a48c9ffffffffffc000003ce00003db00033de64033400ffff80003ffe00000781c000ff00000000000
  | 0, 3 => 0xfc006640334ff03ce7ffffdb00033dfffb73600033dfffffffff03ff801fc03ffffffffe03fc00fc0007803d800fc007fe0000
  | 0, 4 => 0xfffc007fffffc0000007fe0000ff03ff8000000ff00000783800fffc00000000000fc007ffffffe0fffff81c3fffffcc20000000
  | 0, 5 => 0xff033dfffff36e0e3fdfe5f7f7ffffff8783bdb1f000007e3c0000ff3d80000001c03ffe7dbfff00fc0078003e0ff0000781c000
  | 0, 6 => 0xffffffe65b736fffffff81c3e3ffe3f07ffffe300ff3dfffb7fee0fff07ffc3ff1cffce7fe3bff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa3b431d070424584bc62f8dbdb25273dc4526345c4bce2f8fbdb6d67fdeedfff7ff92a97fffd437d6fffefdffff92fd56d5602bc
  | 0, 1 => 0x25273de65b736fafff6fffdbff92fd56ffe03fcffffffd5726bc6d02a92a9fd43171c0f856241c4843c02a8dbc3e8e3f07a9dbe3
  | 0, 2 => 0x2a8d943dad8c219a48c9fffffffffffff484bc62a8dbdb25273de652734006d5680002bce882a07a9d943ff92a95572400
  | 0, 3 => 0x92fd56f7603bcffdbef7ffffdbb7b73dfffb77625273deedff776d02a9001fc03fffffffff27fc92fd56ffe03fc92fd56ffe03fc
  | 0, 4 => 0xfffffffffffff9290007fe01406d02a90012400ff92a97fffd43ffffffd5726bc92fd56ffedbffe8eff6fa9dbffdad8c21120088
  | 0, 5 => 0xffb7bdfffff77ede7fdfedfff7fffffffffffff1710090562400b7ff7fd5726bc7d6fffefdffff92fd56ffe03fcff92a97fffd43
  | 0, 6 => 0xfffffff77b7beffffffffffffffff3f97ffffe3b7ff7ffffb7fefafff6fffdbffdeffdeffefbff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
  | 5 => 8
  | 6 => 49
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbbcd95419cfa4337899d56b05f2f28d556539cc5418667b92db681ea084994e9
  | 6, 0 => 0xfb022fcefa80ba8ff5aa3706ec6af062e399ed5fe0379701de441b76d80956a6d37497c9cf097fc5cce14829cbfa0de6c9dcc0d1b07a5041affe837bae5a0ed7ac59e2bfaaa68ab3a44baa91a2731a4e9e39823797485f95950589cf8eac80a88329b9df796520e378a8109f7829dace777b356674da41bc721a0e6b70fa73636806fd8b66e4770a60b214fe59c88df7556cd20e51f8bd794b8d866247d0e34d449e8a5c321fc6b12c77891328dd5a3c28952cea1c041e2e195438b614e06d240242f662
  | 7, 0 => 0xffa47019ce630649be7047f6a95904f9a6db65158a8e20287d931250743552236b3ea21160b05f565f4485972faee1db2ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9010000001901009010090100000019010090100
  | 6, 0 => 0x100001000000000100000000020000000001000010000000001000020000000002000000000100001000020000000000000020000000002000020000200001000000000100000000010000000002
  | 6, 1 => 0x200002000029010000001000000000200002000000000100000000000000100002000010000200002
  | 7, 0 => 0x1000010000000002000020000100001000010000200000000000000000000000020000200000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (25, 57), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (41, 45), (41, 57), (42, 46), (42, 106), (43, 47), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 43, 48, 49, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 58, 58, 58, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [44, 45, 46, 47, 82, 83, 84, 85, 86, 87, 57, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 44, 45, 46, 102, 47, 103, 44, 45, 57, 46, 106, 47, 59, 107, 112, 57, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 60, 120, 59, 62, 122, 82, 98, 83, 99, 84, 85, 86, 102, 87, 103, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 84, 112, 83, 85, 113, 90, 92, 120, 91, 93, 121, 98, 112, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [111391477355106, 98093485927508, 115574774184236, 89367085470802, 47413474765881, 97990659288149, 111287622787696, 87098167274594, 111434695453780, 81613696481618, 111434258338416, 97990657322069, 78302277155154, 98093738503252, 115698554200688, 63902022711596, 98093283683440, 98196562455636, 98196766479442, 115789520261738, 111391343137378, 114479557065004, 87098165645922, 47413642737964]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 232
  | 7 => 924
  | 8 => 505
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x41054e4b408a18f53f400a783d2f7e003d0697e93b8adb3e3b0e78373aa1638d3a6e662339f35e4839d55cb337ababdd3701c371369bd17334726fcd3417139f336b8a02307d121d302150a52f577b092ee76f8c2dd64f552ce4040c29fdea5129630d132720f59f257de6762540b77c23dbb5aa23a7eebe22ff153e1ed2bc591e706cfc1c1dc3f11b16688019e259cb185704d117f6bf5a1727f956171e68f2168247c714384f3713fab6d2133f3991131f4d29130c8f7a122f5f27119b2d2e10591fd60f8857ab0f49456c0e9869ed0bccfe5c0b81095d08e809e80843ffd707fae19b06aeda6f06615761038ba6e501eba50301c6b55201b1e652014ff85f
  | 6, 1 => 0x89935718880959f986da593a8665d91e85573e378555feb484a0a149842a2a98831a502e8271247c818b75dd7f9ec73d7d8ca2467d864b2a7c7cc7dc7b5ea5627a923dc176da8aec76d4d81d76cc867a756cf26371a0851d7009635a6e4ea3886dc6e6656bbb556e69951f4469127b516901380065785f7762c2c7b9625508b6620f4f7461e807f660ed7346604a20315face4fb5da319b15d8e2e015c48ab4c5bdaea035b1a41535affaada5a2ee370594311d45822fa9f57fbbaa257e91b0f575c547256ebe038558cff3c53c019bc534f659552dfba0a52c8679651507658500a25a04cb1dd4347ba9e754642ad3744f09993447c93e4432882154266cd14
  | 6, 2 => 0xda2ec780d809d7f2d5b20becd5a299cfd5750786d482d852d42aa891d34e9126d31ace27d30577ecce0f6823cbdd53ddcbdae5bdcaee9343ca13bf48c9deb8d9c8c1175bc7953c4bc78df739c18e893ec0a1650bbec7f37dbe650d77bdafe6bcbd55330dbd0eed2fb96108cfb6703472b5c1c70eb2e978ccb2b0f3a5b2a21d9bb0b9a3d9aefa7f8bad6b7ad7acf4bd2baa4f8a7ea9c3b083a74b81dea19f06f9a0792114a00aa3999f6c8eb99efe92c59e8710619dcef5139d0b7e099c67279b9c65bfc19a15b961994391b898508fa397be5bbb97316cc190b0a56f906507589030df6a8ffa1e2d8e35c8978d81ec268d7eed9d8d7a59078cdb9e198c1ca8a4
  | 6, 3 => 0xfff3d9bfff563dabfd448e65fab2700df91232ebf87dddc4f739adcaf6ed9aebf6422f3ef5d78a13f5c062c2f53c62a0f490ecd5f3cb96d8f1b6cbe3efa4a6ecef47644aeb4df58eeaf66373e9c7b0bee7ed28b5e704dad0e4935dbee44672fae3dc1b47e269f9f7e1c1183be043ab03dfa2264ddf9b08a2df4548b4df1f3499dea6f372de13410ddcee785bdcbaed90dc391adedc011c16db0bf9dedaf6f65d
  | 7, 0 => 0x120f6c5a11bc74d3115a7d081135b87b1129b4bb10c2f50510a46f9e10820ec2105fae6e1043734310048b0e10037fff0f4dab8f0e9ba7580e6fa2b50e25d8790e150fb00df55ab60c5044100bee46010b37ca880aef37990a8e0b530a8a9ccb0a35e04f0a3338700a16031a0a15f3e70a03363809e8b8d709a42ae609a2783c09928d3a098f4acd0909518d089a90f10891d3ec0877477e0843ffd707b3f6a507392e7e0728576d06eb86ba06e007f306d0221406cb4f9005f27b2705b0d54a0585680904cf7e7604c119b9044817e303acee8a03ac647f02c3a51a01d9bbc601cb171101520e14010131ed00bd337000b2724200a618750015216400086ca6
  | 7, 1 => 0x21b89a8621af3d442174f911210621ad20cf6a4720cd21e820bbe78c20ae554020917237204a2fe52022f7f5200418631ffdbfd21f72cf5a1f5c86281ef403fe1ea56c551e2e27a11e18285f1df8bd821df416091db97ebd1d47b5bc1cfaceec1c748d341c71e4881c355ec21c2ddfdb1baa94c31a8af6b41a20e2ee198b4d5c191b9f8b1901e0c218784c761815c0da180bc52117f3691517e67a6017e63dee17ac9467179f56e0175f864b175e0d31174f9ed6173fb09716b96edf16a1085116672ff0163d2d1715e1007b15d145f615c96317159bd474158ea45c14eff6b114e9bf2213fdc1771385109f13608136135ca781134094ce132dd71f1250a6cc
  | 7, 2 => 0x3315346132c06a06328181fc325fc72432399eb131980a4b318250eb31292e7f30ea050630d6ab4330c18748309e59c230298b253018180a2fe70c722fa77c282f5384f62f48603c2f3605002f08b7312ea2529b2e22eb642dfeff862dd4e77b2dd1e7c02da28bf22d054bb12ce0e2382cd8c6212cc663a72ca68d6a2c4266572bf764412bdcebf62b57f9062ae907422a6230c02a5c92ff29e83dbe29e3487529e0b7ed29bb7521296ceded293bf0c229018c1128e7344628c747de28c575b728b48a2f28557edd27e6dd352773b8db274327e326fe810e26668a43262a02d82604191425de164a259f2e1b24d9435124a7126b249ed59223daaaca222e29c8
  | 7, 3 => 0x4598f8e74575c7ca45553f88453b952145381c6444c5664a449aec0f448f6a4143cd15fb434e2aa4434c0281428bfec1428814b9426a4032425f6d374251943e41fe401641dca50e3f6e21d43f66c3a93ec509dd3e64f3fa3e43a00d3dbcd7213dab0aa53d6d90453d3953f53d1f488b3ce05d593cabcc2d3c766e513c763adf3bdd2c653bac22e33af7f12a3ac2ab323a973dfe3a14a5ed395d73d2390150a338d819b0388cd087388b9820386169bc37ccf382378e1405377e35a03718513936c2c61036bd191836ae1e53365c1b0336269e4a361f61a73615600935eac76034b1ebf2347ab70e34726fcd33a14aa8338cd1a7337549813352c396331ca41b
  | 7, 4 => 0x5b91b1505b2f385c5a7aa1765a1e5a1559e265be59cc6a3c59b96e77591952a056cf2e8f56b5173b56b3e7e056a610fd55eca32755e7161055ae46e1556ef3b354ff352254ab2a7e5497707f539ee27653416915533f520a52bf249c5230629b518a81b55172d6705171bdfd508636e15083e82f50495e4250216f3b4f9b58fd4f8217a04edadf1c4e04f6154dab52544d6c88044d4045134d00fea84ca055284c9b77ea4c905d3b4c83a5fa4c6437ef4c5619084b9847dc4b5bdbda4b4d97c54b4226204b1f58a54afd6da54a8bac234a77870c49dd75b7494dc8ea493bd0c7491384b748471d164842a79c477a0f9a4776b23b4663f4dc46250cd245a8854c
  | 7, 5 => 0x708c04e0705a60a2703d20ac702f26526f0d31046eb7ed136ead52ac6e93a4626dd475796db9b56c6d9f73646d5cf94d6cf2b7d16cf2899a6cec92016ce793366cc13a4b6bb1d24d6b828e3b6b7f01cc6b6532df6b34f9f16b12ba756ace234b6a5d6d8d69be48e169b666e9697c30296931d89668da22de67501ccf6747949566e2dce066183a72659cd13d6599a71c6526cf0a64e9940364271bc16403b65763f6989a63d7187c637cb3906368653462e40f5e62e09b42623f3de06236c44d61e7721761b945d7612176f460834485602730d05f64ddc55e7a70745e240f755e0842b65dca229c5d745ae15c6f06355c69f2f15c51a3b65c27e4395beaa7ec
  | 7, 6 => 0x844e2534840328a083a8ae4f836bd5b083631c42834dc40283134f6282efcd1082c43cda82a48f0e82649a20825b77e982517189817ed1328168d1ec8142ead880b06233804ad9dd7f19fcc57ebd748f7e01dd267dd0fff87dadb6747d967b3d7d7f39fa7d5c7fdc7d0d2faf7cb92cc77ca4138f7c5e48357c4de4f57b36d8787b205a2c7b0fbf7b7a5ea1907a2dbd727a12264779f31e1879bc33b479405c1378804a33786ac26e77f61e0377a16187776eb770776d562d76f61fc276f2570576edce1f767f722f763c3336762c3d857570a549756f97c575336791751f57d8743ee0ce73c3aba07372886072723b47720bcf6a71f0a60171d4fb06713c407e
  | 7, 7 => 0x937bc7e493499782934052909248a43491d10b0191b934fc91945fd991748ace91462c02913362cd91238f3e91109a7f90b53a4990864efd9064906e90243caa901b65d28fd751e68f6d2afa8f4736618f156fc48ec594d28e51afca8da333cb8d69410a8d32f1478c82decf8c76b69b8c4661908c3df0498bbe78ee8b487a818b33a43189fc154189f3052f898c180c8972a06888dc4f8288856b3a884634b0880cee8687ef607b875cc5a7875bae168739ef878710474286fba0df86e9adc286db18588687d549868720c3861c2e0f8615c61d86035a9985eadf0485d803ac857885dc85774659852758b684eb44ee84a63bd9848f9194847892e48472edc6
  | 7, 8 => 0xa44f2b4aa37e9414a3248fb8a2d7f20ba2349ef6a209c314a1f52c42a1c4a359a1bba7cca1b08377a14e09a6a0ba5741a0801229a03607f4a02beb3e9fe9ec669fe3b1b99f8d98769f73db939f6208409ef1b5419e55863e9e4b06549e1e2fe69e176ecb9d833d0d9d38b1819cea299f9cbc98229ca0039b9c8707669c8253ef9c0dd3d39b7673659b5a5bf79b0d9c679aff38ec9ae14e4e9add7a5d9a5d01ff9a552cae9a3e72399a383f6a9916efcd98dce247987606ad9871d748981c1dba97cdb1f89748622597014a57970011f096d51fb796c5f82596b6da38965f42d896416d52960312b095aa9881957ad50395738f3a95588faa9503056194e919d5
  | 7, 9 => 0xb60c7992b5b29e4eb5b165e7b55bb435b4b86120b46dded8b3dd09e5b3225e76b30ac071b2d23b4ab2c13eabb21ad128b2115aa0b1dcdac7b0daeb7eb0040d53aff5525cafa095e0af6debc9af5b809baf1c85d1af1bc730ae34a141ae322b3fadf88a58ad911e86ad49e388ad116071ac9d4b7eac65e7a8ac5bd2c7ac1fcc24ac1622fbaba17a17ab392a54ab2fb116ab2b35feab064891aaf7b587aadd1ef4aaa4d52daaa39cc6aa9420a4aa6fcce5aa4bde91aa1d5a1ca9e9659da9e4f828a9ac6137a959d997a8e9570ca881cff4a82e5aaba7b04a97a6b7216ca668c145a664adcfa641fffca64064c5a638dc61a5f12649a5eb437ea5603e3ea4d55030
  | 7, 10 => 0xc945605bc9288a81c8ed17fec8c84686c8c49cb4c825cba5c813aa97c800b15fc7d6f5bac7b683f0c7a59af4c6127289c5f4c71fc5687563c56630fac55a2346c5464492c537b917c53386e3c53154c8c4d47b91c4a27a40c4972eefc47efdb2c42598aac3877ec6c2d18c7bc244f79fc220d8d2c1dcdf04c1af5cdcc1894602c0c99b53c0a1650bc0979772c05b6139c058f1bdc047c27ebfcfa4e1bfc356fabf16cc31be8be309be86551cbe001364bd767ab2bd492427bd3034d4bc7cbc86bc7877c8bc21c0afbbd46856bba7e2a8bb53d56dbace1b3bba5aac42b9113bbdb8d0c4b4b8c509b1b8648361b84bc6d0b7ec05d7b7c8b347b754e947b6a0808b
  | 7, 11 => 0xd87068ccd82b1f97d7f715ffd7a4dddfd79fc674d65b3f0fd654ba97d615db57d5fe0f03d58069dad52c3a82d517a3b0d4f3ebffd4cc00b5d475fa2fd46a395dd44bf036d43ee6d4d40d082cd3e51f19d3a750bdd39c51fed33c15ccd323907bd240b5b8d202a09cd1b51155d1b04c1cd16d7dc2d144a0a0d140a754d130158dd10ec562d1012d1bd0f9b3c2d0d19668d0a536ebd0563805d030ace8d0298d22d020475ccfcce651cf6c9496cf64d7cccf38cdaacf007eb0ced644e2ce860bb7ce675148ce30afc8cd2dcdf1cd2b12f3cc660926cc478247cbfc2d62cbd7cb9acb48cbdbcb214f4fcaef4076cad1201bca6ad993c9f7080bc9da876dc9bb2ccd
  | 7, 12 => 0xe89776d5e84f7ceae84acca2e8321083e7f9ecdfe7f3f112e788a9efe74ea068e7014dfae69a9e60e668c321e62fd004e5d3c32de592816be4fb9a93e4d7559fe485ba91e45fc683e411372be3fd62ece3e02e5be31ab5a9e2a5312be2a40986e24b12eae21090ece1e899f6e1c859c1e182e072e17911d7e08e32fbdfdd4bbcdf50ce6cdf407c3edf358e02de6be389de50faa1de096a95ddf24ff3dd9a92e1dd777b33dd5f9754dd5f7297dd5c091fdd3d3700dd0fc000dcf620c1dce627f1dc198727dbb81640dbb49797dba99926db2e107ddb2d4183db2135bedae8fa02dad2c205daa84752d9ec8cf9d9804336d969bdaed90dbaecd8b3a6c1d8b3461a
  | 7, 13 => 0xf70fa131f6ea807df6be407ff5ef30d3f55daa45f4dc82a0f4d3bca8f4cad83af4c72f4ef4b52652f48dc47df477ac21f412e784f3a53ff6f380d692f3667e36f3250db1f2f19ae5f2ec0243f2c866d9f2967310f2536c16f2467e6df2366f09f1e4141cf11a2739f0d25e2af0b3f493f08e2ed0f008d9a9efeb3a30ef748482ef55f99cef189e53eed6506cee764cdbee0f2c2aedf7ac00edc55d3dedbdd211edb1d2a7ed970bf3ed4a3ecaed0848f2ecc85af6ecb0f16cec581153ec1a55b1ec0c0acfebadf6cfeb59dbd0eb477ce2eaf33fcaead19e9beac536a7eab89a10ea72985bea4dbb54e9e8f863e9d2a346e9b9662de9003228e8b96856e8a85c02
  | 7, 14 => 0xffb18372fe8e9fb3fe3e28e3fdb433d5fda52802fd9c6aa0fd450104fd0886c5fcd36892fcb2b799fc792c06fc6db308fc67ec09fc5978d2fb44f4a7fb160008fa824da3fa5e78def98b3b6cf9573119f9337a90f929fa26f89f2569f85763bff810ae04f7c4f1aef7ae3510f7481018
  | 8, 0 => 0x29cf964b299e18fb28e43b1e28d33cda28c93b4a27e9a6bc26c7b764261184d22603f20d25eb3ab625b8ea7e25050bbd24582c84242898c8211ed87820d53b2f20d44a152073dbac1fdcceb81ee09f861d6cc1251cf51ab41bcad3701b1668801a69146e19cec221191da05119056fde179e9253168f19c1166078f41634e8be15c9f8f414e4c63814a557e013e03d4013d5d67113b0aa69137eadc712afea6012034bf41134d98b10cf47f71081f41a105fae6e100673930f5b4b4d0e5087eb0d4b7f020c5d09e50b0609310a7c280e0a1fa6d609362f25090539cd072f7f9a0681adb404e2615e040b5797039fa6b502c61e3b0207384501203cb500d286c1
  | 8, 1 => 0x485d335648262bfc479eb2bf479b573f4747e7a84729fcca46a7880d462a81b7454ab35b451c491b44a1f912431145a44210a9cf41dca50e41bedf38416b83fa41579f7d41484fe74129e34b40bb7374405751c53f3c68383ee651823ea9d6383e8e344a3e70b6583de0fba83db6d5af3d4090303b6409d33ab903833992875d394fb8b438fa1ff638b59803379bce513758d8c136cf65f835fd66493570ed5834ee810e3415ef493380ffa7333debc0326090e231b11721316461b030f8a7682ecb0af82ecb07db2e8161812de250752da4c5112d9c2f0a2d5db3a82cfa0dc62ca68d6a2c54b4db2c07c3d52b61d0852b1fd4852a56ef152a23fcd82a134ad9
  | 8, 2 => 0x66a00faf6633c4bb65a3f96a630983e06256236e623d59bb61da8d7c61c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155ed814615ec0a0d45e7a70745e76f40d5e46c38d5e10b92b5df314645d220a4f5cf92bd15cd9d4965ccd19515c5e68305c09abb45be9bf4c5bd7019d5b77f64b5b104e755b03cc9f5aec5f875a659f515a3189ca58afec9556fbbfa656cab36256bc14ea555817c954faa4b65497707f53f686ff536d36bc5320374052f4ce4052c74340528778155259d3f65214412e51e8ca4851b693ab4fd860234ef8d9b44c5619084bc1e32f4b8cf7014b7de2204a91f7fa4a80849f48c49ed048be4be248812873
  | 8, 3 => 0x8335bccb82912c5381fd568a81825f1680761e00805cdfa17f4e6f717e439ce07e29b6107dbe67387cc55b347bf5a68f7be224367b71e4607b6994847b4f81ea7a915ed17a4f05177a4a86af7947844078bbf1df78684b4e781bbe8877d5462577b1e1af7761408c7656ba3b763302ef75ae762f73effae773d65445739aba4d71d18b37712eded371246430709007b3700d6a296f7703606ece9a516e9f6f316e4858996ddf9bf86ddf391b6d7021b16d4e497e6ccba2d86ca5b7746c9dac1a6c9c95426c7230226c53776b6bc50eb06ba5f3e66ba28d866b6945db6aef6af06aad1ab569df908669a020e96990f250692341af68cac9576810f87c66c3c216
  | 8, 4 => 0xa2856c09a22ad984a1817081a1227608a0996627a0580e3aa01ea3699fdffdca9d74f3089d5b548d9d4346a79c702a6a9c5450049b2729919a1ae87b99f3538199563c299953801d9856c76d977ecc119749932f973ed5bb971d1063971b78fa96bfd52d96207c389579d74f95244d06943c37c093ef512a936e5d7d924c0e4492251e76913ca0a89089b0019016997d8fd5b8278f0d1f5a8eb428be8e51afca8d7050208d2ca4e58cf9d90f8cf5db518ca426748ca08ee28bf9ac1f8b313f378a59084f8a31c07589c8886b887fc317873abcfc873a781287229b29869920c38679d8ee863e8dca84c7ef068494356b84554d61843c13038379858d836bd5b0
  | 8, 5 => 0xc93813c2c8056c20c74fc98cc749d4ecc712a95cc61b6dcdc6160ec4c4c3a943c44606acc3a8c66bc397ce49c25b793ec24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c0b1d38bc0acaabbc08bb878c01f313fbe91cc00be9151c1bcfa3e40bceb6dddbca76cc7bc99bf6dbc61b383ba7e2584b9b6b765b8a6039ab816bc4ab7f3667ab7709ca2b6e81122b6b9fdb8b3a73663b38bd90ab38388a0b36f1e86b3491b5db3294770b2eae545b270e6dfb1b9b89cb1835a13af3dcd76ac857047ac4113c9abdc3790aba938e9aba72f48ab8d39dcaaab0016aa913bfaaa8f5ebaa9167427a90a9eb1a7451c10a69ea38aa6132c8fa50cc8eba3bc95ada2dc573e
  | 8, 6 => 0xe4ee52bee3e7eb29e3db6be9e231d891e1e9a166e19a597ce1063b85dffc3c88dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536de8fe568de1a2cf5dd924453dd2676c2dd076f96dba8f6f6db9cc1d4da67937ed980a4dad92f797bd90dbaecd909a4cbd8bf007fd76b586dd7575791d744e4e4d64c5e49d4f48d21d4e71ac7d4950c5cd4555e61d3dcceafd3c2bc15d303e22ad2e7ae7fd220727dd1bae1c4d170931fd157a9bfd134612bd1300d07d08ef8b3cfe6e6c3cf7e006acf304b41cee4c0d7ce21b05acdfdc547cc498e70cb9ed109cb10881bcaa8a944ca6f605dca30b375ca247a61c9dc7472c9a9074bc963e4c0c949d226
  | 8, 7 => 0xff11ddb5fea82cddfe1aa226fdf39789fd6648a9fcfd74c7fc1715cdfbd7cab9fbb7c077faea3f8cfac7f7bafa7fc083fa615c89fa3b72c5f98415fcf9652d57f891dd94f88aecd1f8213c27f7c4f1aef7705476f5d284e5f4e5aef1f4abbd70f498f3c6f412b20ef39a63bcf2d80fa1f28e22a6f2301733f19e7e90f1551f9cf0e506c5f0af7675ef463ff4ee43f5cfee18f3a5ec628b55eb9a0147eb96dffceb6e52dfe9b0e5b2e92179cde8d515bce8d3dd55e81538b7e7ab06f8e7a23e5ee6c9add1e6b6c017e6666fb2e65117a9e60659a2e59728e6e548998ee5439b84e4fa4eb6
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eaa83b7faa4f402a5904481bd85e9baae7f7890767be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a141b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000fafa0000fafa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc00000000ffffffff00000000ffffffffffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffffccccfcfccccc0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 2 => 0xffffffff00000000fafafafa00000000ff00ff00ff00ff00fa00fa00fa00fa00ccccccccccccccccc8c8c8c8c8c8c8c8cccccccccccccccccc88cc88cc88cc88fa00fa00fa00fa00fa00fa00fa00fa00ccccccccccccccccc800c800c800c800ff00ff0000000000ff00ff0000000000ffff0000ffff0000aaaa0000aaaa0000
  | 0, 3 => 0xff00ff00ff00ff00000000000000000033333333333333333333333333333333ffffccccccccccccffffcccccccccccccccccccccccccccc88888888888888880000ffff0000ffff5555ffff5555ffffffffffff00000000ff00ff0000000000ffffff00ffffff000000000000000000cccccccccccccccccccccccc88888888
  | 0, 4 => 0xfffffa00fffffa00fa00fa00fa00fa00ffffffffffff0000ffffffffffff0000ffffccccccccccccffff00000000000000ff00ff00ff00ff00ff00ff00ff00ffffffff00ffff0000ff00ff0000000000333333333333333300000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00
  | 0, 5 => 0xcccccccccccccccccccc0000cccc0000f0f0f0f0f0f0f0f0f000f000f000f000fa00fa00fffffffffa00fa00ffffffffffff0000ffff0000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000ccccccccccccccccffffffffffffffff0000000000000000ffffffffffffffffff00ff0000ff00ffff00ff0000ff00ff
  | 0, 6 => 0xcccccccccccc0000cccccccccccc0000cccccccccccccccc0000000000000000ffffffcc00000000ff00ff0000000000ffffccccffffcccc0000000000000000fffff0f0f0f0f0f0fafaf0f0f0f0f0f00000ffff0000ffff0000ffff0000ffffccccccccccccccccc0c0c0c0c0c0c0c0ffffffff00000000aaaaaaaa00000000
  | 0, 7 => 0xfa00fa00ff00ff00fa00fa00ff00ff00ff00ff00ff000000ff00ff00aa00000000ff00ff0000000000ff00ff000000000000ffff0000ffff0505ffff0505ffffffffffffffff0000ffffffffaaaa0000ffff000000000000aaaa000000000000ffff0000ffff00000000ffff0000ffff05ff05ff05ff05ff05ff05ff05ff05ff
  | 0, 8 => 0xff00ff00ff00ff00aa00aa00aa00aa00cccccccccccc0000cccccccc88880000f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000ffff0000aaaa000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f000ff00ffffffffff00ff00ffffffffffffffffffff00ff00ffffffffff00ff00fa00fa0000000000fa00fa0000000000
  | 0, 9 => 0xfffffffffffffffffafafafa00000000ff00ff0000000000fa00fa0000000000ffff0000ffff0000aaaa0000ffff0000fafa0000fafa0000fafa0000fafa0000ffff0000ffff0000000000000000000000000000ffffffffffffffff00000000ffffffff00000000fa00fa0000000000ffffffff00000000ffaaffaa00000000
  | 0, 10 => 0xffff0000cccc0000ffff0000cccc0000ffff0000ffff0000ff00000000000000ff00f000ff00f000ff00f000ff00f000ccccccccccccccccddddddddddddddddff00f000ff00f000fa00f000fa00f000cccccccccccccccccccccccc00000000ccccccccccccccccaaaaaaaaaaaaaaaa05ff05ff0000000005ff05ff00000000
  | 0, 11 => 0xf0f0f000f0f0f000f0a0f000f0a0f000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffffffffffffffffff00000000ffff00000000ffffffff00000000ffffffffaaaa00000000aaaaaaaa00000000fa00ff00fa00ff00fa00ff00fa00ff00f0f0f0f0f0f00000f0f0f0f0f0f000000000ffffffff00000000ffffffff0000
  | 0, 12 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ff00ff00ffffffffff00ff00fffffffffcfcfcccfcfcfcccf0f0f000f0f0f000ffff0000ffff0000fa000000fa00000000000000ffffffff55555555ffffffffffff0000ffff0000fafa000000000000cccccccccccccccccc00cc00cc00cc00
  | 0, 13 => 0xf0f0f0f0f0f00000f0f0f0f0a0a00000cccccccccccccccccccc8888cccc8888ffffccccccccccccaaaa888888888888ff00ff00cc00cc00ff00ff00cc00cc00ffffcccccccccccceeeecccccccccccc00000000ffffffff05050505ffffffff33333333333333332222222222222222ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 14 => 0xffffffffff00ff00aaaaaaaaaa00aa00ffffff00ffffff00ffaaff00ffaaff00ff000000ff000000aa000000aa000000fa00fa00fafafafafa00fa00fafafafaffffffff0000000000000000ffffffffffffffffffffffffffff0000ffff0000ff00ff00f000f000ff00ff00f000f000ffffffff00000000ffff000000000000
  | 0, 15 => 0x5050505050505050505050505050505ffffffffffffffffaaaaaaaaaaaaaaaaaaaaffff00000000aaaaffff00000000cccccccccccccccc55555555555555550000ffff0000ffffffff0000ffff0000fffffffffffffffffafa0000fafa0000f0f0f000f0f0f000f000f000f000f000ff0000ffff0000ffff0000ffff0000ff
  | 1, 0 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555fffff0f0fffff0f0fffff0f0fffff0f0fafafffffafafffffafafffffafaffffffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000fafafafafafafafafafafafafafafafa
  | 1, 1 => 0xccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffffffafafafafafafafafafafafafafafafa00000000fafafafa00000000000000000000ffffffffffffffffffff
  | 1, 2 => 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa0000ffff0000ffff0000aaaa0000aaaaffffffffffffffffffaaffaaffaaffaaccccccccccccccccccccccccffffffffaaffaaff00000000aaffaaff00000000
  | 1, 3 => 0xffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000fffff000f000f000f000ff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffffffffff000000000000ffff
  | 1, 4 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ffffff00ff00ff00ffffff0000000000fffffffffffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc0000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000ffffff00ffffff00ff00ff00ff00ff00
  | 1, 5 => 0xffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff0000000000333300003333ffffffffffffffffffffaaaaffffaaaafafaaaaafafaaaaaffffffff00000000ffffff0000000000ffffccccfcfcccccffffccccfcfccccc
  | 1, 6 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffffffffffffffffccccccccccccccccaaffaaffaaffaaffaaffaaffaaffaafff000f000f0f0f0f0f000f000f0f0f0f0
  | 1, 7 => 0xff00f000ff00f000ff00f000ff00f0000055550000555555555555555555550000000000000000fafafafafafafafaccccccccccccccccccccffffccccfffffffffffff0f0f0f0fafafafaf0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffffff
  | 1, 8 => 0xfffff0f0fffff0f0fafaf0f0fafaf0f0ffccffccffccffccffccffccffccffccff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffffffffffaaaaaaaaffccffccffccffcc00000000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 9 => 0xffeeffeeffeeffeeaaaaaaaaaaaaaaaaffff0000ffff0000eeee0000eeee0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffff0000ffff0000ffaa0000ffaa0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 10 => 0xfffffffffa00fa00fffffffffa00fa00fafafafafffffffffafafafaffffffffffff0000ffff0000ffff0000f0f00000ffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000cccccccccccccccccc00cc000000000000000000555555555555555555555555fefefefefefefefefefefefefefefefe
  | 1, 11 => 0xffffffff00000000ffccffcc00000000feccfeccfeccfeccfeccfeccfeccfeccffffffffffff0000aaaaaaaaaaaa000000000000000000000505050505050505aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 12 => 0xffff0000ffff0000ffff0000ff000000fffffffff0f0f0f0fffffffff0f0f0f0ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffff0000f0f00000ffff0000f0f00000ffffcccccccccccc0000000000000000ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 1, 13 => 0xffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffffffffffffffffaaaaaaaaffffffffffffff0000000000ff00ff0000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 1, 14 => 0x333333333333333333330000333300000000000000000000ffffccccffffccccfffffffffafafafafffffffffafafafa05050000050500000505000005050000fffffafafffffafafafafafafafafafaaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 15 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffff00000000fffffffffffffffff0fff0fff0f0f0f0f0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffffff00ff00000000003333333333333333330033003300330000003333333333330000333333333333
  | 2, 0 => 0xffff0000ffff0000ffff00ffffff00fffffffafafffffafafffffafafffffafaf0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffccffffffccff00ff00ff00ff00fffffffffffffffffa00fa00fa00fa00ffffffccffffffcc000000000000000000ff00ff00cc00cc00ff00ff00cc00cc
  | 2, 1 => 0xffff0000ffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000fffffffffffffa00fffffa00fffffa00fffffa00ffff0000fcfc0000ffff0000fcfc000005050505000000000505050500000000ffffffffccccccccaaaaaaaa88888888ffffccccffffccccaaaa8888aaaa8888
  | 2, 2 => 0xaaff0000aaff0000aaff0000aaff000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa00000000000000005555555500000000ff00ff00ffffffffff00ff00ff00ff00fffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffaaaaffffaaaaffffffffccccffffccccffffccccffffcccc
  | 2, 3 => 0xffffffffff00ff000000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaafcfc0000fcfc0000fcfc0000fcfc0000ffffffffffff0000ffff0000ffff0000aaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa
  | 2, 4 => 0xffff0000ffff0000ffff5555ffff5555ffffffff00000000ffffffff00ff00ffcccccccccccccccccfcfcfcfcfcfcfcfffffffff00000000f0f0f0f000000000ccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 2, 5 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00cccccccccccccccc0000cccc0000cccc
  | 2, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000000cccccccc00000000ffffffffffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff000000000000000005555000055550000fffffffff0f0f0f00000000000000000aa00ff00aa00ff00aa00ff00aa00ff00ffffffff00000000fff0fff000000000
  | 2, 7 => 0xccccccccccccffffccccccccccccffff0000ffff0000fffffffffffffffffffffffffffffcfcfcfc0000000000000000ff00ff000000ff00ff00ff000000ff00aabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ffffffff00ffffff00aaaaaa00aaaaaa00ffff0000ffff0000ffcc0000ffcc0000
  | 2, 8 => 0xffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff0000ff00ff00ff000000ff00ff00ff0000ff00ff0000000000ff00ff00ff00ff00ffccffccffccffccaa88aa88aa88aa88ffffffffffffff000000000000000000
  | 2, 9 => 0xff00ff00ff00ff00ff00ff000000000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00fffffff0f0fffff0f00000000000000000fffff0f0fffff0f0aaaaa0a0aaaaa0a00000ffff0000ffff00ffffff00ffffffffffffffffffffffffffaaaaffffaaaa
  | 2, 10 => 0xff00ff00ff33ff33ff00ff00ff33ff33ffffff00ff00ff00ff00ff00ff00ff00fefefefefefefefeaaaaaaaaaaaaaaaaffffffffffffcccc0000000000000000cccccccccccc000000000000000000000000ffff0000ffff0000ffff00000000ffffccccffffcccceeeecccceeeeccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 2, 11 => 0xffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaff00000000ff00ff0000000000ff00ff00ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000ffffffffffffffff0000333300003333ffffcccccccccccccccccccccccccccc
  | 2, 12 => 0xffff0000ffff0000cccc0000cccc000000003333000033330000333300003333ccccccccffffffffccccccccffffffffffff0000ffff0000ffff0000aaaa0000fffffcfcfffffcfc00000000000000000000ffff0000ffff00000000000000000000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 2, 13 => 0xffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0ffffffffffffffffffffffffccccccccccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 14 => 0xfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffccccccffccccccffccccccffcccccc00000000333333330000000033333333
  | 2, 15 => 0x303030303030303030303030303030300000000000000003333333333333333ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000
  | 3, 0 => 0xffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffffffffffccccffffffffffffcccc
  | 3, 1 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000
  | 3, 2 => 0xffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000
  | 3, 3 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffffcccccccc0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x3c0a030d87800c00078741c13018018000f0280c381b0030001e050200c2a0060003c0a03010400cc00070680602038658000f0280c30100030001c050b80c040060003c1c160185400c00078140614080018000f0704c0612003000220301040020060003c1c050181c1ac000602c060203829800090400c04070330000a040180802006
  | 6, 0, 1 => 0x3c1c2d0180800c001483c1c13018798000f0280c04100030001e2c158080e006000a8520f0280c20c00070a00602038018000f0709c06020030001e020808448006000984a050181c00c000780c041b120018000e1180c04070530001e0508078420060003c10030104000c00078140610000898000f0284038210030001e2001808201f6
  | 6, 0, 2 => 0x3c0a031b84000c000780c2024000d9800260484c06020030001c35018080e0060003c0a030104068c00078380a33010018002907814041010b000520f0280c041b6000440602180c800c00070142e0318801800110180820000530001211018080e0660003822170180800c00070440430108018000f0704c062f0030001e051700820006
  | 6, 0, 3 => 0x3834130180800c000783880030f0018000e1f80c04010030001e0e0980c2a006000382203180006cc00018082024008018000f1f00c04100030001e03010407a0060003c0a03010f000c00078140631080018003b0280c043a0030000a0308078020060003c0a030101c72c000280c201c008018000f0281006020030001e03010e064006
  | 6, 0, 4 => 0x3c0a032304000c00070142e030e0018000f0291404100030001e0e0980c040660003c0a04018c400c00078140602220018000e018087001003000520501808200160003c22040180800c00078382c03188018000f0700c70001b3000520f0280c203660003c860e0980800c000700c0430210018000e1a80c04071a300082110180820006
  | 6, 0, 5 => 0x3c1c030114000c00070149e03010298000f0980c3c3200300054290783826036000382e4e0180800c00078b026030100180005018089a010030001e051580820006000382e030109000c00078149803258d98000f0704c0600113000520f0710006026001281c05018080ec000704c9203010018000e0285c061e0030001c48018088e006
  | 6, 0, 6 => 0xa41e130180864c00078382603010d1800050b80c041000300090050180820006000240a590101c0cc00148380a170180980005018080e580030001e570280c0e34600044ac030101c14c00079540607258d98000f0280ca8100030001e050106c420060003ca6030104000c00078140652080018000f0580c0410003000520f0701406516
  | 6, 0, 7 => 0x382e160180800c00078100602120018000f0296404100030001e11018403c0060003c0a10108006cc000784406100e00181e0e0280cb64b1b38001e050200c3c0060003c0a040187000c0007814061b000d98000f2d00c04320030001c1301878020060003c1c160187800c00078940a030392d8000f07058061c0030001e0e0980c6e006
  | 6, 0, 8 => 0x3c2c030104000c00070148a0218001800290704c060200b0001e0501980200060003c0a5f0104000c001483c1c16018098000f0280c044d0030000a020808402006000142e040180800c0007978060208001800290783826031b3000ba0501808200a60001406020d80400c00078302603010018005c0280c04070030001e550180820006
  | 6, 0, 9 => 0x19406020800400c001503c0a03080018000f0704c06520030001e0e029900e0060003c26630180800c000280c2001000d98000e0580c04300030001c052480c04006078380a031812c6ce001483c2203010418000e0880c04620030001e4001808640060003c0a610180800c001483c0a040180980009029646e070030001e051980820006
  | 6, 0, 10 => 0x3c0a033584000c00078740a03080018000e0280c046a003000342c018080e1f60003c0a030106c00c000705c2603010018000f018403c240030001c4001808020060003c06100e09000c00078140610348018000f0700c04073430000a1701808640060003c08160180800c0007814ce02080018000f0299804100030001e0e2000c00366
  | 6, 0, 11 => 0x3834030111c00c001483c0602080918000c0880c04070530001e0e0187870006001741c130180814c0007178060218001800290781406100f30001e053780820006000a41e050184038c000784c0632000d98000f0280cdc100030001e0e0280cda0060003cd8030104000c000704406300f0018000e0285c06001b30001c11018c038006
  | 6, 0, 12 => 0x3cca030104000c00070142e030a8018000f3b00c04750030001e0e0980cc00060003880030100014c00071d00602008018000e0280c040739b0001e1101040420060003ce4130180896c000980c0432008018000f3880c04100030001e0e0980c963660003c22030106c00c00078580602190018000f0280c5e10003000e011018080e4b6
  | 6, 0, 13 => 0x3c0a04018006cc00079ec0a030101d8000f029e8060225b0001e050185420006000300a450101c14c0007814c603010018000e0980c02001b30001e0e0b00c00366000a41e0e0180870c00070b40602008018000f0204c06020030002203010c0200060003c58790101c00c00079e0060203801800290704406021830001c1101808ee006
  | 6, 0, 14 => 0x3c06020810800c00078380a033e0018000e0d0ac04070030001c1601808020060001434030104000c00078440610000d98000e029980430003000540f0704c06006
  | 7, 0, 0 => 0x3c1c05018090c0070003c1c0501214420070003d080501808200070003c1c050388400227000382203011f802007000380a1a0181c003670003c0a030101c640670003c1c032901c480070003c0a83018086400700209020e0280c0e007000380a110180860007001741805018080e0a7000380a800b80c04007000a41e0e0280c047f70003c1c03011f8840070003c1c0501808fa007
  | 7, 0, 1 => 0xa8520f070140e2170003c1c050181d1a0070003c1c0501860fc0070003c1c0501809180070003c40030101c641f70003c1c0501a2c00367000001c050b80c04006000a41e0e02914040770003c1c054500c040070003c1c054480c3c0070003c0a2c0101c4200700038ca11018080e0070003c1c0501850fc007002201e0e0280c0407700038e011018080e007000a41e0e0280c04877
  | 7, 0, 2 => 0x3c040710890640070003c1c92018088e0070003c0a03438c8003670003c1c0501808fc0670003c1c0501a440e0070003c1c0501808b60070003c1c0303908003670003c0a0301214640070003c0a070f084640070003c1c0501809200070023c1e0e0280c0e0070003c10030101c640070003c0a03038c800227000380a0301238020070003d001301808640070003ce40e0980c04007
  | 7, 0, 3 => 0x3c0a0301040360070003c1c2001808fc1f7000ec1e050180820007000001e1301808640060003c1c05018080e987001741c05228080e0a70003c1c05018092e3470003c1c0501258420070003c3a0e0280c0e0070003c1c114000c3c0070003c1c05018092a0070003c1c940b00c04007000a8520f0280c0e3270003c0a03011f926007000a41e0e028ac040770003822030380400367
  | 7, 0, 4 => 0x3c1c050181c0c3670003c0a0301258640070003c1c050101d340070003c0a2c01808fc0070003c0a2e0101c6400700038060203908020070003c0a0301264640070003c0a80018c800367000a41e0e0580c040770003c1c052600c3c007000380a030122c020070003c1c053f07842007000a81e0e0880c0e0070003c1c0801808fc0070003c1c05019f8002270003c1c053f07042007
  | 7, 0, 5 => 0x3c0a033f078640070003c1c1301808000a7000a8520f07014067e70003d3e05018080e4b70003c0a033f070640070003c1c9e018080e007002741c05018080e0070003c1c050181d38367000a41e0e4d80c04077000a41e0e0280ca4077001741c054000c040a7000140602438c8020070003c1c050200c040070003c1c023f0844800700038220203884000a70003c0a940200c04007
  | 7, 0, 6 => 0x3c1c054000c963670003c1c0501a14003670003822030129c000a7001741c0b018080e0a70003c1ca6018080e0070003c1c080181c003670003c1c800980c003670003c06023f09064007000440602038c8000a700294ba0e0280c040770003c1c200181c3e3670003c1c05520080ea370003c1c0301288480070003c1c05018080ea170003c1ca04000c040070003c1c110180820007
  | 7, 0, 7 => 0x3c1c071089000367000981205018080e067000380a030101c02067002ac1e0e0280c040770003c1c055500c04007000a41e0e02a24060270003c1c053d00c04007001741c05019480e0a70003ce4054000c044b70003c0a2c0181c003670003c1c050101c42347002a41c05018080e007000150003010c8020070003d500e0280c0e0070003c1c052c81c3c0070003c1c0517008fc007
  | 7, 0, 8 => 0x380a03038040022700039001301808020070003d5aac01808fc0070003c0607120c8003670003840030101c021f70003cec0501808200070003c0a56018080e0070003822030101c144b7001741c050181c3c0a70003c0a030101c64347000382203011f8000a7000001e0e0980c003660003c1c051b81c420070003c1c550181c3c007000a41e050101c423270003c1c054000cc0007
  | 7, 0, 9 => 0x3c3a0e0880c0e0070003c1c02038847a0070001458030101c020070003d5e05018080e0070003c0a031b81c640070003c0aae018080e4b7000a41e0e08a0006027001741c030101c480a70003c1c0501a58003670003d5a0e0980c040070003c1c051701c00367000380a030121402007000981208018080e007000380a070f084020070003810030101c020070003c1ca00181c3c007
  | 7, 0, 10 => 0x3c0a03011f8360070003c1c11018094e0070003ce4050181c3c4b70003c1c0501808fc3470001406070f0c8020070003c1c1301ac804007000a8520e0280c0e017000001e0e0b00c040060003c1c0501ac43c007000a41e0e0293006027000a41e0e02808fc2170003c0a800200c040070003d2405018082000700038040710890020070003c1c65018080e00700038cab00101c02007
  | 7, 0, 11 => 0x3ce4030101c484b7000a41e0501808fc3270000c0407120c8020070003d5aac0181c003670003c0a023f040420070003c0602038f464007000a41eb507014060770003c1c0303890963670003c0a031881c640070003c1c65018092c0070003c1c030101d681f70003c1c033f090003670003c0a030111c640070003822030380014367000001c1301808020060003c1c050181d66007
  | 7, 0, 12 => 0x3c18050101c42007000380a033f07002007000001e1101808200060003c1c0501809740070003c1c0501809720070003c1c052780c040070003c1c050180970007001041e0e0980c040070003c1c033001c48007000380a2e0101c02007000001e050200c04006000380a8001804003670003c1c05018dcfc0070003c1c05018096e0070003c1c05018096c007000981e050180820007
  | 7, 0, 13 => 0xa41e0e02af4060270003806023f090020070003c1c0501af00e0070003c1c03011f87a00700038ca8001808020070003c1c05018c4fc0070010422030101c64007000a41e0e0296404077000a81e0e02a0006007000a41e0e0880c0e1e70003c1c050980c3c00700038401a018080e1f7000380a033f0780200700038060203908000a7000a41e0e0281c423670003c1c055d80c04007
  | 7, 0, 14 => 0x3c2256018080e007000380a1a018080e0070003c1c11018bc0e0070003c1cc5018080e007003101e0501808200070003c1c20018080ec37000a41e0e2a80c040770003c1c050101d84007003041c05018080e007002b558030101c02007000a41e050181c643670003c0ac001808200070003c0a9401808640070003c1c030101d7e0070003c1c05018097c00700014342c018080e007
  | 7, 0, 15 => 0x380a1a170080e0070003c0a03011fc640070032c0a030101d940070003c1c03038f4003670003c1c940980c040070003c1c050121c420070003d920501808fc007000380a030101c023470003c1c050191c003670003c1c0501809900070003c1c056380c04007000a41c050101c42017001041c1101808fc007000a41e0e5000c040770003c1c1101808600070003c1cc60980c04007
  | 7, 1, 0 => 0x3c1cd00980c040070003c1c05018099e0070003c1c0501808c40070003c0a0367008fc007000a41e0e0280cc0077003340a030101d98007000981205018dc0e00700038ca030387802007000380a031b81c02007000a40a030101c640170003c1c800187848007000a41e050180820007000a41e0e0280c04b17000a41e0e0280cfc36700038060712004003670003c180501808fc007
  | 7, 1, 1 => 0x380ad60180802007000380a030111c020070003daa05018080e0070003c1c05018403c0070003c1c056a00c040070003c1c0501809a6007001041c110181c003670003c1c08018080e0670003c1c050184038007000981211018080e0070003c0a450101c640070003c1c1101b480e0070003822030101c020070003c0a033f04000367000a81e0e0181c480070003c1c0501809a2007
  | 7, 1, 2 => 0x3c402c018080e1f70003ce4a0018080e4b70003c1c05018080e0670003c1c054180c040070035c1e0e0980c040070003c0a2b0101c640070003c1ca00181c96367000a41e0e0284c060270003c1c0301040480070003c3a0e02a0006007000a41c0501808fc01700038220301258020070003c1c054a00c00367000380602038f4020070003c18050181c00367000380a031881c02007
  | 7, 1, 3 => 0x380a940180802007000300a030101c020070003c1c0501809ba0076c8240a030101c004b80003c1c0501809b80070003c12050181c963670003c16030101c640070003c1c05019fc003670003c1c0501809b60070003db405018080e0070003c1c052901c420070001406023f04002007003641c05018080e0a70003c1c03012e87a0070003c1c0522808fc0070003c1c0501809b0007
  | 7, 1, 4 => 0xa41e0e4000c04247001741e050180820007000a8520f07014060770003c1cde0980c040070003c1c052281c003670003c1c65580080e0070003c0a2c018080e0070003c1c0501a1c00367000a41e0e02a00061e70003c1c030124048007000383411018080e0070003c0a032901c640070003c1c0515808fc0070003c0a4c01808004b70003c0a030104074007000a41c050181c02367
  | 7, 1, 5 => 0x3c1c051581c003670003c22030121c640070003c0a8901808640070003c1c0501948fc0070003c1c050181c00e170003c1c054000c5e007000380a03011fc020070003c1c0501809c00070003c3a0e0181c4800700039be05018080e007000380ab00101c020070003c1c0501a9c3c0070003c1c0b01808fc007000a41c65018080e0170003c1c1101809160070003c0a2c170080e007
  | 7, 1, 6 => 0x380a03013a8020070003c1ce9018080e0070003c1c0501ba03c0070003dce05018080e0077303c1c050181c96368000380a450101c020070003c1c0501b940e007000001e05018403c0060003dc8030101dc6007000001e0501840380060003c1c0501950fc00707b880a030101c004b8000380a030121c020070003c1c054a00c2a007000a41e0e0280c041070003c1c030129c48007
  | 7, 1, 7 => 0xa41e0e0181c3c2470003c1c050101de20070003c1c050101de00070003c1c11018080e0670003c0a030101dde0070003c22800180864007000001e0301040480060003c1c0501809dc0070003c1c05768080e0070003c1c654000c040070003c1c20018088e0070003c1c0b0181c003670003caa030101c004b7000380a030101dd80a70003c1c05018dc0e067000380a0303805d6007
  | 7, 1, 8 => 0x38900501808fc0070003c1c05018c03c0070003dec0e0280c04077003d41e0e0980c040070003c1c710181c3c0070003c1c05018c0380070003c1c0501809e80070003c1c050181c323670003c1c08018dc0e0070003c1c057980c04007000a51e0f07014060770003c0a4c01808640070009812054000c04007000380a2b0101c020070003c0a023f084640070003c1c0501809e4007
  | 7, 1, 9 => 0x380a032901c02007000981e0e0980c040070003c1c03010c0480070003c120501808200070003c222c018080e0070003c1c050181df2007000a41e1d07014060770003c1c054480c003670003c1c050181df00070003816030101c020070003c1c11018090a0070003c1c1103878420070003c1c110181c002270003c1c031781c48007000380a1701808fc0070003c1c050181dee007
  | 7, 1, 10 => 0x9812050181c3c0070003c1c056000c0e3470003c1c054000c2a007001741c050101c420a7000a41e0e3600c040770003c0a590101c640070003c1c057e0080e0070003c1c057d80c04007000380afa018080e0a70003c22030387864007000a41e0e0280c04a77000a8520f0704406077002081e0501808200070003c1c650181c3c0070003c0a07108c800367000001c110180860006
  | 7, 1, 11 => 0x380a8901808020070003c1c05018080f0170003c1c11018092c0070003c1c030101c7a0070003c1c030101e00007003101c0501808600070003caa030101c64007000380a1a4000c04007002b41c1a018080e0070003c1c056b00c04007003fc1efe0280c040770003c1c114000c00367003f41c11018080e0070003c1ca00101c420070003c1c0358878480070003c1805018080e0a7
  | 7, 1, 12 => 0x3c860e02a00040070003ce005018080e4b70003c1c11019f83c007001741c05018094e0a70003c1c052600c003670003c1c050388496367000001e0e0180870006078380a030116c004b80003c1c053f084003670003c1c11019f838007000a41e0e0280c04e870003c1d020980c04007000380a034b078020070009812030101c48007001740a030101c640a700000520f0280c04106
  | 7, 1, 13 => 0x3c0a033f0c8003670003834030101c001f70003c1c03012e8480070003c1c053001c420070003c1c050180a100070003e0e05018080e0070003806024b090020070003e0c0e0980c040070003c1c05828080e0070003ce4050101c424b70003c1c05820080e007000140407108c8020070003d40030101c640070003c1d03018080e0070003c1c052c808fc0070003c1c03012d848007
  | 7, 1, 14 => 0x3c1c5e01808fc0070003c1c0501808ee007000a41e0e0980c040070003c0a033001c64007000a41e0e3880c040770003c1c050180a120070003c1805018080e007001741c0501808fc0a70003822800180802007000a41e0e0280c5e0770003c40050180820007078380a030101c96a380003c0a03012c4640070003c1c5501808fc0070003c0a03038c896367078741c050181c004b8
  | 7, 1, 15 => 0x3c0a030101e1e0070003c1c11018080e34707839c4050181c003680003c1c05870080e0070003e1a05018080e0070003e180e0980c04007000380a1a0181c3c0070003c1c052c81c00367000a41e0e088080e2170003e1605018080e007000380a4c01808020070003c1c050180a140070003c1c20158080e007000380a023f084020070003c1ca001808fc007000a41e0e0280c04307
  | 7, 2, 0 => 0x3c1c11018dc0e0070003a26030101c02007000a41e11018080e3270003c0a1301808640070003ce40501808fc4b70003c1c050180a240070003c1c550181c003670003c1c0501a2c3c0070001406023f0c802007000a41e0e3280c040770003c1c054000c040670003c0a0301444640070003834030101c480070003c0a03010c0200070003e200501808200070003c1c05019f896367
  | 7, 2, 1 => 0x38220303878020070003c0a030145464007000398c1a018080e007000a41e0e0180962247000380a0710804003670003c1d03018080e3470003c1ca00181c003670003816030101c000a7000a44c090280c040770003c1c030122c480070003c0a03438786400700039f411018080e0a70003c1c050180a280070003c1c0303878840070003c1c0501980fc007001741c050181c14367
  | 7, 2, 2 => 0x3c1c0501809d40070003c0a2c4000c040070003ce405018bc0e4b70003d5a2c018080e0070003c1c20018080e1970003c1c11018c40e007000a41c05018092c017000380a0301460020070003c060243890640070003c1c050180a2e0070003c1cfc0101c7a0070003c1c054000c002270009812052c8080e007000380a030101e2c0070003c1c1601808fc007000380a590101c02007
  | 7, 2, 3 => 0x3c1c050181c3c0670003c1c0501808360070003c0a0401808fc0070003c0a800187864007000a8520f0701500037000380a030146c0200700038ca02038840200700038aa030101c02007004681c05018080e007078380a03010c0004b80003ce4050181c9636700014060719004003670003c1c030101e32007000a81e0e0281c42007000a41e0e0880c047e70003c1c0501ac400367
  | 7, 2, 4 => 0x1741e0e0980c040070003c0aac0181c96367003981e0501808200070003c1c250280c0e0070003c1c030101c48067001940602038c8020070003d000301090640070003e20058e80c0e0070003c1c050104042007001741c050180860007000380a8901808000a70003e3805018080e4b7000a81e050181c640070003940030101c020070003c2203011f8200070003d40ac018080e007
  | 7, 2, 5 => 0x3c1c0501a143c0070003c1c080181c3c007000a41c050d00c040770003c1c800980c3c0070003822030101c011f70003c1c05018710a007000380a03012c4020070003c1c05019510a007000a41e0e0880c0e3670003c1c050980c003670003c0a030147864007000380a0303804963670003c1c114a00c040070003c1c200181c3c1f70003c1811018080e007000380a033f00400367
  | 7, 2, 6 => 0x3c1c0301214480070003c1c070f084480070003c1c03038900022700038228001808000a70003c0a030104002007000a81e0e0280cfc0070003c0a03011f4640070003c0a2c0181c3c007000380a033001c020070003c1c054a00c62007000a41e0e91814060770003c0a0301040ea0070003d58030101e44007000380a030101e43207001c80a030101c024b70003c0a030104064007
  | 7, 2, 7 => 0x382203920080e007000a41c11018080e017000380a1301808020070003c06070f09064007000a8520f0700c0e247002941c11018080e007000a41e05018090e327000380a175200c040070003c1c0533808fc0070003c1c0533008fc007000001e0e0980c3c006000a41e0e018080e4270003c58030101c480070003c0ac7018082000700038ca03011f802007000a41e0e0280c048b7
  | 7, 2, 8 => 0x3c0a1101808200070003c1c050129c420070003c1ca001809160070003c1c03012584800700038ca030380400367004a81e0e9480c040770003c1c8001890003670003c0a03038ca500070003c3a0e0281c420070003c1c054000c043470003e4e0501808fc007004981c05018080e0070003c1c11018090e0070003c1c0501a583c0070003c1c051701c3c0070003c1c0501c940e007
  | 7, 2, 9 => 0x3c1d2c018080e007000001e050180836006000380a03014ac020070003c1c052c8080e0670003c1c0501a2c963670003d5aac0181c3c007002081e0e0280c0e3470003c1c050184000367000380a1a019800e0070003c3a050181c640070003c1c033f0784800700038220303878000a70003c1c033f070480070003c1c054000c6e0070003c1c05019f8d2007000a41e054000c04327
  | 7, 2, 10 => 0xa41e0e0400c040770003c1c050180a5e007000a41e0e0280c0e2270003c1c050180a5c007000a41e0e4004c06027000a81c050181c02007002081e0e0980c040070003c1c80018087a007000380a03014b402007000001e0501040420060003cd8030101c640070003ce40501809164b70003c1c090980c040070003c0a030129c640070003ce4050180820007000380a800187802007
  | 7, 2, 11 => 0xa41e0e0101c422470003e680501808200070003c1cfe0280c0e3670003c1805228080e0070003c1c050180a660070003d6a0e0280c0e0070003c1c0501809440070003c1c050181e64367000a41e051600c040770003c3a0e0280cfc0070003c0a03014c4640070003c0a0303a70643670003c0aa401808200070003900030109002007000a41e0e0281c3c2170003a6005018080e007
  | 7, 2, 12 => 0x3c1c058100c040070003c1c05019b8fc0070003c1c059b8080e007000382203014d80e00700000520f0704c060260003c1c051781c420070003c1c6c01808fc0070003c1c050180a6a0670003c1c030101c48347000a41e050181c3c3270003c0a03010410a007000380a0301040020070003c1d13018080e0070003c0a03013a0640070003c1c11019480e0070003c0aac0180820007
  | 7, 2, 13 => 0x3c0a0301040000a70003e78030101c64007000a41e0e028b8040770003c1205018080e0670003c1c050191c380070003c1c050180a760070782540030101c004b80003c1c030101e74007000a41e0e02a00063670003c1c031b81c480070003c1c050b80c040070003c18054000c040070003c1c05010c042007000a41e030101c483270003c1c050180a720070003e7005018080e007
  | 7, 2, 14 => 0xa41e0e0280cfc1e70003c1c05018080f4070003806070f090020070003ce2030101c640070003d402c018080e007004f81e720280c04077000a41e0e0280cfc1c70003c1c03038787a0070003c1c0501cfc0e0070003c0a031781c640070003c1c050191c3c007004f81e0e0280c0e367000a41e0e0280c049670003c1cfc0101c480070003c1c050180a300070003c1c05018080f3d7
  | 7, 2, 15 => 0x3c0a033f04038007000a41e0e01808fc247000a41e0ea100c04077000a41c11018080e0a70003c1c20019800e1f70003c1c050180a820070003c1c031881c480070003c220203884640070003c180b018080e0070003c1c0501a9c003670003c1c050180a360070003c1c650101c420070003c0a03010c064007002041c11018080e0070003c1c200980c040070003e20570280c0e007
  | 7, 3, 0 => 0x3c1c050181e8a0070003c1c05018bc0e4b70003c0a2c019800e0070003a8811018080e007000a41c054000c040170003c1c05018bcfc0070003c1c050180a6a007001041c110181c3c0070003cca030101c640070003c1c030101e86007000a41ead5600c040770003c0a033f0403c0070009812050101c420070003c1ca0018080e0070003c1805019480e0070003c1c165200c04007
  | 7, 3, 1 => 0x3c0a045200c040070003c1c11011f842007003641205018080e0070003c1c054a00c3c0070003c1c050180a8c0070003c18050181c3c0070003c1c1301808004b70003c1c0501ba000367000983a090280c0e007000380a024b084020070003c06023f040480070003c1c054a00c38007000741c050181c020070003c1c7101808fc0070003e200e0980c04007000001e050184000366
  | 7, 3, 2 => 0x3822030101e980070003d08050181c963670003c1c050181e963670003c1c6501808fc0070003c1c050180a940070001406024b0c8020070003c0a030101e92007000a41e0e0181c483670003c1c9401808480070003e900501808200070003c18030101c480070003d5a05018082000700038d8030101c020070003c0a03a380820007000380a030129c020070003c06025889064007
  | 7, 3, 3 => 0x3c1c05018c00036700098120501808fc0070003c1ca03c8080e0070003c1c23018080e0070003c1c052c8dc0e007000000a0301040020060003c1c710181c003670003c1c050180a220070003c1c0501878fe00707839d2030101c004b8000980a030101e9c0070003c0a0359008200070003c0a030101e9a4b7000a41e0e0280c6e0770003c2203011f8640070003c1c05171800e007
  | 7, 3, 4 => 0x3c1c0501a1c3c007003f4520e0880c04077000a41e0e0280c044770003c0a030101ea40070003c0a03a880820007000394c030101c020070003c1c0501d40002270003c1c030101e9e007000380a940b80c04007000380a1a0101c42007000382203011f860007000a41c050181c3c0170003c1c1103884003670003c0a0301040001f70003c1c05229480e007000380a03013a002007
  | 7, 3, 5 => 0x3c1c054000ca40070003c1c050122c420070795c0a030101c004b80003c1c650181c003670003c1c052281c3c007001041e0501808200070003822030101c012070003c1c050180aaa007000a41c030101c480170003c1c0501808740070003c1c050180a2a00707839c411018080e008000a41e0e018080e3d70003c1c05018080f5470003c1c050181c0d537000a41e0e0280c62077
  | 7, 3, 6 => 0xa41e0501808fc1070003c0a0243884640070003c1c05018080f5970009812050181c0036700038e2030101c020070003c1c0501d600e0070003c1d57018080e0070003c1d56018080e007001741c11018080e0a70003c1c030145c48007000001e0e2000c04006000380a031781c020070003c0a03010408e0070001434030101c640070003c1c030121c480070003c2203038c800367
  | 7, 3, 7 => 0x3c1c1301808020070003c06020390864007000380a034b004003670003c1c0b019480e0070003c1c0501854fc0070003c1d5c018080e0070003c0a030122c640070003c1c051581c3c0070003822020388402007000380a030101eb6007000a4820e0880c040770003c0a0301040480070003c1c130180864007000380a03010c0020070003c1c035889000367005681e0e0280c04077
  | 7, 3, 8 => 0x3c1c050180a3c007000240a030101ebe0070003c1c0b0181c3c0070003ce411018080e4b7000440602038c8020070003d8c0501808200070003e4e05018090a0070003c1c050180abc007000380a1a01808fc0070003c1c110181c963670003c1c11019f80036700038ca030101eba007000a41e0e02a5006027000a81e0e0280c0e007000a41e0c0280c040770003c1c050180a5a007
  | 7, 3, 9 => 0x3ec80501808fc00700038060258890020070003c1c05018080f63700038ca0301258020070003c1c03012c47a0070003c0a030101d396270003c0a9401808200070003c1c050101c420670003c1c05018092e0070003c1c11019800e007003f6c20e0280c040770003c1c050180ac0007
  | 8, 0, 0 => 0x3981e0e0880c04070040001e0eb40140602038020000f0280c04071933001000078380a030159c0e008000380a030101c48010040001e0e0280c04071e8020000f0701434030101c010000003c1c030387848007002081e0e02a0006020040001e840701406023f0020000f070240a800180801000208380a030101c020080003c1c05018080f660040001e0e0280eca02038020000f07014060203c840100f0701580030101c004b9
  | 8, 0, 1 => 0x3c1c05018080e0061c0001e0e0280c0407b50020000007838d8030101c00e00149741e0e0280c04078000981c090280c0407004000000f07014060253801c000f07044060203804010000783812050181c3c0080003ed20e0280c0407004000540f070140602038020000f07014060203d34010000783822030101c64008000001e1d0701406070038001cc60280c0407008020000f420380a03038006d000000a41e0e02a0006027
  | 8, 0, 2 => 0x520f0700c04071238001e0e0280ed802038020000f070150003010009700007c401c054000c040080003c1c20018080e000fc0000029078380a0303879c0000078380a03013a000e00000001e050180820006002101c05018080e010040001e05b580c0407190020000f07014060203a70010004103c1c030101c480080003c1c05018080e000340001e0e0480c0407120020000f070800a80018080100007ab41c20018080e008
  | 8, 0, 3 => 0x3c3a0e0280c04070040001ee40280c0407190020000f0708006020389001000078380a03b78080e0080003c1c058e80c0407004000000f07044040710801c0000078380a03010c000e00079c81c11018080e008000a41f6107014060203c001040f880380a03038020000007838e2030101c00e000783840050181c3c008000981e0e028080e210040005429078380a03038020016e078380a030101c01000b683c1c05018080e008
  | 8, 0, 4 => 0xa5040f07014060203c0001e0e630800602038020000f0701406070f000970007e83c1c05018080e008000001e11018080e320038001e0e02a900631038020000f070140602438c80100007839240501808fc008000001e0e3280c0407003800520f070240a030101e0000f075c40a030101c010007f8a41e0e0280c040780003c1c05018080f700040001e0e08a90060203802000d9078380a030101c010001303c0a030101c64008
  | 8, 0, 5 => 0x380a030101c02ca0040001e0e02a0006020080200029078380a020388401000078380a030101ee60080003c1c05018080f72004000000f0704406023f001c000f070150003010c8010000783822030101c000a8000001c05018092c010038001e056000c0407190020002907839fc05018080f0001303c1c0501808fc0080003c1c030101c480025c000000f0700c04b112001c000f8803806020389001000000981205018080e007
  | 8, 0, 6 => 0x3c1c051600c0407004000000f070440607000d9c000f07014060203bb001000bb83c1c05018080e0084103c1c05018080e0025c8001e0ebb014060203802000c4078380a03011f8010001483c1c200280c040780003c1c05018080e00bac000520f0280c04071900201e0e04814060203800972001303c1c050181c003680003c1c056000c047e0040001f74070140602038020000f0701406020380069000078380a945200c04008
  | 8, 0, 7 => 0x4a81e0e0280c0407004000520f0701406020392e0000f0701406070f004010001483c1c0501808fc0080003c1c05018080f5f004000520f880380a030101e00000078380a030122c00e0007ab41c11018080e008003981e0e018080e240040001e0e02de80602038020000f0701406070f0c801000078393e05018080e008005e41e0e0280c0407004000000e02868060203801c000f0701407780101c010007303c1c050181c3c008
  | 8, 0, 8 => 0x3c1c200280cc007004000820f0704406020380200029078380a03038006d00007814077d0101c640080003c1c057d00c0407004002f80f070140602038020017b078380a030101c010000003822030101c020070003c1cc602b0006070040001e72070150003010020000f0700c04071200401000078382203590080e008000001e05018090e320038004c0e0280c040700802000000783806020390800e000783806020389064008
  | 8, 0, 9 => 0x3c1205018080e0025c0001e0e02a0006020002a000000783840030101c3ee00079c81c050181c3c008001741e05018080e320040001f74070440602038020000f0715c0a030101c01000078380a030101c011f80003c1c055700c04070040001e0e0284406070f00200000078380a030101c0ce000783940030101c004b80003d5a0e5600c0407004000000f02a00060219001c005d078380a0203884010000701580030101c02008
  | 8, 0, 10 => 0x3c1cc60880c0407004000000f028b0060203801c000f07015480303878010001483c1c05018080e3280003ce40e018080e240040001e0e0280c0407bf802000290701406020380401000078380a030101efc0080003c1c05018080ecc0040001e0e018080e241e80200000078380a030121400e000003c1c050387842007000001e0e0400c0407003800000f07014060700089c00000783900130180800e0014b981e0e0280c04078
  | 8, 0, 11 => 0x3c1c05018080f220040001c05018080e0100482000000780c0407120c800e00000001e0e0980c040060003c1ca4018080e240040001e0e02ab006070f0020005d078380a03011f8010000003c0a0303878640070003c1d340280c0e1e0040001e0e0280e48020380200029078380a030101c03000000a8520f0701406077006001e0e0280c04070040014a0f07014060203802000000783804071089000e00078394005018080e008
  | 8, 0, 12 => 0x7303c1c05018080e0025c8001e0e0280c0407650020005d078380a03038006d00007ab41c05158080e0080003d5a0e02a0006020040001e0e02dac0602038020000f070240a0203884010000003c1c05019f83c0070003f040e0280c0407004000000f07014067e0e001c000f0280c04071938c01000078380a0303878000a80003d080e0880c04070040001e0e0280c0407c080200000078380a030125800e000003c1c054000c00367
  | 8, 0, 13 => 0x1c054000c04010038001e0e060140602038020000f048140602038c8010000003d5aac018080e0070003c1c054000d64020040001e1d070240a0303802000000783806023f09000e001483c1c050880c04078000001c11018080e00053801040f0701404071080200184078380a030101c0100007838060203890000a80003c1cfa0880c04070040001e0e0280c0407c18020000f0701406023f040010001303c1c05018080e068
  | 8, 0, 14 => 0xa8520f07014060203c0001e0e0481406023f0020000f568380a0303878010000003c1c0303890003670003c1c050180a6c070040001e0e0280c0407a700200029078380aa4018080f0002083c1c054000c04008000001e0e0280c04071a3800ba0e0280c0407008020000f07014060203800330004103c1c6c018080e00800000520f07014040710b8004c0f0702006020380200029079c81c05018080f0004103c0a030101c64008
  | 8, 0, 15 => 0xa41e0e0280c04070540001e0e01ac804071200200000078380a030111c00e00078380a0303878001f8000001c050181c3c010038001e81070140602038020000e3281406020380401000078380b86018080e0080003d5a0e018080e240040001e0e1001404071080200082078380a03011f8010000783b0a05018080e008000a41e0e02ab0060203c0001e0e72014060203802000001483c0a030101c64e001483c1d340280c04078
  | 8, 1, 0 => 0x1041e0e018080e24004002da29078380a030101e000000781406023f04000e001483c1c059480c040780003c1c050101c420025c0001e0ea20140602038020000f070152880018080100007e1c1c05018080e008001041e0e0280c0e1e0040001f10070140407108020000f070240a03038006d000000a41e0e0280c047e7000001c030101c48010038001e0e630150003010020000f100140602038c8010000003c1c030101c7a007
  | 8, 1, 1 => 0x3c1c030101c4800bac0001f8a070140602038020000f0701580a40101c01000078380a030101e98008000381205018080e010040000029078380a03038d9c0000078380a940180800e000003c1805018080e0070003c1c05c480c04070040001e0e02b410003010020000f0701406070f09001000078140602038c8004b80003c1c200280c047e0040001f88070140602038020000f880140602038c801000001041c11018080e007
  | 8, 1, 2 => 0x3c1c05018080e00904000ba0e0280c04070002a00029078380a03590080f0001303c1c11018080e008000001e0e0280c047f003801fa29078380a030101e0000f070800a03038006d000c603c1c05018080e0080003c1cc6018080e240040001e0e0280c047e0012e0000f0701406023f0c00100007c401c0501808fc008000981e0e0280c6e07004000520f568380a030101e0000f07014078b0101c01000410380a030101c02008
  | 8, 1, 3 => 0x3ce405018080e0025c0001c200280c0407008020000f0704580030101c0100007a101c030101c480080003c1c050181c004b1b40001e0e028080e2100802000292083c1c05018080f0007303c0a030101c64008001741e0e0280c04070540001e0e028080e21190020000f420380a030387801000078140602038c801628000001e0e0280c0487003800520f0701406020387e00000148380a030101c02e000783b1a05018080e008
  | 8, 1, 4 => 0x3c1c0501808fc32004000520f070440602038020000f07014060203ad00100007014060203804004b8000001e0e0580c0407003802200e0280c0407008020000f02ab006020380097000078380a030101c01908003341e05018080e32004001cc0f0701406023f0020000e02e3c060203804010001483c1c05018080e2480003c0a030101c64010043641e0e0280c04070012e4000f07014077d0101c0100007e381c05018080e008
  | 8, 1, 5 => 0x3f240e0280c0407004000000f07015120301001c002907a101c05018080f000078380a03038c8003680032c1c05018080e01004001cc0f071c4060203802000e6078380a03038006d0000781422030101c640080003840050d00c04070040001f91070140602038020000f390380a02038840100007838ca05018080e008004a8520f07014060203c0001e0e380140602038020000f0701406023f004010001483c1cc60280c04078
  | 8, 1, 6 => 0x3c1c0501809160025c0001e055600c0407190020000f07194060203804010000003c1c114000c040070003e6805018080e320040001e8407154060203802000e607014060203804010001303c1c054000c040080003c0aa4018080e320040001f61070140602038020000f070142203011f8010000783806020389302008000001e050101c42320038001e0e0280c0e01000da0000f390140602038c8010007a83c1c054000c04008
  | 8, 1, 7 => 0x3c1c05018080e009940001e05018080e320002a0000fca0380a030101c0100007814060203a70640080003c1c050880c0e001b4000ba0f070440602038020000f070154803011f801000c983c1c05018080e008000001e0e029300602003800000f07014047e10801c000e0280c040700d7401000079c81c05018080e4b80003c1c050101c4200054001fe0f070140602038020000f390380a03011f801000070140602038c802008
  | 8, 1, 8 => 0x981e0e018080e24004000000f0704406070f001c000e0280eca0203804010000003c1c050388400367000380a030101e42010040001e72070140607000da00026078380a030387801000078380a03011f90a0080003c1d950280c04070040001e7207014062f038020000f830380a80018080100007839fc05018080e0080003c1c055600c047e0040001e0e0280c04a70002a000000781406023f0c800e000783a680501808fc008
  | 8, 1, 9 => 0x1741e0c0280c0407004000000f07154060203801c000f0701406020380147000078380aac0181c00368000001e050181c64001b38001e0e9a0140607000da0000f568380a0203884010009f03c1c05018080e008000380a11018080e010040001e0e0280c04070512e0000f073880a030101c010001483c1c054000c040080003e380e0280c04070040001e0e0280c047e0002a0000f070154803038006d000078800a2c018080e008
  | 8, 1, 10 => 0x1e0e0280c04b1003800000f070140607258d9c000f0280d6402038c8010000003c1c05019f8003670003c1c050181c000a1b40001c055200c0407008020000f070171e030101c010000783980030101c48008000001c050101c4201003800000f07280060203801c000f070800a2e0101c0100007ab40a030101c640080003c1c05590080e21004000e40e0280c04070080200196078380a030101c01000001741c05018080e0a7
  | 8, 1, 11 => 0x1041e05018080e320040001e0e0280c04070066200029078380602038900100007d201c0501808fc0080003d5a0e0280c047e0040001e0e0280e8e023f002000820783822030101c010001483c1c050181c3c0080003c0a030101c64000fc000000f3901406020392dc000e02ab0060203804010002083c1c050101c420080003c1d970280c04070040000005018080e3200801c000e9a01406020380401000078381211018080e008
  | 8, 1, 12 => 0x3c1d9a0280c04070040001e0e0280c047e0007e000001483c1c11018080ee000003c1c050980c04007000001c0501808fc010038004c0f07014b202038020000f0701732030101c0100007b2c1c05018080e008000380a030101c02000540001f10070158003038020000f0701406b2011f8010000790c1c05018080e0080003d0805018080e0025c0001e0e0280c04070052e000291303c1c05018080f0002e83c1c05228080e008
  | 8, 1, 13 => 0x380a11018080e000540001e0e0280c0e000f8da0019b078380a030101c01000000380a030380400367001741e0e0580c04070040001f10070140602038d20000f630140602038c801000078384011018080e0080003c1c0501808fc47004000520f0701580030101e0000f07014060203802c50002083c1c0501808fc0080003d5a0e0280c0e001b40001e0e630140407108020005d078380a8001808010000781406020389064008
  | 8, 1, 14 => 0x3341e0e0280c04070040001e0ecb8440602038020000f073180a03011f8010000783822030101c004b8001741e0e0280c0e1e004000000e3280c040700801c000f8803822030101c010002083c1c050181c00368000001e0e4000c04240038004c0f04814060203802000001503c1c050181c00e00568380a030101c020080003f380e0280c0407004000ba0f0701406520380200000078380a800187800e00078380a03011f848008
  | 8, 1, 15 => 0x78380a030389000368000380a030101c02000fc000ba0f0700c04071200200000078380a030104000e00078380a9401808fc008006741e0e0280c04070040001e0e0280c0496008020000e0280d6402038040100007a100a030101c64008
  | 9, 0, 0 => 0x78380a030101c480082083c1c05018080e008078380a030101c001f8000380a030101c02007078380a03590080e00807ab41c05018080e0080003c1c050181c003670003c1c0501808fc007078380a030101c000a8078380aac018080e0080003c0a030101c640070783a6805018080e008078380aa4018080e0080003c1c050101c42007079c81c05018080e008078380a11018080e008
  | 9, 0, 1 => 0x78380a030101c004b807c401c05018080e008078384005018080e008000a41e0e0280c040774103c1c05018080e008078381205018080e0080003c1c030101c480070003c1c050181c3c0072e83c1c05018080e0080003c1c054000c040071483c1c05018080e008078380ac0018080e0080003c1c11018080e0071303c1c05018080e00807a101c05018080e008078398c05018080e008
  | 9, 0, 2 => 0x78380a030101c02008078380a030101c640087303c1c05018080e008
  | 10, 0, 0 => 0x3c1c05018080e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38ce38ccccb00ccdb9b2b336aafffffff00000000000000000000fc00fc0fff003f0003fc03ffc0f0000fff0000000ffd80003ff7e003f0000ff0fc00ff0003f3fc3cf0000000f0ff3f8f0e3e3cfc3b3c0000ffffffffc000000003fffffffffffffffffc00000000000000
  | 0, 1 => 0xffff000000003ffffffffc000000000fff000003ffffc0003ffff00000000f0ff3c000000000000000000fff000003ffffc000000000fc00fc0fff003f0003fc0000000ffff000000000000000000000000000000000003ffffc000000000fc00fc0000003f0003fc03ffc00
  | 0, 2 => 0xffff0000000000ffdb9bf800000fc00fc0fff000000039803ff40f0000000f0ff3c0f0c383cbc332c0000000f0ff3f8c0c3e30bc3a2ce000e00ffc000000039803ff40f0000000f0ff3c000038003c300cfc00000000003f0003fc00000000000fff0000000ccd80003336a0
  | 0, 3 => 0xfc00fc0fff00000000000000000fffffff0f00c070f1c1c303c4c30000000f0ff3ffffffe3cfc3b3c0000000f0ff3c0c0c3830b03228ffff000fffffff3327fffccc95fffff000000003f0003fc0000000fc00ffffff000000000000000000000000f0ff3f8f0e3e3cf03228
  | 0, 4 => 0xe000fffffc000000039803ff40ffffffff000003fffffffffffff00000000f0ff3fffffc00000000003ff03f000ffc0fffc03fc003f0fc00fff000003f0003fc0000000fffffff0f00c000000000000000fc0ffff00f03ff00fffc0c03c30ffffffffffffff0003fc03ffc0f
  | 0, 5 => 0xf0ff3f8f0e00003c3b3003f0000ff0fc0000000003fc00fe000ffffffffc000039803fffff0000fff000003f00000003ffc000000000ff00000ff000003fc3cf0000000f0ff3fffffffffffffff0000000000003fffffffffffffffc0003f000ffff0003fc00003f0
  | 0, 6 => 0x38f0e3e3cfc3b300000000f0ff3c00000000000000fc00000000003f0003fc00000000000ffff0ff3c0000000000000003f0000ff0fc00ffd803f3fc3cfffff000fffffc00003fffc0000f0000000f0ff3c0f00003c3c030cffff0000000000ccdb9b2800000
  | 0, 7 => 0xe000fc0fff000000039803ffc0ffc00fc0000003f0003fc033340003ff0000000000fffc03fc00000ffff000fffffff0027fffc0081ffffffff000003fffffffff336a000000000000000ccd80000000000000fff00000000003fffc0000f1fff1ff003fffffffc67fc00bf0
  | 0, 8 => 0xfc00fc0fff0000000398033340a00000000000038f0e3e3cf0322003f0000ff0fc00ff0003f0000000000fff0000000ccd800000000003f0000ff0fc3ffffc03f3fc3cf03ffffffffffc0fffc03ffffffffffffc0fff003fffffffffffc0fe00000000000000003980000000
  | 0, 9 => 0xffffffffffffc0ffdb9bf800000fc00000000000000039800000000000fff0000000ccd80003ffff00000e380000000ffd80003ff7e00000fff000000000000000000000000fffffffffffffffffc00000ffff00000000000003980000000ffff000000003fccdbff2800000
  | 0, 10 => 0x3ffffc0003c3b300000fff000003f00000000000000000fc0ff0003f00000003ffc0f0000000f0ff3fff3e7e7dfcfb7d0000fc0ff0000000000003ff40f0000000f0ff3f8f0e3e3cc000000000000f0ff3c0ccdb9b2b336aa1fff000000003ffffc67fc00000
  | 0, 11 => 0xff00000cc000003fc28ffc00fc0fff003f0003fc033340afffffffffffffffffffffc000000000000ffffffffffc00000000fe38c0000000000ccdb9b2800000fc00e00fff00000003fc03ff40f03f00000000000ff0003f3fc3c0fffffff00000000003ffffffff0
  | 0, 12 => 0x3f0000ff0fc00cc000323fc28f03f0000ff0fc00ff0003f33028afc00ffffffffff0003fc03fffff0000000ffff3c0ff000003fc3cf0000fff000000000000003ff4000000ffffffffff332464d7fffff0000fff0000000ffd80000000000000000f0ff3f80003e003c380c
  | 0, 13 => 0x3f00000000000ff0003f3302800000000f0ff3f8f0e3830bc3b380000000f0ff3c0ccdb830b03228fc00000f0f003f0003fc03c380c0000000f0ff3f8fcfbe3cfc3b3c0000ffffffffff00246407ffffffffffff0f00c000c18182030482fc00fc0fff0000fffc03fc003f0
  | 0, 14 => 0xfffffc0fff0000ccdb9b2b3340afc00ffffff003fccdbfc03ffeaf0000fc000000000000000333400e000e38ffcff0000039803ff7efffff000000000000000003ffffffffffffffffffffffc0003ffff0fc00000ff0003f0003fc03fc00fffff000000003ffffc000000000
  | 0, 15 => 0x1c031c700300ff0024640400810ffffffffffffc0ccdb9b2b336aaffff0000000000ccdbfffc000000000000f0ff3ff332464d4cc955ffff000ffffffffffc0003ffff0ffffffffffffc0ffd80003ff7e00000000ff0000000000003fc00f03fffc0000ffff000003ffffc00
  | 1, 0 => 0xffffe38fffffc0ccdbffff336afe3fcfffffcff00ccdb9b2b336aa0000000000003f332464d4cc95503f0fffff0fc3ffffc03f3fffffffffe38fffffc0ffdbffffff7efffff000f0ff3ffffffffffc3b3c0000000000003fffffe3cc00000e3fce38ffcff00ffdb9bfbff7ef
  | 1, 1 => 0xf0ff3ffffffffffc3b3ce38cff8fffcb00ccdb9b2bffeaffffffff00000070f1c1c303c4c0e38cfffccfcbc0ccdb9b2b33ebae38cfffccccb00ccdb9b2b336aaffffe38ffcff00ffdb9bfbff7efe3fc0000000000ffdb9bf8000000000000ffffffffffffffffffff
  | 1, 2 => 0xe38cffffcffbc0ccdb9b2b336aae38cffffffffc0ccdb9b2bfffffff8cffffffcb00ccdb9b2b336aaffffffffffffc0ffdb9bfbff7efffff000fffffc000039b280000affffffffffffffccdbff2bffeaf0000000f0ff3f8f0e3e3cffffffe3ff0000000000ffff9bfc00000
  | 1, 3 => 0xfffffffffffffffffc000000000fc0ffc0fff03ff0003fc0fffc0ffc00000000003fffffffcc00000ffffffffffffc00003fffc0000f0000000ff0003f0003fc03ffc0ffc0ffff00f03ff00fffc0c00000ff8ce38fffcb00ccdbff2b336afffffffffffffc0000000000000f
  | 1, 4 => 0xffffe38ccccb00ccdb9b2b336aafc00ffffff003f0003fc03fffff0000fffffffffffffffffffffffffffffffffffc0ff0003f3fc3cf03f0000fffffc00000000000000e3ffe3fcccffc0ccdb9b2b336aafffffffff0fc000000000000000fc00ffffff003f0003fc03ffc0f
  | 1, 5 => 0xfff000003fff000003fffc0ffffffffffffff00000003ffc00fc00ffffff003ffffffc03fffff0000fc0000003f00000003ffc00ffff0000f00c3ffffffffffffffe38cfffccccb00ffdb9b2bff7eaffff000000003ffffffc00000000000000f0ff3ffffffe3cfffbfc
  | 1, 6 => 0xffffe38ffcff00ccdb9b2b336aae38ce3fccccb00ffff9b2b337fa0000000f0ff3ffffffe3cfffffc00000000000000fffc03fc003f0fffffff0f00c000f0000303c0c3fffffffffffff8f0e3e3cfc3b3ce3ffe3fcccffc0ffff9bff337fa0000000ff0fc0000000003fc3cf
  | 1, 7 => 0x3f003f000fc00fffc03f0003f01c7300033334ff332464d4cc95500000000000000ffdb9bfbff7ef0000000f0ff3f8f0e3ffffc3b3fffff000ff0fc00ffdb9bfbfc3cfe3ffe38ccccb00ffff9bff336aaffffe38fcffbc0ccdb9b2b336aaffffffffffffc0ccdbfffffffff
  | 1, 8 => 0x3f0fffff0fc00ffd803f3ff7effc00fc0ffff3fff0e3ffcffff3ffc00fc0fffffff0003fc03ffc0fffffffffffffffffffffff336aafc00fc0ffff3c00000000000000fc0ffff000003f00fffc0c03c3003f0000000003fffffe3fc0000003f0000ffffff8ffe3e3ffffbff
  | 1, 9 => 0xff8cff8ffffbc0ccdb9b2b336aa0000fff0000038fcf80003f3fb0ffff000ffffffffffffffc0000fffff00000000000003fffc000000000fffffffffffffc0003fffff0000fff000000000000003ffff00000fff000003fccd80003ffea0e38ce38ccccb00ffff9bff337fa
  | 1, 10 => 0xffffe00ffc003fffffffffff40fe3fcffffffffc0ffdb9bfbfffff0000fff000003ffffc0003fc3c0ffffe38ccccb00ffdb9bfb336aa0000e380000000ccd80003336a00000000f0ff3f80003e0000000000001c733334ff332464d4cc955e3fce38ffffff8fffbfbfffffff
  | 1, 11 => 0xffff000000003ff0e3ffcc00000e000e00ffff3f8f0e3fbcffff3ffffffff0000000ccdb9b2b336a00000000000003f0024640400810e38cfffcfccf00ccdb9b2b3f6eb0000fff000003ffffc0003c3b30fffffff000003ffffffffc00000ff8fe38ccfcbc0ccdbff2f336aa
  | 1, 12 => 0xfff000003ffffc0003ffc00ffff000ff0fc3ffffffffffc3cf0000000f0ff3f8ffffe3ffc3bfcfffffc0fffffff0003ffffffc0ffc00000fff00000003fc000000f0000000000003ffffc0003fc3c00000000f0ff3c00000000000000ffffff8fffcb00ccdb9b2b336aa
  | 1, 13 => 0xffff000fffffc00003fc000000fe38ce38ccccb00ccdbffff336af03f0000ff0fc00ff0003f3fc3cf0000000000000000000003fffff0000000f0ff3c000000003c3b3cffffffffffffc0ccdb9b2bffffffc00000000003f0003fc0000000ff8cff8fffcb00ccdb9b2b336aa
  | 1, 14 => 0xfffffff0f00c070f1c00003c4c00000000000003fffffe3cfffffcffffe38ffcff3fffffffffff7ef00001c7000003f0024000000810e3fcfffffcff00ffdb9bfbff7efe3ffe38cccffc0ccdb9bff336aafc00fff00f003f00fffc0003c30fc0ffff00f03ff0003fc0003c00
  | 1, 15 => 0xfff000003ffffffffffffff0000000000003ffffc0003ffff0ffff000000003ffffffffffffff03ff000ff0fc00fffc03fffc3cf03f0000ff0fc3fff2467f7fcbdfffffffffffffff0003fc0000000fffffff0f00c0700001c003c403fffffff0f00c0000001c303c4c3
  | 2, 0 => 0xfff000003ffffc03ffffff0e3fcfffffcff3fffff9bfbfffff03f0000ff0fc00fffc03fffc3ff03ff000ff0ffc0ff0003fffc3cffc00fffffff3ff0003fc03ffc0fffffffffffffc000039803ff40ffc00fffffff3c0000000000000003ff000000f3c0fffc03fc00330
  | 2, 1 => 0xffff000fffffc00003fffffffff03f0000fffffc0ff0003f3fc3cf0000fff000003ffffc0003fffffe000fffffc003fffff9803fffff0000000000003ffffc0003ffbf01c03000000003f0024640400000ffff000f0ff3c0ccdb9b2b032280000ffff0ff3c0ccdb830b336a8
  | 2, 2 => 0xe3f0000000fffc0003337f00000ffffffffc000000003ffc0fffffe38fffffc0ccdb9b2b336aa0000000000003f332464d400000fc00ffffffffff0003fc03ffc0fffff000ff0fc00ccdb9b2b3028affffffffffffc0ccdbffff336af0000ffff0ff3ffffffe3cfffffc
  | 2, 3 => 0xfffffc0fff00000000000000000ffffe38ccccb00ccdbffff336aa00000000000038ffe00003ffbf0fffffff000003ffffc0003ffff00000fff0000000ccd80003ffff0ffff000000003ffffc03f00000003ff000000fc00fffc03fc003c0e38cfffccccb00ccdb9b2bffffa
  | 2, 4 => 0xfff000003ffffc64d7ffff5ffff000000003ffffffffc003f00000000f0ff3fff0ffffcfc3f3cffff0000000000ff0003f0000000000000f0ff3fff0e3ffcffff3f03ff000000ffc0000003fc00000ffffffffffffc000000003fffff0000ffffffffc00000000000000
  | 2, 5 => 0xe38ce38fffffc0ccdb9b2b336afe38ce38ccccb00ccdb9b2b336aae38cffffffffc0ccdb9b2b336aafc00fc0fff003f0003fc03fffffe000fc0fff000000039803ffc0ffc00fc0fff003ffffffffffffff0000000000003f0003fc03ffc0f0000000f0ff3c00003e3cc0000c
  | 2, 6 => 0x3f0000ff0fc00ff0003f3fffffffff0000000038f0e3e3cc00000fffffffccccb00ccdb9b2b336aafff0fc0ffffc3fff03fff3fffcf0000000000003f33240000cc950ffff000ff0fc000000000000000fc00e00fff00000003fc033340fffff000000003fff03fff000000
  | 2, 7 => 0xffffff8f0e3e3cfc3b3fffff000ffffffffffffffffffffffff000fffffc00000000000000fc00000fff003f0003fc000000fe3ffe3fccccf00cfdf9b3b336ea03ff000000ffc0fffc03fc003f0fc00ffffff0000ccdb9803336aa0000fff000003ff0e00003fff30
  | 2, 8 => 0xfffffffffffff8fcfbfbeff3fbee38ce38ccccb00ccdb9b2bffffffffffff0f00c070f1c1c3000000fffffc0fff003f0003fc03ffc0f03ff03f0000000fffc03fc003f0fc00000000003f0003fc03ffc0ffc00fc0ffff3c0c0c39b0b3362affffffffff00000000000000000
  | 2, 9 => 0x3ff03f000ffc0fffc03fc00000ffffffffffffc00003fffffffff000000000000000003fffc0000f000003f000ffc000000000003f003f0fffff0fc00000000000000003f0fffff0fc00ccd80323336aaffff000fffffc0fffffffc003ffffffffffffffffffff9b2bffffa
  | 2, 10 => 0xfc00ffffff0c3f0003fc03ffccffc00fc0fff003f0003fc03ffc0fe3fce38fffffc0ccdb9b2b336aaffffffff0ff3c00000000000000000000000000000000000000000ffff000fffffc00003fffc000000000ffff0ff3f8fcfbe3cff3fbcfffffffcfccf00ccdb9b2b336aa
  | 2, 11 => 0xfffffc0000000000000fe38ce3fcccffc0ccdb9b2b337fa0000fc0fff000000000003ffc0ffc00ffffff03ff0003fc03ffc3f0000ffffffffc0fffc03fffffff0000000000003fffffffffffff0ffffffffffffc000001c30000030000000f0ff3f8f0e3e3cfc3b3c
  | 2, 12 => 0xfff0000038f0e00003c3b30ffff0000f00c0000001c30000030000fffffffff8f0e3e3cffffff0000fff000003ffffc0003336a003f0ffffffffc00000000000000ffff000fffffc000000000000000000000000003ffffffffc00000ffffe38cfccf00ccdb9f3b336ab
  | 2, 13 => 0xffff0ff3f8f0e3e3cfc3b3cfffffc0000003fffffffffffc0003f0000ff0fc3ffffffffffffffffff000f0ff3f8f0e3e3cfc3b3cffff000fffffc0ff03fffffc3cf0000fff00f03c00000000003c30fc00fffffff3ffffffffcfffffffff0fc0fffffffffe3fffffffff
  | 2, 14 => 0xfffffc0ffffc3ffffffffffffcf0000fc0000003ffffc0003ffc0003ff03f000ffc00000000000000fc00fff000003ffffffc03ffff0fc0f00000f03c00003fc0c000000000000000003f00fffc0c03c300000fc0f0ff3fff0e3e3cffff3c0000fff0f00c00000000003c4c3
  | 2, 15 => 0xfc0ffff0000007001c1c0000400000000000000070f1c1c303c4c3ffff000ffffff8f0e3ffffc3b3ffffffffffffffffffffffffc3cfffffffffffffffffffffffffc0fffff000ff0fc00ff0003f3fc3cffffffc0ffff3fffffffffffff3f0000fff0000000ff000003fc3c0
  | 3, 0 => 0xffffffffffffffffffe3cfffffcfffffffffffff8ffe3e3ffffbfffc00000000003ff0e3ffcc00000fffffc0fff003ffffffffc0000003ff03f0000c000f1c0030000c003f0ffffffffffffffe3fffffff000003f0000000fffc0000003f0ffffffff0ff3ffffffffffffffc
  | 3, 1 => 0x3f0ffffffffc0ff0003f3ffffffff0fffffffc3ffffffff3ffffffffffffffffffff0e3ffcffff3fffffffffff003fffffffffffffffc00fc0ffff3f8f0e3e3cfc3b3cfc00ffffff003ffffc0003ffff003f00000000038ffe3e3fc0000003f0000000003ffffc03f000000
  | 3, 2 => 0xfc00000f0ff3fff0e3ffcfc3b3cffff000fffffffffffffffffbffffffffffffffffff03fff3fffcffc00000000003ffffffc0000000ffffffffffffffffffffffffff0fffffffffffffffffc03f3ffffffc00fc0fff003ffffffc03ffc0f000000000000000000000000000
  | 3, 3 => 0xffffffffffffffffffffffc3b3cfffffffffffffffffffc03ffffffffffffff0fc3ffffffffffffff0000fc0000003ff0e00003fff3003f0fffff0fc00ff0003f3fc3cfffff000f0ff3c00000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38ce38ccccb09ccdb9b2b336aaffffffffffffe4aab6428eaabf0fd20fc0fff003f554bfd73ffc0f924afff5555d7ffffd1003ffff04bf0492ff0fc12ff00aff3fc3cf2495249f0ff3f8f0e3e3cfc3b3c00006db5555d4000000002aabf0ffffffffffffe4aab6428eaabf0
  | 0, 1 => 0xffff924aaaa2bffffffffd5540f924afff5555d7ffffd1003ffff0b6dfffff5fffe4aab6428eaabf0924afff5555d7ffffd1003ffff0fd20fc0fff003f554bfd73ffc0fffff924aaaa2a4aab6428c00000924a924000003ffffd100155400fd20fc0fff003f554bfd73ffc0f
  | 0, 2 => 0xffff924aaaa2bffffffffd5540ffd20fc0fff003f554bfd73ffc0f2495249f0ff3f8f0e3e3cfc3b3c2495249f0ff3f8f0e3e3cfc3b3ce920e80ffc001b554bbd73ff40f2495249f0ff3f8f0e3e3cfc3b3cfd20900aaa003f554bfd715540f924afff5555d6deefd1003bbff0
  | 0, 3 => 0xfd20fc0fff002400024002aa800db6adb60f00c070f1c1c303c4c3b6dfb6df0ff3fffffff3cfd7f3c2495249f0ff3e8e0e3c38f83b386db5000aaaa2921102effc4400fffff924aaaa2bffffffffd5540fff6affffff5d64aab64002aabf02495249f0ff3f8f0e3e3cfc3b3c
  | 0, 4 => 0xfb6afffffd5d7fffffbd73ffffffffffffffffffffffffffffffffb6dfb6df0ff3ffffff528fd7f3002df03f000ffc0aab4028c003f0ff6affffff5d7ffffffd73fffffdb6adb60f00c040a140000280c0b40fb6d00f03ed00ff500c03c30fffffffffffffffffffffffffff
  | 0, 5 => 0x2495249f0ff3f8f0e3428fc3b304bf0492ff0fc12ff00aff3fc3cfe920edbffd5d5b554bbd73fffff924afff5555d7ffffd1003ffff04b60492ff05c12ff00ad73fc3cf2495249f0ff3fbf5ebffffd7f3f0000000000001b5549bd715540ffd2091baaa5d7f554bfd71557ff
  | 0, 6 => 0x2495249f0ff3f8f0e3e3cfc3b3c2495249f0ff3e0a0a2428e82b30ffff924aaaa2bffffffffd5540fb6dfffff5fffe4aab6428eaabf0dbfadb6ff0fc3ffffdbff3fd7cf6db5000aaaa2800002effc0000f2495249f0ff3f0f0a2e3cfc2b3cffff924aaaa2adeeffdbad1140a
  | 0, 7 => 0xe920ec0ffd001b554bbd73ffc0ffd20fc0fff003f554bfd73ffc0f02df024000a280aab4028c000006db5000aaaa2800002effc0000ffffffffffffffffffffffffffff924a924000002deefd100111400924afff5555d64aab4ad72aabff16df17f003ffe4aab4428c00bf0
  | 0, 8 => 0xfd20fc0fff002d444bd923bbc0a2495249f0ff3f8f0e3e3cfc3b3c4bf0492ff0fc12ff00aff3fc3cf924afff5555d6deefd1003bbff0dbfadb6ff0fc3ffffdbff3fd7cf02df6ff555ffc0aab4028eaabf0fffffe4fffa2bfffffffffffc0fe920800aa8001b554bbd715540f
  | 0, 9 => 0xffffffffffffffffffffffffffffd20900aaa003f554bfd715540f924afff5555d6deefd1003bbff08248eba5545d1bffd91003ff7e0924afff5555d64aab40002aabf000006db5555d5b5549bd73fffffffff924aaaa2bffffffffd5540fffff924aaaa2bffffffffd5540f
  | 0, 10 => 0x924ab6d505517ffffd1003d7f30924afff5555d7ffffd1003ffff0d920fc0ff5003f5549bd73ffc0f2495249f0ff3faf1e3e7dfc7b3dd920fc0ff5003f5549bd73ffc0f2495249f0ff3f8f0e3e3cfc3b3c2495249f0ff3e9e4ebdbaf93f3a16df124002a2a4aab4428c00000
  | 0, 11 => 0x4b60492ff05c12ff00ad73fc3cffd20fc0fff003f554bfd73ffc0ffffffffffffffffffffffffffff924a924000003ffffd100155400f3ce924888822deeff9b291140aed20e80ffe001b554bfd73ff40f4bf0492ff0fc12ff00aff3fc3cf6db56dbfffffc00002effeaabff
  | 0, 12 => 0x4bf0492ff0fc12ff00aff3fc3cf4bf0492ff0fc12ff00aff3fc3cffd20fdbfff5d7f554bfd73fffff6ff56dbffffff2ffa2effffebff924afff5555d7ffffd1003ffff000006db5555d5211002452eebf5924afff5555d7ffffd1003ffff02495249f0ff3f8f0e3e3cfc3b3c
  | 0, 13 => 0x4bf0492ff0fc12ff00aff3fc3cf2495249f0ff3f8f0e3c38fc3b38b6dfb6df0ff3edeeffd38f93f38fd20b40faf003f554bfd73d7c0fb6dfb6df0ff3fdfefff3cfd3f3c00006db5555d4000000002aabf0db6adb60f00c050e1c1820384c2fd20fc0fff002400024002aa800
  | 0, 14 => 0xfffffe4fffa2adeeffdbafbbc0aff6affffff5d7ffffffd73fffff9000fc0555002d44491003bbc00e920e9affc5d1b554bbd73ff7efffff924aaaa2a4aab6428c00000ffffffffffffffffff528fffff0fd20d80ffa003f554bfd73fd40fffff924aaaa2bfffff528d55400
  | 0, 15 => 0x140314500300e40024400400810ffffffffffffedeeffdbafbbffaefbd820aaaa289ccdbfffd1140f2495249f0ff3f2b1a266dec6b356db5000aaaa29b554b528d55400ffffffffffffffffff528fffff04b60492ff05c12ff00ad73fc3cf9095fc0555a2bf5549128fffc00
  | 1, 0 => 0xefbde38eeeeb89ccdbffff336affbfefffffdff6deeff9babbbffa000000000000121100245044005dbfafffff5fd7ffffdbff3fffffeffdebaffeff9bffdbffffff7efffffb6dfaff3ffffffffffd7f3fb6df924a0aa2bffffff3cd5540cebfcebaffcff1bffdbbffbff7ef
  | 1, 1 => 0x2495249f0ff3fbf5ebffffd7f3fe38cef8dddcb09ccdb9b2bbbeaadb6adb60f00c070f1c1c303c4c3e38ce79ccdcb49ccdb9b2b33ebaf3cefffddddf6deeff9b2bbbffafffffbeffeffbfffffffffff7efebfc820aa8a21bffdbbff95540f0000000000001b5549bd715540f
  | 1, 2 => 0xf7dfffffdfffedeeffdbafbbffae38cefbddddf49ccdb9b2bbbffaffeeffffffdf6deeffdb2bbbffafffffffffffffffffffffffffff6db5000aaaa2800002cbac0000afffffffffffffffffffffffffff2495249f0ff3f8f0e3e3cfc3b3ce3df824888a289eeff9bad1140a
  | 1, 3 => 0xffffffffffffffffff528fffff0fd25fc0fff02bf554bfd7fffc0fffff924aaaa2bffffffffd5540fffffffffffffe4aab6effeaabff4920480ff0001b5549bd73fd40fb40fb6d00f03ed00ff500c03c30eface38eeecb09ccdbff7b336afffffffffffffe4aab6428eaabf0
  | 1, 4 => 0xfffff3ceeeebadeeffdbaf336aafd20fdbfff5d7f554bfd73fffff00006db5555d5b5549bd73ffffffffffffffffff6ffb6effffebff6ff56dbfffffe0aaa2428eaabf0e3dfe3fcccffc9eeff9baf337faffffffffffffe4aab6428eaabf0ff6affffff5d7ffffffd73fffff
  | 1, 5 => 0x924afff5555d7ffffd1003ffff0ffffffffffffffffff528fffff0ff6affffff5d7ffffffd73fffff9000fc0555003f55491003ffc0049200000a0001b5549bd715540ff3cefffddddf7fffff9b2bffffaffff924aaaa2bffffffffd5540fb6dfffff5ffffffffff3cfffffc
  | 1, 6 => 0xfffffbeffeffadeeffdbafbb7eae3cee3fcccdf49eeff9b2b337fa2495249f0ff3fbf5ebf3cfd7f3c000000000000000000000000000db6adb60f00c060f140c303c0c3fffffffffffffcfaf7e3cfebbfce3dfe3fcccffc9eeff9baf337fa4920492ff05c125500ad73fc3cf
  | 1, 7 => 0x2da03f000fd40aab40280003f00c310002222092110064d4440050000000000001b5549bd715540f2495249f0ff3f8f0e3efffc3b3fffffdb6ffafebffffffffffd7cfe3dfe3cccceb89eeff9baf336aafffff7dfeffbedeeffdbafb3fbaefbdefbfffffc9ccdbffffbbfff
  | 1, 8 => 0xdbfafffff5fd7ffffdbff3ffffffdb5fc9ffff3fff5ebfffffff3ffd20fc0fff003f554bfd73ffc0fffffffffffffffffffffffffffffdb5fc9ffff3e4a0a2428eaab30b40fb6d00f03ed00ff500c03c30ffff924aaaa2bffffffffd5540f6ff56dbffffffaffe3efffffbff
  | 1, 9 => 0xffbdff9ffffbedecfbdbafbbfba924afff5555d7dfefd1003fbff0ffff924aaaa2bffffffffd5540f6db5000aaaa2800002effc0000f924afff5555d7ffffd1003ffff000006db5555d4000000002aabf0924afff5555d7ffffd1003ffff0e38ce38ccccb09ccdb9b2b336aa
  | 1, 10 => 0xfffffa4ffea2bfffffffffff40febfcefbffdff5bffdbbffbfffff924afff5555d7ffffd1003ffff0fffff3ceeeebbfffffffff776af924af3c444492deefd1003336a02495249f0ff3f8f0e3e3cfc3b3c00000c3111145211002450cc955effdefbffffffbfffbfffffffff
  | 1, 11 => 0xffff924aaaa2bffffffffd5540fedb5ec9ffff3fbf5ebfffffff3fffffffffffffedeeffdbafbbffa000000000000000000000000000e38cebacdccf09ccdb9b2b3b6ea924afff5555d7ffffd1003ffff0fffffffffffffffffffffffffffe78de38ccecb89ccdbdb2f336aa
  | 1, 12 => 0x924afff5555d7ffffd1003ffff0ffffdb6ffafebffffffffffd7cf2495249f0ff3f8f0e3e3cfc3b3cfdb5fc0fffa2bf554bffffffc0f6d20000aaa00000002ed700000f924adb65505c3ffffd1003fd7c0b6dfb6df0ff3e4aab6428e82b30ffffffcfffebadeeffdbafbbeaa
  | 1, 13 => 0x6db5000aaaa2800002effc0000fe38ce38ccccb09ccdbbf7b336afdbfadb6ff0fc36ffb4aff3fc3cf0000000000000000000000000002495249f0ff3e0a0a2428e82b30ffffffffffffedeeffdbafbbffaff6a924aaa003ffffffd715540fffacff8fffcb2dccdbdb2bbbeaa
  | 1, 14 => 0xdb6adb60f00c070f1c10003c4c00000000000001b5549b1415540cfffffbeffeffbfffffffffff7ef100214500100640024000000810fbfefffffdff7fffffbffbfffffe39de38ccceb89ccdb9baf336aab40ab6d00f016d00ff500003c30b40fb6d00f03ed00ff500c03c30
  | 1, 15 => 0x924afff5555d7ffffdbd73fffff0000000000001b5549100155400ffff924aaaa2bffffffffd5540f4bff4b6ff0fe92ffb4affffc3cf4bf0492ff0fc12ff00aff3fc3cffffffffffffffffffffffffffffdb6adb60f00c070f1c1c303c4c349204920f00c0000000c30280c3
  | 2, 0 => 0x924afff5555d7ffffd1003ffff0fbfefffffdff7fffffbffbfffff4bf0492ff0fc12ff00aff3fc3cf4bf5492ff0fe92ff00affffc3cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4aab6428eaabf002df02d000f3c0aab4028c00330
  | 2, 1 => 0x6db5000aaaa2800002effc0000f4bf0492ff0fc12ff00aff3fc3cf924afff5555d7ffffd1003ffff0fb6afffffd5d7fffffbd73fffff924afff5555d7ffffd1003ffff0140310400200a40024400400000ffffb6dfaff3edeeffdbaf93f3ab6dfffff5fffedeeffd38fbbff8
  | 2, 2 => 0x824ae3f4445d49eefd1003337f000006db5555d4000000002aabf0efbde38eeeeb89ccdbdbaf336aa000000000000121100245044005fd20fdbfff5d7f554bfd73fffffffffdb6ffafeadeeffdbafb97caffffffffffffedeeffffffbbfffb6dfffff5ffffffffff3cfffffc
  | 2, 3 => 0xfffffe4fffa2a4aab6428eaa800efbde38eeeeb89ccdbffff336af02406db5555d7affe10003ffbf0ffffffffffffffffff528fffff08208efb5555d49ccd91003bbff0ffff924aaaa2bffffffffd5540f02df036000fe80aab4028c003c0e38cefbddddf49ccdb9b2bbbffa
  | 2, 4 => 0x924afff5555d7ffffd3453ffff5ffff924aaaa2bffffffffd5540f2495249f0ff3f9f0ebf3cfc3f3cffff924aaaa2b6ffb6effd5400f2495249f0ff3fbf5ebffffd7f3f0095000000a2800000028c00000ffffffffffffe4aab6428eaabf000006db5555d4000000002aabf0
  | 2, 5 => 0xe38ce38ccccb09ccdb9b2b336aaf3cef3cccccb2deeff9b2b336aae38cefbddddf49ccdb9b2bbbffafd20fc0fff003f554bfd73ffc0fe100ec0ddd0009444b9923bbc0afd20fc0fff003f554bfd73ffc0f0000000000001b5549bd715540f2495249f0ff3e0a0a2e3ce82b3c
  | 2, 6 => 0x4bf0492ff0fc12ff00aff3fc3cfffff924aaaa2bcfaf7e3cd4100cffffffffffffedeeffdbafbbffafff0fd2ffffc3fff4bfff3fffcf000000000000121100000044000ffffdb6ffafea4aab6428ea83c0ed20e00eee0009444bfd733340fffff924aaaa2bffffffffd5540f
  | 2, 7 => 0x2495249f0ff3f8f0e3e3cfc3b3c6db5000aaaa29b554bfffd5540fffffffffffffe4aab6428eaabf0fd20900aaa003f554bfd715540fe3cee3eccccf09cedf9b2b336ea0095000000a2800000028c00000ff6affffff5d6deeffd923bbffa924afff5555d7ffffd1003ffff0
  | 2, 8 => 0xfffffffffffffdfefffbeffbffee38ce38ccccb09ccdb9b2b336aadb6adb60f00c070f1c1c303c4c3fffffe4fffa2bfffffffffffc0f02df03f000ffc0aab4028c003f0fd20900aaa003f554bfd715540ffdb5fc9ffff3ede4ebdbafbbf3affffffffffffe4aab6428eaabf0
  | 2, 9 => 0x2df03f000ffc0aab4028c003f06db56dbfffffc00002effeaabff000000000000000000ad700000f000001b0005d4000000000003f0dbfafffff5fd64aab40282aabf0dbfafffff5fd6deefd9ba3bbffa6db5000aaaa2800002effc0000fffffffffffffffffffdbafffffa
  | 2, 10 => 0xfd20fd2fff0c3f554bfd73ffccfff6afe4fff003ffffffd73ffc0feffdefbfffffe9eefbdbafbbffaffffffffffffe4aab6428eaabf02495249f0ff3e0a0a2428e82b306db5000aaaa2800002effc0000fb6dfffff5ffffdfefff3cffbffcfbeefbecfccf0dcedf9b2b3b6ea
  | 2, 11 => 0xe38ce3bcccdf49ccdb9b2b337fa00006c0555000000000002aa800fd20fc9fff017f554bfd73ffc3f00006db5555d4000000002aabf00000000000001b5549bd715540fffffffffffffe4aab64ebeaabf3b6dfb6df0ff3fcfaf7e3cfc3b3c
  | 2, 12 => 0x924afff5555d7cfaf50003ebbf049200000a0000000000c300000324956dbf5ffff8f0e3e3cfebbfc924afff5555d7ffffd1003ffff0ffffffffffffe4aab6428eaabf06db5000aaaa2800002428c000000000000000001b5549bd715540febace38ceccb09ccdb9f3b336ab
  | 2, 13 => 0xb6dfffff5ffffcfaf7e3cfebbfcfffffe4fffa2bfffffffffffc0f4bf0492ff0fc1bff49bff3fd7cfffffb6dfaff3fcfaf7e3cfc3b3c6ff5492ffafe92ff02effffc3cf000024900501400000000002830ffffffffffffffffffffffffffffff5fdbfffffffffebfffffffff
  | 2, 14 => 0xffffff6ffffebffffffffffffcf924afe4555003ffffd1003ffc0002df03f000ffc0aab4028c003f0ff6affffff5d7ffffffd73fffff240500000a02800002400c00000000000000000090049100001400b495fc9f5ff3fff5ebf3cffff3c00004920500c0000000000280c0
  | 2, 15 => 0x900a9240000005001c1000004000000000000000305081c30144036db5249faff3f8f0e3efffc3b3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6ffafeb6ffb6effffc3cffffffedffff3fffffffffffff3f924afff5555d76ffb40003febf0
  | 3, 0 => 0xfffffffffffffffffff3cfffffcfffffffffffffefff7efffffbfffdb5900aaaa2bff5ebfffd5540ffffffe4fffa2bfffffffffffc0f024a0360000c000a140000000c0fffffffffffffffffffffffffff024a03f0005d40aab40000003f0fffffffffffffffffffffffffff
  | 3, 1 => 0x4bf06dbff5fd52ff00aff3febfffffafffffffd7ffffffff3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb5fc9ffff3fcf0e3e3cfebb3cff6affffff5d7fffff5003ffff06ff5000aaaa2baffe3effd5500fdbfa924aa0a03ffffdbff15540f
  | 3, 2 => 0xfdb5b49faff3fff5ebffffd7f3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff6a924aaa003ffffffd715540fffffffffffffffffffffffffffffffffffffffffffffffffffffffff6afe4fff003ffffffd73ffc0f924a9240000024aab4000000000
  | 3, 3 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9000fc9555517ff5e91003fff30dbfafffff5fd76ffb4aff3febffffffb6dfaff3e4aab6428e82b30
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 414 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 414 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 414 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 414 then wireAt i else 0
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
  | 6 => 100
  | 7 => 916
  | 8 => 647
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x99fd88d59943747095aa9ec094c7d23094060d61904348c98e3efec6889558798472edc681bd1fa080b97c6b7ec8e7807b36d8787b1f974e79a5fa8e77dfdee276b1b247768759c774d71f6c726281e66eb06af06ead52ac6dedff5d6ace234b693f071d6861185366c5d7b9630983e05ea259845b3254f15b22d1cf5ac4c7645820fe27558eafaa537f9fa74f713310491f834c47a31b9f3f4349bb36ae1e53348c67ad34194d79329eda4332614f1e31b2df2e2e5bf54a2dd4e77b2ceb89012b80bda32b04c0c42a816c9926dfc6b124ff3a462435d0ba225ba2a71b4098fe19e1aea0170f9a5f162ffba312dbdb5f12bd80101157c2f80804d62c03ee755e
  | 6, 1 => 0xffef50eeffb0003ffa705fbaf8f88370f7c08ac7f0671a5eedd6c0a1ed0c3b79ea6e33bee7f3f112e4f86da1dce627f1dce38613daf4056fd85822b8d84bc830d645fdc1d62a94aad5d3450ed35f4142d35c4658cecd749acd4a5997cd200043cb2b6903c5409890c3877ec6b9a6cec1b81a6900b32e3473b0b5161daa54cfa3a43bc6ac9e2b60519e238c2b9d801a9c
  | 7, 0 => 0x111ba5e1110d860010b7f35f105286ac0ffd77280f34d85c0de7e27f0d1c85c60cd2b54b0cbe7aec0c90f3d70c6102920c51f0e90c33e2950be626c50bb538790b9cd77b0b7a9a260b5267ab0b4a6ae40b0786ce0af91c830ae507220ac65b250aa61d9b0a91bd830a5779500a448bfe09ff173d0975d7d20944c5ab08ff05a508b5a2c80854b334076ca8b5073101d606a588730693111506702c4b061c45b504f27c6e04c274a204bc78390488472a046b9328045ad59203e90c91039d8bc8036ac188034829b80313303702d6b59702af43b60285c8da0230888001c8edaf01c0a2e701bd79070126197400e3454100ddacaa00a4a32e005c1ca100162e73
  | 7, 1 => 0x2277646121f97daf21a2013420e5525020c844d420b904b8208cfc25205b4efb202c095d2014f6c61e54eed61e42d59d1e1458bc1db1811b1cbc460c1caf01861cadccc41c1b4f211bf5e1041bbca6341b80cfc91b6db82a1b61e0a31b37b0251b1668801ae869901ad7126d1ac2fba41a42a17d19f6988819796659196f8b131931313f19011df918c2ec081874ded017f82e6017dcf0d8178e88c9175808f016ebb48e166030cc165ad6cc163e723d163044fe160187df15fa42c91557faf414a557e014a2713213b00445137d159a134c178f130fd46b130279f212f79db5124f981e12468c3812373fbc12344f221217d218120d0f3e11baf47f11ae482d
  | 7, 2 => 0x31fa49f931d426d331b1172130f34d8830e893b330cc821c30be6335306c4876300dcf042fbed9f72fa1bc442f996bda2f89382a2f547a8d2f3b37e52eecde952e7a9d432e44bd4a2e30869a2e2d98992df55b692dd7bb7d2d52aa522d3c4e342d20ab452cd3970b2c46766c2c3c23272ba205482b92157d2b41ce8e2a6e6cd02a06d64b28fb3b4428a985ec2891e9e228727a44286a6b1e283e332627af3d69279bda7727978bfd27658a05273ffb7f26eb0ba526cf67d326c7b764268b5817265d7657264359e62605cd0d25b09a14256d331d255e7f55252081eb250832b523f4142323aa150623622185233bb589231151c222ee679722e7075722d4f880
  | 7, 3 => 0x43c02be1434ed347431c03ea42671da6425cbab841d1236f412de94d412b806d4128b85840f6352840b0f8cf407c8821405f465d3fea01423fd7371e3fbaa9753f61959f3f4384b93f0ca2f23e80882b3e7aae723e5784fc3e492b2e3deb313c3d53b7463c7613233c6ac7813c1464d73be1bdfc3b8dcaae3b8824803a98b8af3a6dfa2b3a67699539eef4e7398866643981a1203966a7d5393070e137ed4d173762894337253f0436e9b4de36b4cd4d36a54b32367e9fd23652973f35d2ac5935c8ed593582d567354007b035179ab534f5a8ff34ee810e3435bb9833fed9d133a2557d336bcf10336609f73347b6d533386e2b32c021e832607e9c323d5847
  | 7, 4 => 0x5ae63bb05a3f1ea55a25d2055a0cd13059dd02e55913de895911a691581dde9757e3f66c57542c31570ee07557070c4f56a319c956706fb2562a450e5600458e55e5f96d55cf124055b87fe2554d3e5654f92f25547a41505476faa3543b8d5a53fe502253f4d42853e2c52953ba0d8352ffcd5b52e70f8f51d60f3150a895734f3155844f30de944ed05bb44deb8f024dd2f6ac4dcd86d54d9065bf4d5727714cdeec904cb435194cafc42b4c03fe494b0b215c4b01ae4b4af7ca634ad8304c4a80849f49dc731d496c782f495a9597492e02a548be4be2487a726247227eea46ef871d46866525461b34f4459acc52449cab7f44902830446036eb43f0fb04
  | 7, 5 => 0x6d7205746d0f56f16cb71cf26c6bae5c6ad57c6269d744bb691b674b68fccebe68e1c6ae68ca457668bb60346889e07368825ff86810f87c67e60ba467ba188f679e922067886c836770f194675cdf696706b16a66cc128066c92d04665459e065cee4de6570d987655ca04e651a5e0d64e4a61b645d12ab6412283563e0daa363c5e81263c01e0762e9a1cf62ccf2c4614d2556610e0eaf6105ed176101f15c60ec502060c74965603d677f5fe1b2e85fab53705f58cc9f5f57bf115e7a48b85e2af37d5e21f32a5e0501665dfd2e695da550395d448e255d2738d75cc5affb5c75eba05c5e381e5c240b335be9bf4c5bd7019d5bc1c96e5bbb63e35bbae509
  | 7, 6 => 0x7e36f1407e1af66f7e0913087e0543c57d6c15fc7d58310d7d4e079d7cf068a87c99a72f7bf5e21c7b4e4f277b4e07a07b3c6fc47b2246947b0f8c157af082727ac9fa527a9af9cf7a6cb7da788bfb44788830f1785591a87801268777e914aa77b1e1af76bc47ef769cb79f768628ac7679e2cb763e52c0761b003276030299759330d2758df98c7567283f74fe44c9746f70fc744bcde373e0f255731dec597318b35072fb49e7729ab36a724b4fc4717cb6c07168e67070fde92470f0696570e818fb70b89b5770b3aaf070abd6ca708d871c7047e4446fe36aab6f61bd9c6ed685a06ed607c66e9a90b96e843f0f6e295eb96e0f47026df63dda6df49048
  | 7, 7 => 0x8f0d1f5a8eec82708ec5d16a8eb428be8e112fb38dfdb1fa8deb1aab8d87d9978d4c72af8d31ab898cff7a538c3f7de58b02c9b08adf24788ac96ee18aa2b39f8a6c67b389d173e489a8159289a68d6f898d9a648986d059896d434e896c9c9e8961623c8928276c88eb1ddf88816c49884293a5879cb8be86e0833686cf900d8698f625868b433b8611d76785ef0333851263eb85056fa584e0a4b384dd550f846045eb843e0b2883bdb7d783b60a8a83af0ef98395fa128334e44f832e30be832734518293aa7e81fd568a8162ab30816145a28159c9f0812d36fe7fa386e27fa2c0f47f7890767f34ac6f7f16c98d7f0d5c5f7eeebb767e7907387e59516f
  | 7, 8 => 0xa2d4b0bba23591f7a1d88848a1a13cd0a17cfcbda0fc0317a0a291f7a00a0aa49fdbda659f62c2b49f5aee8e9f25729f9ef5815a9ee8402f9e522e459dede79d9dbfc3e49d950c5d9d693aad9d1cd3b69d1992669cfce74e9c952b279c83ed149c5450049c115c8e9bab27c59b9919d19b78c7539a3a2cdd9a29480f99ffa31e99eba47299d39a8b99b1f7a4996a544a9966806a993a6305991a769d9907b8ee983e43a297acbdb1979656a29787e530969f2afe9615072495ff349394b95f9b94b4569093455bfa92346d7291c827d091519451914fc5009144f39b9126458f9117501e9113a2ba9110daea90faa97290c20f4b8faa386b8f7661298f0e14ce
  | 7, 9 => 0xb8d73c9cb89c9b0fb89a4bd5b81bab46b7a1f54db78e6097b777c4cfb7599c14b6c19e31b6783b91b5cf44b6b5a4d64fb5835a45b57b861fb55e57c8b5386053b5179399b4f05d68b4e29900b485229eb39f40f0b398956eb3467aafb2e60a1cb2e14902b2df2d80b2c8fd75b1d6f7a8b1c24a7fb1a32fb5b1144080b0bdb0bbafc83bf0afbc58b3af7d8e39ae500f21adc0bf04ad977fb2acaf05f1ac124d99abb90372ab8d39dcab790feaa9430d46a94040b6a93de178a91738cba8f94be6a8b2df49a8b0567ea6d67604a616e4bfa5b5c75aa596f8baa56db6dba4f402a5a4d3afe8a4a026aea478b6a8a46ae2b5a3e997eaa37e4e9ca3346e91a3120dc9
  | 7, 10 => 0xcc312688cbc0b069cb82671bcb503a95cb339bdfcb1388dccaf61bb6cab00f5dca7fe95ac9c9b956c9bb3a42c926e51bc91f10f5c8bb1e6fc861f688c7adb006c7699c7ac70134b2c6db6c58c61e73d1c5fce653c5baed76c48290e4c4484cb1c43be9b6c439c78cc24e5a2fc2392c1fc21db6f2c1e6d52bc19019f2c18604b2c1816788c17a63ddc1609695c1275bc5c11c134cc0aad342c09c8d01c041c7fec03691f8bf9eb5febf4c849dbed35d5dbebb03bdbdd6c696bda6d551bd816734bd166e26bd0f724abc8cd5b6bc62989dbc42ac35bc40f28bbc2fee86bb907953bb3418a8babe8c3aba307dcfb9ef2732b99d2edcb98de3f4b951cb63b93a8390
  | 7, 11 => 0xdbc2816ddb8b9fa6db57c61adb33a2eadb126aabda222d67da17b84ad9c529f5d9aee5d4d9a07129d98405e5d8c02ba6d82bb268d80ace98d7c9d0fdd761f70dd7547389d74b9fccd72631afd6ecf6dfd6cee20ad6751751d633f60ad6076318d59440b6d4f9c91cd434ae3cd42cda16d3c8e790d3a72901d3984e2ad382c7acd31ed56bd3085275d280a71fd1b12bfdd154c6f5d10f2d3ad0e8f49cd0e5cc5ed09ce116d06336b0d02833bad008803ecff37eb9cfb91ec9cf8fac33cf7262f4cede3082cea14582ce763cc4ce2a00c4ce143b7dcded8847cdd1fc9ccdb430fbcd679067cd3d5fe9cd27f3c5cceb452accc34049cc493475cc446739cc3dd6ab
  | 7, 12 => 0xeb1a5020eae07d5beab87239ea8f7b63e9a35f3de95de944e940d095e9000c28e8f1bc24e8cc06c2e8bdf12de8b9d05fe88dc7cce888e5d8e882fafde7e1bd1ee7c77049e776c717e758663ce6c04563e690109fe65905a8e6264571e603d098e5eb0704e5e4a01de519b546e4fa7372e4b2b810e4ae3a4ae3e840e8e3d9d697e3c85480e3c4c299e3b596d1e36e83d1e315edcae2443485e2269ec9e164da7ce13c4d92e0f8803fe0d4dae4e0cf0ae9e02ea024e0277a65e01c9ac7dfddbc7fdfcc4edcdfc005fcdf6a9961df0df2f6de635fcdde1a2cf5dda7b50cdd515f9add1950dedd191330dd076f96dc9f5b07dc7605b3dc1e7956dbfed891dbef145f
  | 7, 13 => 0xfa82cad5fa73d564fa0eb0fffa01c57bf9fde3c6f9f3480af9b1e2c8f98415fcf9450ecff906bdb1f8f7ed2af8b10098f8b0cc1bf8aa079bf86e9ce7f84907b6f7aedcd5f766e720f6be1b59f6a6a6fdf6819ca5f6560fcef626edcdf5e3b212f5c5df46f49dd205f494a606f473714bf41d8411f3ba0ee0f3b2c976f3412ecff2d47587f264f621f25e5fc3f1ee5b8bf12f6228f0f93e04f0efa983f0eb88a8f0dc726cf092b589f06e3af4efc08131ef660c43eefdf988eeaa9cb3ee9f484bee5db8d9ee587d50ee23b6ebed828e9eed489653ed279227ed2790bbed0991efeca061deebbf6fd7eba62559eb8a2c20eb795483eb72ee97eb5b6847eb3c8130
  | 7, 14 => 0xffd147e4ff9076e3ff6babe3ff49b02fff002d24feda9194fed01455fe9349c5fdf39789fde618fefd8d0b63fd3b8b21fc305541fbbd6a92fba17b77fb914d86fb8547f4fad9257cfacdb0a8faa06856
  | 8, 0 => 0x17483212165c071915ecdf7b1526407d151fd8b11472a59a143b447a13f182571398ef5013741cbf13172ba7127e084311f56dd811aa665d1133706110fb98ac0fd78a7a0f3fa5900f0eb80d0e1ba54d0e0815b50dc84fe20d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830adca4e30ab35a530a944c7d0a7b81a90a6e173a0958a757092d7b59089092cb084ce4640833f081082f42f207db97c8075725aa074f518406eb5efe069910f8068a022605dedabf053879fc05133d1404f8aa7204f0cf2c04d926380449746d03c5ab72030b9f2e029f3d0302364b0c02211b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2e5ad0f42e1d54c32dc2dfc42d964cd22d8ab2772d85324f2ccb26342c75d4d22c6412602b7606152b6edaf12b6276682b57d14a2adb030f2a709c152a68cb132a4383fa29c146902993b03c298a64c92946da27292cd5a027b71d74277001772629e4ba25c7729b254a64ef252c39f924ebbc022406283b23d66c0123c8f7f123ba19b023511c7e2337f35b22e2f89f22a83ace224ab55921462e5920e98c79209f6777204a082920413c611f6c42e51f598dcd1f233dd11e1f0c7f1dedaf2f1d29cf891c4f9d401c4397801bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a512f1a1a3c9bce194af0fa18d249fc182316f117d0b1b817beeb921795e897
  | 8, 2 => 0x465611ed462e36a1460f7327455186bb44cc331244bce07c43007ac44273a13c41a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f565a033f22939f3ef803273e95daab3e26646d3e110dca3dc259163d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53bef7fd43bec44403b772aa23b26574a3ac240543a9b4ae03a5d6d8d39b58883392c4c5d37db8c59378e462f37839df3375cae673681c02036703f8936650291360b263135a63ddb35758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f3338a5e132c6f13132624d2e321af598316d48f4315b8c38315793512f0cf3a02ee48080
  | 8, 3 => 0x611f4c9560e283725f0070025ec4e5225dfdfb1f5d9313835d2be6265c99a7b05b8e454f5b642e405abc8ed05ab837c45ab1743c596d879458d9d4175843cc14583fe4dd57897d185709eed657071c3856f6dacc5682191155802c5955432b30551bf51d54c40230547a381d53f2a6e153af9a6d5398c6f2530624a652d9dbb35288adbf520cb6185169f3c25146eedb50d3f8894fd5168d4fd261444fb656414f47666b4f3dc68f4f23b3f54ee79c974d654bd94d6518eb4d625a1e4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934b8bd0864ad6c4c94a46c8134982a83a487a726248729a874824f9f147b97a1f47aa86504732c7a14719203d4674aa7a
  | 8, 4 => 0x75a338447583527675799391755088bc744b2fc67433b9e77432ac4a7404923073f2d57473c806ee72de8bd972ddcc4d7265fc27724be98d723112c2722f1a60709f29e06ffb47d66ff842d26fe334a96fc23a426f18262b6efb5b9c6e6019a66def1a866dc9ac696d9071996ce1db266caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe8698745fb696c7d4d68fd01ac687be4eb686b79bd67c38335679d2e7c670c27f966a83bea668492776673a3f3661c891c65ac0cb865a9e554659bd6d4658d4dec6589e6d0657e3cb1650d018564ea79b1640b0b2163e72fb763e0daa3638ebfe4638c7ff9632cf89862f571bb62e4a82462e15165616e6cfb
  | 8, 5 => 0x8af104c38aebb8cd8addefd28abc432d8a80765f891d8b73890870db8870e3ea87d44ae687b9792f879cb8be878f7c00878bfb77873e4523863dcb34860986fd85618e77852a6cca85096e75847d64f5845f52cd84515c6283cb0ce1834f786382bdd06b8245fc6c8162dfe380f8674380bf2f29808328c38059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677f2675b77eb1fcf27e66cd0b7e5546467e1a41d17d7af2fe7cd1c3137cc8d37b7c35fc257b34b1e67b0410d47a7d51517a73dcc57a72d5957a32246e7a11fe8b79eed83c79eac4a479925e63796de2c7789c2ad677e702e1775fe21d7703944876f5200b769239d87680845376104223
  | 8, 6 => 0xac03c689ab8343f3aaa5def9a9dcb0daa87d0737a854886da8249728a7b45779a787170ba7325707a51d260fa5131d6fa381d7eaa1f93924a1b7ccb99f9d36f59f7083209f665d639f1e214a9e7fde839e6b37349e57715f9d9b0b2d9d99e6009d7dd3be9c2db8489af4a6149a6fb1559a6434249a2e810c9a24df7599eba47299e605dd99d191d898a02c33980b9786972cc7c8971b0b0c971576b3969dce7695f6170295a5e4029575775e9462b9ff9430861d93ed392e92e0a5cc92b76c1d9258643392239134916cbbed9117501e90bdf752904481bd8fb8059a8f532f108e9eb3de8dbb17a38d9263128d8d8c8c8d6196138d217f1f8c564a1f8bd5dd3d
  | 8, 7 => 0xc5af4d4cc5abd254c520b378c4fea445c401c7bcc3c94e1ec35c2706c31a71ffc1c961a3c1a17268c11ea7c2c0aa5105c007f3c7bf932072beb27013beaa9bedbea0b357be46a967be3cff8dbd919daabd29a123bcb47917bca947c7bc493651bbec2fc5bbe65413bb73ec4ebaf6b536bac7e909ba6412eaba5dd02cb9a9397fb94a71c2b917cd8fb91526ddb89cf869b77b7096b7304f88b6d8d75bb6b87180b5f3d32ab4005fd8b359fd8cb30751c1b2716118b21132e4b12b8a76b0def860b0ba412eb07988ffafe6373aafdf0f0daf18598aaec60e88ae42d19aae320383adeac070ade478c5adba9d43adb40031ad8f2f48ac905a35ac6a2aeaac0707d9
  | 8, 8 => 0xe2b31bb3e2699555e1daa23be1b418c1e1424fc0e11b01c6e052c65fe02ff8c6dfdc66f4dfd17d5fdd4e61d9dcdb46dbdcae7700dc400327db22e5a3da3e4308da3bba91d9d02d79d9ce1a0cd9ab3204d96314cbd8a178c2d8a058a1d866e599d7a55292d5a17579d56e1b5dd56a2110d544fd3ed4faffb6d4029aa7d3770f2dd33a43c5d3261dd9d2ef3c3dd2cc32a8d0a58c92d0a04b2ccfeaf2a6cfe6bf07cfa4eee7cfa4cb5dcf2bfc21cf1e1ca8ce8acdcdce88a557cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2cb078035caada87dc92832a7c88e04d1c8281008c7d6cdfec7b2b977c78ef939c6fce2b0c6961c3bc665ab70
  | 8, 9 => 0xfdae81a5fc519ce6fc481500fb8c9ad2fb7f6cb6fb741cc7fa8ae9a3fa15893bf9305a69f7e6f7f4f76ac41ff7022c30f6ba45b7f6b1a46cf6775773f65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2becd6af2806609f16dda4df110d2ecf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbff09d6ea6f07ed1b1ef83ac5cef56e089ee2ab061eda38237ed4cb68ced407379ec4d3744ec49cb77ec02065ceb94363ceb2abf7bea205b2ae9b49d18e98d012ee955a311e90c618ae8a0331ee7b46f4be7919837e75a5974e646e807e642a797e605e7c2e5b9d19ce5b3348ae4f1973be48b24f7e4491768e39c45fa
  | 8, 10 => 0xffdc5800ffa59132ff4ee851ff42f187feb4916afe02d276fdcbb131
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x18011850481000000000061235014300002300a90200098104808006c02a40800420d4200000000000180000000000006c02a4040026041202001b00a9010001a20081000000000060026041202001b00a901018d4050c00006c02a4040026041202001b00a902050d5350c03806a9a8600003601520200000000018000000000c006a9a84000046015204000000000280000000014004a9a84000000000003
  | 6, 1 => 0xe21320918000180420810000000000600050d4200000000000280099350802186a02860000000000030002c6a100000d8504813806a9a86000036015204002108a10000098504810004c08240400360152020f1a80a1800000000000c004002c4080000000003001300a9020000a350800006c02a40800008d4200e21326a180000d805481000ca900408000688420000000000018008001881000000000060036015202
  | 6, 2 => 0x4e9a80a18000098104808004c0824040000000003001b00a90100012350800006c02a40400050d4200001b00a9020000000000c0040024409c426412300001300a9023500a050c0000000000060000000003001b00a9010008043481000400a8409c4264123008a2106a1800000000000c00031a8400002000e2040a1906a18000118054810008c02a40800000000030010064902420d4050c01a8628286000020115204
  | 6, 3 => 0x2800d805480800000000060000000001
  | 7, 0 => 0x6a0810001200880000c222a4000000000000000000000280109048800000000c2080000000005000000000000000028410000000000000000000020000000001800000000140000100208000000000200000000028000e0588000000000006000000000500014829000000000000800c421a400000080a2000000000001800001044080005028400000000610400000000000000000000c00001a82040000012102
  | 7, 1 => 0x400820000e05080000000000080000108102000000b0810000015041000001002080000000005000000000180000000000008402c400000090820000024031000001202880000c422a40000000000030000000000000002004100003028400004600a2000000000002801814308000000000004000000000200000000018010c434800000921a400000000a100003020b1000000000001000001a820400354d4200
  | 7, 2 => 0x20000000001400c42024000041416200000000000280000000014000102c4000060115200000280b10000012018800000001c20400264d4200003188a90000006404800000019020800000121020000084081001884548000000000000004511520000000000028010842480000842184000000000000000000000180000104408000001c204000000000000310629000000e058800008401c4000000000003
  | 7, 3 => 0x70810001205880000001002080000000000001b00a90200081028800000522a400002140e20000000000000000005841000c420240000620c5200000000000280000048408000000c20400354d4200000048a90000012038800000001c208004040e200003020b1000000a058800000002a2040000000000000006a0800000000000c000301c400003501420000000090820000000000c00000000060000000000
  | 7, 4 => 0xb08100189058800000001c20400028c12000000c4a9000000000000c008401c4000000000005000006a0810000642080000000000000026412200000000000180000000000000022820000018c9200000000b08200000000014008402c4000002814200001aa6a10000108050800000002a208000000000300000000020000000000c000000000000000000050000007082000000184080062a104000000000003
  | 7, 5 => 0x50800000005440800000142000000000003000000908100000000008000901440000420122000000c0b1000001205080000002102080000054104000048410000188058800000000000400000000000000c0a1000000000001000ca21a400002540e200001926410000000210400008401c400000000000200000000018000000000c006481c40000018d4200000000a8810010c43480000002102040000000005
  | 7, 6 => 0x202091000000000000c006a0284000001812200000006a081000993508000000000000003609520000000000018000005441000000000000026412200002288a90000081058800008a82c40000018d52000001c0b1000018843480000c418a4000000000000003020b1000000004840000070284000021414200000000000280188454800004c082404000000000000000000028000005440800000000040000000005
  | 7, 7 => 0x100000420408008c02a40800655082000000c0710000095050800000000000a0000000000000000908100108050800000102c4000000000003000000a882000c9050800006a9a84000000006100002288a90000012038800000910a40000000000030000c84100000c1058800004c082404003501420000000000000011825480000000000060000006102002100a1000000e35480000001a82040000000002
  | 7, 8 => 0x1aa0a1000019443480000002102040000000003003188a9000000000001400c0a1840000600d5200000244a90000000200410000001c2040042012200002304a9000010c02880000091924000000054104000000708000000000014000a02c4000000108102002100b1000000000000c0000000004000090c200002100910000000200410004c082404003501420000000000000000a05880000010144000000000003
  | 7, 9 => 0x18a0510000012354800000102c40000000000050013209100000d8254800008421a400006041620000000000018000000000c0001210400003140220000004031000019400880000000000000001814200000000908200180434800000000000a0042109200001326a10000012058800000000000600000000030000000002800000000000000000006000000000300000000020001205080000c420240000048d4200
  | 7, 10 => 0x1b00a9020000001840800c420a4000000000000001b00a9010001201880000842124000000000004001326a1000010c058800000501c4000000100104000000000280000000000000001c2080000000000002288a90000000000014000502c4000046095200000000000180105038800000000000000620c52000000000001000020388000000000000000000000300000000010000005840800070284000060416200
  | 7, 11 => 0x28000000000000001802080000108102002100710000099048800000000c2040000108104002108a1000000010440800001002080000000000000000a882000000484000000000006004640e200000000000200002028800000000000400354d42000031a0b10000000420410000901c40000000000030000000000000d40508000000000006000190820000000070820000042040800002102040000000000
  | 7, 12 => 0x102031000000000000c000322a400006210120000000000018000010440800050284000000000004000000708200000150410000100c40000650c1200000000000000000000008000119040000621052000020a0a10000181430800008402c4000031416200003180b1000000605880000c422a40000000000030000007081000001044080000000006000000000300218869000000005441000842284000000000005
  | 7, 13 => 0x2000004004100000024208004600a2000000c6090000000320410000102c4000000000005000000000280012414800004081c400000000a10200000000000000e454800000900440000605082000000000002800d8254800000902840000000d4102000002a08200188314800000002a20400068d4200000006a081000d4450800000000000600250952000000c051000000005840000c082c4000003816200
  | 7, 14 => 0x18000000001400c420a4000006908200000004008200000000014000000000600604162000000000000000d805480800c212a4000000006100000000000180000048410000000000a00360152020001c60900000d405080000001282000026412200000000000180000028408000502c400006041620000000840810000242080000000000040000000002002304a9000001202880000840284000000000005
  | 7, 15 => 0xb08100000000000000a22a400000005510000000000018010803880000000000080000012102002120510000002434800004c824400000181620000000000020010842480000649904000032016200000000000000000000014000000000000050162000000020881001080488000001212400000000000000000840820010840480000c622a40000000000050000c8410000000000000008c12a408000000a102
  | 7, 16 => 0x7080000124548000084192400000181620000000000000000201880000c421a4000065002200003028610000000000000004a12a400000000000300000000020000042040800001a82000000015104000240b100001940388000000000006006510d20000218869000000000001400001002080000000000000000908000000058408000521a40000000121040030a0b1000000000000000861a8400000080a200
  | 7, 17 => 0x1407100001182548000009182400004201420000000000018000002841000c082c40000000000020000c861000010835080000629a8400000381620000004071000000000000000c082c400000000a10200000000018000000000c000000000000000061040000c0510000000000014000002c2040062101200000000708000000028408006c12a4000042095200000000000280000000000006c02a4080020412200
  | 7, 18 => 0xc8410000000350400006c02a40000000000030019264100001884148000084024400000000e10000000400820000000000c00842284000000000002001302090100184434800000d21040000420d5200000140b10000000000010008682c400000000000300000000020010c03880000000000000000000000000040b1000000042041000001a8204000000a1020030286100000d8254810008402c4000042416200
  | 7, 19 => 0x2188690000000048400000702c400006050c20000000050810000000000c00090144000000000000000000b0820000a050800004c82440000000000030021007100000c5038800000008220400000d41000000c071000019443480000ca182400002641220000000000018000205880000840044000036015202000000000280006058800000a02c4000000016102000000000280000000014000000000a0036015202
  | 7, 20 => 0x1810588000000014208004040a200000000000100000000014008c014400000180a20000000000000000000000000c2192400003609520000000000020001205880000090044000000006104000000000280000000000000000000a000080620000310869000000000000c00ca0044000000041102000000000280094254800000002c204000000000500000000000000000000000641a84000043014200
  | 7, 21 => 0x130209010000000000000c622a4000000000000000008408100000300410000000000a0042105200000000000180108008800008c12a40000420142000018a0a1000000605080000842124000000000005000006a08100098054810006c8244000000012102000140710000000058400008621a400004301220000000000028000000000000000000060000000003000040710000002214800000002a204000480a200
  | 7, 22 => 0x280000000014000000000a003240a2000000005081000060388000064990400004511520000034841000018d058800000000c2040000144104000004208000002254800000002a20800038c82000000484100001084508000007028400000010810400000050810000000001400011924000000000000000000b0810000e05880000000000000042016200000008408200000048400000000000a0005016200
  | 7, 23 => 0x1c0b1000008505880000000000060002816200000000000000000000014006a9a84000000016104001b00a9020000a050800000901c4000000006104001a80a10000194304800000000000000028d4200000040b10000012058800000002c2080040416200000000000180000420408000000c2040001816200000000000180000000000008402440000048c5200000240310000099350800000512a40000008d4200
  | 7, 24 => 0x310869000011802880000ca0044000042016200001900a100000942548000003212400000000e10200000000000000a3548000000082204000081220000000090810000000000c000002c204000000000500000000000000004841000000000080000015102000000000000000028400000002c20400000d4102000046a900000990388000000028200000000a1040032886900000000000000000282208000000e102
  | 7, 25 => 0x6a0810000000001400000000040000015102000040710000095058800000000000a006041620000132091000019430480000c422a4000020508200002108a90000000000000008402c400004240e2000000c05100000c9058800006ca1040000360552000000000002800d8254800000000000800000000050000c86900000d8054810000002a20400000000030000c0a1000000a048800000100c4000000016102
  | 7, 26 => 0x18000005841000c082c40000000000050000000002800000584000000000000000000610200000400820010830480000000000080004806200000280b1000000000001000c622a400000000000300000000000000000000c0009190400000380a2000000084081000d405880000090284000026412200000000000280000000000000721a40000421092000031082900000d805480800000000000000000005
  | 7, 27 => 0x3200b100000120588000000190208002604120200000000000000000001400000000060026412200000000308100191058800004c9a8400000000e100001302090100000000014006499040000634162000000c071000018c454800006a82c400000000e1020000000002000d805480800842284000000000000001b00a901000000000140000024204000000000000132091000000000000c000000000600000c8104
  | 7, 28 => 0xa8810019430480000000000000043414200000000708100000000008000120a4000036015204000006a08000000000000000302c4000060095200001b00a902000000000140000000004000000e104002120a10000098104808008c0aa4000000012102
  | 8, 0 => 0x70800000005840000000aa2000000054104000000000100000000008000000000400000141000000000002000004204000000000000000000610000000070800000002840000000000080000000000000006a880000000000080000210200000000000200000000010000043440000001902000000101100000000000100000000008000001c20000000121020000000000000000184000000218200000000a104
  | 8, 1 => 0x8408100000000010000002c208000000000200000840810000045040000000242080000002100000008a88000000058408000000c200000009510000000000010000002840000000000040000000003000008088000000000008000001c20000000411020000000002000001044000000190200000000e100000008488000000214400000002c200000000000200000090810000045440000000242000000000002
  | 8, 2 => 0x1000004304000000000004000000610000000000020000000840000000000000000015104000000508100000050400000010a200000001210000000050800000000000c00000282000000000004000000000280000058400000000000800000d410000000010800000000001000001822000000000000000004a882000000504000000000006000000e100000000b08000000028400000001c2080000000002
  | 8, 3 => 0x20000000000c0000000004000001610000000000028000000000800002102040000014100000004a080000003244000000000006000005410400000090800000035440000000242000000000005000000a88000000038400000002a200000000000000000000020000004840000000000040000016100000000508000000404400000002420000000c910000000000000000001840000000000040000000003
  | 8, 4 => 0x10800000035040000001022000000041102000000000200000000000000000000a000000a10000000000010000004840000000000000000108100000000908200000058408000002c2080000095100000000000000000000000000002c200000001210000000000020000005840000001aa2000000000002000000000200000454400000001c200000010810000000848800000000000c00002102000000105100
  | 8, 5 => 0x28000000001400000aa2000000000004000006488000000000000000000000800001081000000000001000000000080000000008000000e100000000000100000000010000001420000000d4100000000000000000000010000018220000001081040000040880000000000000000028200000000000400000000010000002840000000000040000105100000002088100000000010000002c2000000041102
  | 8, 6 => 0x3081000004144000000000008000000e100000000000100000420408000000000800000c8100000000508100000038400000010a20000000c1100000000000180000000010000000000600001011000000005081000000384100000082200000005510000000030800000043040000002102080000006100000000000100000048400000018a2000000000002000006a88000000000008000000c2040000000002
  | 8, 7 => 0x7080000000000000000024200000010d100000000000180000000000000012a200000010c100000008408200000018400000001c20800001081020000000001800004204000000000006000000e10200000090800000032041000002282000000002100000000000200000430400000021a200000000e100000000b080000000000140000014200000001410000000070800000000001400000000080000000003
  | 8, 8 => 0x2000003544000000000008000000a100000000000180000000000000000000800000c910000000000020000002840000001a8200000000610000000000000000000000c00001822000000000003000008408000000008400000000000a0000000003000000b08100000050400000000000400000151040000000000000000000000000000008000000210000000840820000005840800000282000000015102
  | 8, 9 => 0x4a88000000000000000000c20400000411020000000001000000184000000000008000010810000000848800000000001000001902000000000005000000708000000214400000000c2080000000000000000000100000000014000002420000000000040000000002000001544000000128200000005410400000090800000000001000000000000000000003000000308000000038400000002a2000000108100
  | 8, 10 => 0x4840000000242000000016100000008408000000000008000000c2080000000005000000000000000000008000002c200000000e100000000000100000038408000000c200000000000200000000020000002840000002282000000108100000000708000000424400000020a2000000012104000000b0810000042040000000000060000105100000000908100000000008000021a200000000a104
  | 8, 11 => 0x908000000324400000002c20000000c510000000000028000031440000000000080000000004000000508100000420400000000000000001151000000000001000000000080000210200000001410000000000018000042041000000000080000000000000000a8810000000000000001a820000000151020000000001000000284100000000004000000e10200000070800000010440000001022000000041102
  | 8, 12 => 0x90810000021440000000242000000016104000008408000000424400000000c2080000055100000000000180000000008000001420000000141000000003080000000000080000000004000000a102000006a8800000025040000000142000000012100000000108000000058400000000000a00000151000000000002000000000080000028200000000210000000000000000042040000000000000000016104
  | 8, 13 => 0x50800000000000c0000000008000000e102000000b081000000584000000004200000000e102000000000200000058400000022a2000000000004000004088000000018408000022820000000000020000009080000000000100000000004000000000500000000020000000001000000142000000016102000000908200000000008000001420800000000030000064080000000000080000000008000000e100
  | 8, 14 => 0x30820000043440000000000060000012100000000000180000000010000002a20000000000040000003080000000584000000000006000001510200000648800000002840000000000080000015102000000b08200000000010000001420000000000050000000000000000000000000000004000000210000000000028000031440000002102000000000005000000a0800000001840000001022000000002100
  | 8, 15 => 0x84081000000584000000014200000000000200000070800000000001000001822000000041100000000b0800000003840000000000040000000002000008088000000000008000021020000000000000000084880000000184000000014200000010c100000000508200000000014000021020000000000040000000001800000184000000000006000000000500000000018000000001000000042000000094100
  | 8, 16 => 0x280000250400000002c208000000000200000070820000000001000001902000000095100000000a080000000000100000014200000010110000000840800000000000c000002c200000000000000000010800000000000000000000080000002100000008a08000000204400000002c2000000000004000000908100000420410000002c200000000000200000000020000000001000000000000000012102
  | 8, 17 => 0x90800000003840800000042000000000003000000000280000000008000002420000000000030000000001800004204000000000004000000e1040000003081000004344000000014204000000610000000000028000005441000000000000000108100000006a08000000000000000001420800000c1100000000a08000000000008000002420400000c5100000000a08000000000000000002c2000000000002
  | 8, 18 => 0x10800000005840000000a8208000000e1000000009082000004204000000000008000000e1020000000001000004144000000024200000000e100000000a881000001044080000000006000000000300000000018000021440000000142000000108102000008a880000000184080000210200000000610000000208800000005441000000142000000000005000000b0800000000001000000a82080000000003
  | 8, 19 => 0x508100000054410000000c2080000012104000000b0800000000000c00000000040000000002000000000180000048400000000000000000d4102000000000180000028400000002a20400000000030000000002000000384100000000004000000e10000000000000000002840000000000040000002100000000000100000048400000012a200000000000000000628800000005840000000000080000000002
  | 8, 20 => 0x4204000000028200000000000200000000018000005441000001a82000000000002
  | 9, 0 => 0x200000000010000000000000000000000000000002000000000000000000000000000000000000000000000000002000000000080000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000080000000000000000000200000000020000000001000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 5 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_912 : ∀ i, 912 ≤ i → i < 924 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 912 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 924 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)))) (range_split (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 505 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 505 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282302032140073566154286988672368640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104864__k11_aux

theorem PEqualNP.Outside.V_meta_104864__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032140073566154286988672368640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032140073566154286988672368640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104864__k11_aux.upper, PEqualNP.Outside.V_meta_104864__k11_aux.lower⟩
