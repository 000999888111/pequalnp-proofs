import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109858__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffa0a00000f0f0000000000000ffffffffa0a00000f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfaf00000c0000000faf00000c0000000faf00000c0000000faf00000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xeca0cc00eca0cc00c0000000c0000000eca0cc00eca0cc00c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffcc00cc00aa00000000000000ffffffffcc00cc00aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffa0a00000faf0000000000000ffffffffa0a00000faf0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffeca0cc00faf00000c0000000ffffffffeca0cc00faf00000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(20, 52), (21, 53), (21, 85), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (48, 52), (48, 112), (49, 53), (49, 113), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116)]
def r1sG : List Nat := [20, 21, 21, 32, 33, 36, 36, 37, 37, 48, 48, 49, 49, 64, 65, 68, 69, 69, 80, 81, 81, 84, 84]
def r2sG : List Nat := [52, 53, 85, 96, 97, 52, 100, 53, 101, 52, 112, 53, 113, 96, 97, 100, 85, 101, 112, 85, 113, 85, 116]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [76025574012000, 40773287764020]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc9f54962
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cc000300030003000300030003000300030cc00cc0000000000cc00cc000000030000000300000003000000030000088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (20, 52), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (25, 57), (26, 30), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (36, 52), (37, 53), (38, 54), (39, 55), (41, 57), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 52), (49, 53), (49, 57), (50, 54), (51, 55), (51, 59), (56, 57), (56, 60), (58, 59), (58, 62)]
def r1sG : List Nat := [14, 15, 20, 21, 22, 22, 23, 23, 25, 26, 27, 27, 28, 28, 29, 29, 36, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58]
def r2sG : List Nat := [30, 31, 52, 53, 30, 54, 31, 55, 57, 30, 31, 59, 30, 60, 31, 61, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 52, 53, 57, 54, 55, 59, 57, 60, 59, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [56174333992500, 29786457584670, 56191444988985]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0000ffc00fffcf03f0ff03003cff0ffce32c0ef30dabacdca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffa9acffffffffff93f0ff53a6fcff6ffce32c5ef35dabacdca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (14, 30), (14, 78), (15, 31), (15, 79), (21, 85), (22, 30), (23, 31), (23, 87), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (29, 31), (29, 93), (66, 74), (67, 75), (69, 85), (70, 78), (71, 79), (71, 87), (72, 74), (73, 75), (76, 78), (77, 79), (77, 93), (81, 85), (82, 90), (83, 87), (83, 91), (84, 85), (86, 87), (86, 94), (88, 90), (89, 91), (89, 93), (92, 93), (92, 94)]
def r1sG : List Nat := [10, 11, 14, 14, 15, 15, 21, 22, 23, 23, 26, 26, 27, 27, 28, 29, 29, 66, 67, 69, 70, 71, 71, 72, 73, 76, 77, 77, 81, 82, 83, 83, 84, 86, 86, 88, 89, 89, 92, 92]
def r2sG : List Nat := [74, 75, 30, 78, 31, 79, 85, 30, 31, 87, 30, 90, 31, 91, 30, 31, 93, 74, 75, 85, 78, 79, 87, 74, 75, 78, 79, 93, 85, 90, 87, 91, 85, 87, 94, 90, 91, 93, 93, 94]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [78130141535818, 25354388720158, 84727311965770]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x81f27568
  | 5, 0 => 0xe43647d879bdb13a
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00cccccccc00000000ccccccccffff000000000000ffff0000f0f0f0f000000000f0f0f0f0f0f0000000000000f0f00000cc00cc0000000000cc00cc00aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3bc42d8885
  | 6, 0, 0 => 0x2f9886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80f81fc3f06e0763fbffff001ffc0c70e79c3fcc70001c3c00000003c3f30dd6db372fffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcafb7fdbf9ee7f6ffbffff849ffd4e75e79d7fce75849d7d49ca7b6fdbf73dd6db372ffffff2a6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (25, 57), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (72, 74), (72, 104), (73, 75), (73, 105), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 90), (88, 120), (89, 91), (89, 121)]
def r1sG : List Nat := [10, 11, 25, 26, 27, 27, 32, 33, 34, 35, 40, 41, 41, 42, 43, 43, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 64, 65, 66, 66, 67, 67, 72, 72, 73, 73, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89]
def r2sG : List Nat := [74, 75, 57, 90, 59, 91, 96, 97, 98, 99, 104, 57, 105, 106, 59, 107, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 96, 97, 74, 98, 75, 99, 74, 104, 75, 105, 112, 113, 90, 114, 91, 115, 90, 120, 91, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [91444605438560, 91376288620618, 56192454516793]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4ae66f72
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a00000a0a00000a0a00000a0a0000f0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x266a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff003ff003cccb320db6ad800003ffffc0f03c0f03f0fc3c0f338e33bcc8000d800d3ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff003ff483cccb325db6adaabaafffffd4f53d4f4bf0fd7c5f338e33bcc8005d920d3ffffeadb7eb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 52), (21, 53), (21, 85), (25, 57), (28, 60), (29, 61), (29, 93), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (56, 57), (56, 60), (56, 120), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (72, 104), (73, 105), (76, 108), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116), (88, 120), (89, 93), (89, 121), (92, 93), (92, 124)]
def r1sG : List Nat := [20, 21, 21, 25, 28, 29, 29, 32, 33, 36, 36, 37, 37, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 56, 56, 56, 64, 65, 68, 69, 69, 72, 73, 76, 77, 77, 80, 81, 81, 84, 84, 88, 89, 89, 92, 92]
def r2sG : List Nat := [52, 53, 85, 57, 60, 61, 93, 96, 97, 52, 100, 53, 101, 104, 57, 105, 60, 108, 61, 109, 52, 112, 53, 57, 113, 57, 60, 120, 96, 97, 100, 85, 101, 104, 105, 108, 93, 109, 112, 85, 113, 85, 116, 120, 93, 121, 93, 124]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [84856160990304, 101538265117781, 61698620088377, 54002122570036, 101349640724532, 84787707797589, 97981914439765, 98051105841209, 61698754294841, 48774140736864, 101280567091285, 41077559867744]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 5
  | 5 => 79
  | 6 => 168
  | 7 => 44
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9ba4896e4ac1014c6f6654c7c57ec9717c53a32
  | 5, 0 => 0xc5962462c1aaffc2ba1a1dc5b8a3cee0b7b20598b100bcfab00d5b8aa4ae2ad2a370e93fa2178d859c10ec659c006d329347889d90c38f648f7b13888a1a336488ca0d6786f951ef8542ae18803041867e91a7f7735d1c356e757f416cf4f06f6ce962886731d1ec6643ea4e62b0fd18623227d560a7bd485eca27f45d3a11225bef3c6a57394eda53e027d15391b5845084c25b4ec791454cc5b9184a633f6f468395a74537655a43d8d4f242f11d2d3d3de35d362a7d0933057ded2e70c5f52910dbfb23d8fc4a20f1d8af1ab7c04419a096da13b3bce912901b1610b38c7c103c8e750eb01f000bc63bec0bb2501608fda45006a1f8e303729441009c75d2
  | 5, 1 => 0xfc367617f0279013eccf1250eca8023deb8c0454ea556667e922e65de71b55dde6f2880fe4f48643e2e49bebd74b73fbd33a5132d15b8d66c7cf434e
  | 6, 0 => 0x5912801d57f7917056afb06e563e298056269fcc504edadc500a0f0c46e1023445c5aa0344bcb20b44015195430f58b53ed383c43cc3300e3beb15943b42634e37c1fbb437035b0b368c5d04358d6de434d54886345f24ad33057ded328aca9e2fc879b72f5721d82c07dfb32acebefe2a501cba28894ab4259014472516073021c645db21a93f2320a538bb2034d4b71f4173471b4021d01a3d0cf51938f3fb1835ab3a1818d50e17e08ad713e2428f11f60a4311d7dd6a114ba542102adfd10f008e8b0d7a9d330d42569e0c2a2c300b3484ef09dd871f06f0b1cb06a8ad420656eec805e6eda105c8944405c8751304b6b3e704958a0f00dccf2f00cc62f9
  | 6, 1 => 0xbdc46414bd84aafbbc330dddbbf9d0d5b71e4c67b5cae217b2eef805b1faa86db1657212ab927ca7a8e289bea5bd370ba4ff351da455e3d3a418ba4da38004c09ff5a5989e8a05c09d952cbd99aceac49770e71e96a7afdc959baac095737601954d414494ba4b7f9444cde9943aa4958cfd71ca8a75fa1f85f13fbb8542ae1883418e9481a30468812d86d27fe7a4397f70a6327e91a7f77e417bfd7df7bdbe7d9a8d127ae667d37831bc0d746d3b2273bf584e731587a76fd08d8f6f59a2026cd05d226c595f1b6bfe30206accefa6663b838f62b0fd186287a93f62680ffc61d9c66b61830021610c021a5f5ba7d05d5578105bb709db5b719aa559897e24
  | 6, 2 => 0xffb8a79eff3036b2feb938abfeaf2b45fe2a8b66fba80218fa0dd59ef8e34d32f4c8eef9f476c5d5f391662befff03b6ef645943eb97e42ee74e7170e637040ae3540ebbe29133f2e269e89ce15f7ebee04a872de01d00f7dc29082cdbd7da04dad52ea2d7d784a2d7ca5fdad68e7610d65d2a19d61221bdd56f3245d4e0f47ecf79ecdbcf75c9dbce189fc0c911c115c42c8fdac3c59946bff9652cbdfba902
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8feeaae7c2e15f7ebed61221bdd19c27b9ce189fc0cdd223a0c3e03a50bdf27411bcf88b7eb1faa86dab927ca7a916c3b2a3933c6a9b78a8688bf79fb68b6345508b1f343287b8ef6b82fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495588ceb150560ced4f5118b44eda1aad4962669d3979f2f7328aca9e2b929a81259014471a9e14f313fcf8380fb02c82
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080808080808080808080808080822220000222200002200000022000000888080808880808088808080888080822222222222222222200000022000000cccccccc00000000cccccccc000000030300000303000003030000030300000888000008880000088800000888000033333333333333330000000000000000
  | 0, 1 => 0x888888888888888888008800000000033330000333300003333000033330000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22202200222022002220220022202200cccccccc00000000cccc00000000000330033003300330033003300330033008888888888888888888888888888888b2300000323000003230000032300000
  | 0, 2 => 0xcc000000cc000000cc000000cc0000022002200220022002200220022002200c0c08080c0c08080c0c08080c0c080822220000222200002222000022220000cccc000000000000cccc0000000000033333333333300000000000000000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c11113333111133331111333311113333
  | 0, 3 => 0x88808880888088808880888088808883333333300000000333033300000000000000000cccccccc00000000cccccccc0000000000000003333333333333333888888888888888888008800880088022002200222222222200220022222222ccc00000ccc00000ccc00000ccc000003030303030303030303030303030303
  | 0, 4 => 0xcccc0000cccc000000000000000000033330000222200003333000022220000444444444444444444444444444444440330033003300330033003300330033888088808080808088808880808080800003333000033330000333300003333c0c0c0c0c0c0c0c0c0c00000c0c000022222200222222002200220022002200
  | 0, 5 => 0x888880808888808088888080888880803033333030333330303333303033333cccccccccccccccccc00cc00cc00cc032320000222200003232000022220000444c444c444c444c444c444c444c444d1111111111111111133113311331133cccccccccccccccc88008800880088022222222222222220000000000000000
  | 0, 6 => 0x888088808880888088008800880088022222222222222222220222022202220c0c0c0c080808080c0c0c0c0808080822222222222222222222000022220000cc00cc0000000000cc00cc00000000033333333333333333300000033000000c8c80000c8c80000c8c80000c8c800033330000333300003300000033000000
  | 0, 7 => 0xccc00000c0c00000ccc00000c0c000033330000333300003330000033300000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33330000333300003333000000000000cccccccc0000000000000000000000033303300333033003330330033303300cc00cc00cc00cc00cc000000cc0000000033333000333330003333300033333
  | 0, 8 => 0xcc00cc00cc00cf0303030303000003030303030300000ccccccccc0c0c0c0ccccccccc0c0c0c30303030000000003030303000000000cc00c000cc00c000cc00c000cc00c0022000000220000002200000022000000c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c33333333222222220000000000000000
  | 0, 9 => 0xcc00cc00cc00cc033333333303030300000000000000000cccccccccccc0000cccc0000cccc00033333333333333333330333033303330cc00cc00cccccccccc00cc00cccccccf3333333333333333300330000000000cccccccccccccccc888888888888888a2223333222233332222333322223333
  | 0, 10 => 0x88008800880088008800880088008b3333333222222222222222222222222ccc0ccc0ccc0ccc0cc00cc00cc00cc033333030333330303333303033333030cccccccccccccccccccccccc000000033303330330033003330333033003300ccccccccccccccccc0c0c0c0c0c0c0c30303030303030300000000000000000
  | 0, 11 => 0xc0c0c0c0c0c0c0c0c0c0c0c0000000030303000303030003030300030303000ccc0ccc000000000ccc0ccc0000000033333333333300003333333333330000cccc0000c0c00000cccc0000c0c000033333300333333003300330033003300888888888080808088888888808080830303333303033333030333330303333
  | 0, 12 => 0xcccc8888cccc8888cccc8888cccc888a2222222222222222222222200000000cc44cc44cc44cc44cc44cc44cc44cc473303330303030303330333030303030cc00cccccc00cccccc00cccccc00cccf3333333333333333333000033330000cccccccc88888888cccccccc8888888a2222222000000002222222200000000
  | 0, 13 => 0xcc00cc0000000000cc00cc000000022222200222222002222220022222200c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c80330000003300000033000000330000cccccccccc00cc00cc00cc00cc00cc033333333000000003300330000000000c8c8c8c888888888c8c8c8c88888888b3223322332233223300330033003300
  | 0, 14 => 0xcccccccccc00cc00cccccccccc00cc003000300030003000300030003000300000c000c000c000c000c000c000c000d1110000111100001111000011110000cc80cc80cc80cc80cc80cc80cc80cc822222222222200002222222222220000ccccccccc0c0c0c0c0c0c0c0c0c0c0c03030000030300000303000003030000
  | 0, 15 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3333300333333003333330033333300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x620380406083004060828040608200406080804
  | 5, 0, 0 => 0x1c7868900a3869a3a01418e0430029c063869b5063869a00a2c50d28014199126002832e08a0050608a1600a0c5152801498a1a24928322084805062811000a0c70d1e01418e1a30028b14084805
  | 5, 0, 1 => 0x6386a950a2c50d129d418e1a1802834c34b005063811b00a0cb824a0141822890029c0664689506386a300a0c69b4401418a425002831c3500051c34d9d00a0c70d0a01418e1a6c02831c7cc005
  | 5, 0, 2 => 0x1c34f9d00a0c70d0201418a0450028332084805063869f00a0d6822801418a5834029c06281145323449d00a0cc8d02014e031c34fa833234480506386ab00a0c70d540141991a7c028310344805
  | 5, 0, 3 => 0x6e410900a0c6897001418e1adc02831c35b0050639a9600a0c502680141b30450028364084805062988700a0d8021201418e047c028314097805066469400a0c69f440145022874028314517005
  | 5, 0, 4 => 0xe18212014182290802831d043805063869680a0c70d08014b82127402837e34480506f868900a0de822801419712b802831c6cc005782868976a0dd02280141991a94029c065c1095
  | 6, 0, 0 => 0x63a58d1201818e94344806380c73d1a25818e66084806063850d5e01818e14d44806062988d1201818a1a511006063850d92a1818e1436400606f4c8d1201818e1a26380606385461201a28e1510480606cc689440181bc14344806
  | 6, 0, 1 => 0x380c74f1a25818e7a34f806063968d4a01818e1435a006063998d2801818e14344ce6380c70a1a95874b1a24e806073450d1201818a1b211006063a60d1201818e6434480606385022801818e74344806063980d1201818e1a24d806
  | 6, 0, 2 => 0x6f468944018e031c5c6896380c70d1259818e1a583806063aa8d120181d414084806000c70d3601418e143528061cf46893a01818e74084806a63850d12ed818ea4344806065c6821201818e143449260639e8d1201818e15444d06
  | 6, 0, 3 => 0x1c344963a01818ab0251006076c50d1201818eb43448060639e8d2801818e8234480606385024a01818e1436c80606385581201818a1a9510060638689ae01818e7a084806063850d1301870a1a94e806063850dac01818e12612006
  | 6, 0, 4 => 0x638b821201818e0424b006063ae8d1201818e14544806b84c50d1201800332344805063968d3601818a0424a0060639689300181971a25100606344964401818e1a521006063998d4a01818e1a24f806380c70a126187171a24e806
  | 6, 0, 5 => 0x63b18d120181931408480607885021201818e2e34a00606386942c0180031c34f805c23850dc001870a1260e806063855f1201818e22344806063850d2001818e1434d806063850930018e031c344a461c2c50d1201818e15784806
  | 6, 0, 6 => 0x6385211201818e6624c00606344a444018e031cb46896063b40d120181e71434a0061c344a43a0181e31a251006063850dcc0181931434a006078850d2801818e7a352806063b28d1201818ec83448060628498440180031408a005
  | 6, 0, 7 => 0x380c50d1289818e1a5928061cb46893a01818e1a512006063856d0e018e0e143449d60638689d801818e5a344806063b58d12018e031c2868960638109480181a614344806063b50d1201818e1450c006066450d1201818e15a46806
  | 6, 0, 8 => 0x6385711201818e14278006078850d129d818e1a277806380c7331a25818a1a2510060639e893001818e1a25480606396821201818a1a08a0061c286893a018e031c28109606b46894401818e14377006063850d3e01818e2e352806
  | 6, 0, 9 => 0x638689ea01818e1434a00606281094401818e1437a0060638c8d1201870a0424e806063869600a1818e14257006063b98d1201818e5a34a00606385253001818e1408480614344a23a0180032e084805380c70a1a51818e14379006
  | 6, 0, 10 => 0x638498ec01818e2e24c00606384963001870a1a50e806c20c70d2c01818eca35280606386a5480187331a24e806
  | 7, 0, 0 => 0x63850d1201db831cf450d1201c18e14344a200e0c70a1b104807a60c70a1a2403e1063850d1201c0031c5c68900c0018e1a24b006063850d12013b831c2868900a1c0031c286a500c0c70a1a084807000c73d1a2403031c2b68d1201fb831c2868900e0c70a1a252807
  | 7, 0, 1 => 0xc70a1a2403031c286893001ce031c2868900e0018e5a344806007018e14344b031c2a88d1201c1d41c2868900e0c70a1a240507063850d1380038006386894801818e143449d00e0c70a1a243807b80c70a1a2403831c286c91201c0031c2849800d1418e14344807
  | 7, 0, 2 => 0x63bc8a1a240380063850d2801818e5a2868900e0f38e14344807063898a1a240383c43850d1201c0031ccc68900c0018e14084806000c50d128803031c286892801c00e143449d00c0fc0e14344807
  | 8, 0, 0 => 0x18e14344806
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
  | 0, 0 => 0x31800c18663180000000683031800c186e31b5a000006800000fffff80c6000000007730000000006efffff0000000
  | 0, 1 => 0x31b5a00cc000ffc00ff0007fc639c00f1e773034000cc06e00000ff00000f83e0e0fe07831b5a1ccd96ef6000000007f
  | 0, 2 => 0xf8000e0000783034000cc068c631800c1877318001c0006e00000ff00000ffc000000000fe39ce0f1e7fce7ffe3fff91
  | 0, 3 => 0x3035800cd86e00000e0ffe00fffff000007f00000fffffff31b5a00cc06831b5a00cc06efe000e00007f39c63ff0e188
  | 0, 4 => 0xffc00000000031800ff0006ece4a5e33269107c1f1f01f870031800cd866003ff00fff80c639c000007731b4000cc068
  | 0, 5 => 0x31b181cc186e39ffffffff88fffffe0fe078318001c0006ecfca7ff32791ce4a5ff33f97fffff00cc06831b5a0000000
  | 0, 6 => 0x3035800cc06831b5a00cd86e0031800f1e6631b5a1c0006e00000e0fe000fffffe000078f78001c0007fffc00e000078
  | 0, 7 => 0xc6000e000077ffc00e00007ffe3fce0ffe7fffc00ff00000000000000000fe3e0e0fe07ff83e0e00007801fff1ffff80
  | 0, 8 => 0x1f01f87c600000f1e77c639cffffff70000000f1e00f8380e0f0078300000000068f63dc00fde7f31b5a0000000
  | 0, 9 => 0xe0fe078c639c0000000ffc00ff0007ffffffe0ffe7ffffffe0fe07ffffffe0fe000fffff1ccd96e31bff1cfffee
  | 0, 10 => 0x181a1c0190631b5a1ccd96efe3fce0fe078fff9cfff1e7fffffffffff80f83e0e0ffe78fffff00f1e77c639c0000000
  | 0, 11 => 0xc639c00f1e00c638000f007700000e0ffe00ffc00fffffffc6000ff00077fffe0e0fe078003181ccd966c63ff00ffff7
  | 0, 12 => 0xfff5affcd97f31b5a1ccd900fe7e5e3fe6f9c639ce0ffe77f83ffe0ffff8fffffff0007f31b5afffffee000001ccd900
  | 0, 13 => 0x1f01f8031b401ccc06ef7bde1cfdf7f07c001f00007f83e0e0fe07800000e0fe00031b5a1cfdf6ef9bfae0fe078
  | 0, 14 => 0xf83e0ffffff838060e00e00801c031f00180ce400e300011f83f8e0ff87e318001ccd96ec639c00f1e7739c00ff00008
  | 0, 15 => 0xf9bfafcff97efffe0fffe07f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x52b1804c186673908384406c72b182cc586e73b5a38cd16cad6f7fffffbbd69084550a77729082c4486efffff92ab5c4
  | 0, 1 => 0x73b5a38cd16cffd08ff54a7fd6b9c45f1e7772b482ccc86ead6f7fffffbbf83e0e8fe07873b5a3ccd96ef69086d54a7f
  | 0, 2 => 0xf8100e8540787034028cc068d6b1845d1a77739083c4486ead400ff54a3bfffff92ab5c4feb9cedf5e7f8c6f7c3bb791
  | 0, 3 => 0x72b582ccd86ead6f7fffffbb529080000044000006d54a3b73b5a38cd16c72b4828cc06cfe908ed54a7f29463ba0e188
  | 0, 4 => 0xffd089200044ffd08ff54a7f8c4a5c33269107c1f1701f8772b582ccd86e002f700ab580d6b9c45f1e7773b4838cc06c
  | 0, 5 => 0x73b183cc586e296f7baaf588ffffffaff5fcf79087d54a7f8d4a7d3327918c4a5c732e93fffffbaef5ec73b5a1089144
  | 0, 6 => 0x72b5828cd06c73b5a3ccd96ed6b9c45f1e7773b5a3ccd96ea82e0e8fe038ffffffaff5fcf79087d54a7fffd08fa5407c
  | 0, 7 => 0xfe908ed54a7fffd08ff54a7ffebfcedffe7fffd08ff54a7fad6f792ab580febe8edfea7ff83e0e8fe078016f712ab580
  | 0, 8 => 0x500a03d6b9c45f1e77ffffffffffff8429445f1e33f8380e8f4078701002844068f6bdc6dfde7ffffff92ab5c4
  | 0, 9 => 0x6854038fffff92ab5c4fffffffffffffffffffffffffabe8e8fe07cffffffaff5fcfffffbeefdee73bff3cefdee
  | 0, 10 => 0x381a1401906fffffbeefdeefebfce8ff47cfff9cfff5e7ffffffffffffffc3f4edffe7bfffffd7fbff7d6b9c00a1444
  | 0, 11 => 0xd6b9c45f1e77d6b8845f0a77ac2f4edffe3bffffffffffffffd08ff54a7ffffe8fafe07c73b5a3ccd96ed6bff45fbff7
  | 0, 12 => 0xfff5affddb7f73b5a3ccd96efc7e5ebfe6f9febfcedffe7ff83f7e8ff5f8ffffffffffffffffffffffff212523ccd92a
  | 0, 13 => 0x54171701f8373b483ccc86ef7bde7dfdf7f07c081700a07fd7f7faff5f8ad6f7faff5b8f7bde7dfdf7ffbbfaf8ff17c
  | 0, 14 => 0xfd7f7ffffffb28060a80e0080140312001808c400c310211fabf8ecff87e73b5a3ccd96efffffd7fbff729400ba04008
  | 0, 15 => 0xfbbfafcff97efffe8fffea7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 122 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 122 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 122 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 122 then wireAt i else 0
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
  | 5 => 6
  | 6 => 30
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe01d00f7bf91048e6e99d7ee6e17243b41f48a3801197b29
  | 6, 0 => 0xeeaae7c2cc8fa5d9c3e03a50b128a1f5b0cf86c6acd961b8abdaa921ab6436288b63455081c111387bdc3fca718daef0704d92e66b6a8dd45862bbd24fd989a04f5118b44eda1aad4cb773214c99fa3e3fe498da3a140384397ce6d234ca3c1f3178ef1d2ec51c4b2642c15622abcf352253daa82184be2c
  | 7, 0 => 0xcccb028590b8d5e99041d7e2459f7b623012a4f719fc30e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x3ffffffe
  | 7, 0 => 0x3f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 79 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 79 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 168 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (14, 30), (14, 78), (15, 31), (15, 79), (20, 52), (21, 53), (21, 85), (22, 30), (22, 54), (23, 31), (23, 55), (23, 87), (25, 57), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 100), (69, 85), (69, 101), (70, 78), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 104), (73, 75), (73, 105), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 120), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (92, 124)]
def r1sG : List Nat := [10, 11, 14, 14, 15, 15, 20, 21, 21, 22, 22, 23, 23, 23, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 64, 65, 66, 66, 67, 67, 68, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 86, 86, 86, 88, 88, 89, 89, 89, 92, 92, 92]
def r2sG : List Nat := [74, 75, 30, 78, 31, 79, 52, 53, 85, 30, 54, 31, 55, 87, 57, 30, 90, 31, 59, 91, 30, 60, 31, 61, 93, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 57, 105, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 96, 97, 74, 98, 75, 99, 100, 85, 101, 78, 102, 79, 87, 103, 74, 104, 75, 105, 78, 108, 79, 93, 109, 112, 85, 113, 90, 114, 87, 91, 115, 85, 116, 87, 94, 118, 90, 120, 91, 93, 121, 93, 94, 124]
def mpG : Nat := 0x7fffffffffffffffffffffffffff
def pool6G : List Nat := [32003300084254, 42151200503136, 63871318045726, 63889053409337, 32088998103582, 78268048433226, 94807563122996, 56191444988985, 91358704323157, 94755956413770, 94756765262132, 84856125737568, 78267681159521, 56175275368500, 101353096165728, 78315293073482, 56200103796276, 76025607698016, 48774040205152, 101357421811018, 78164968890453, 94761060223518]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 16
  | 6 => 236
  | 7 => 921
  | 8 => 630
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xee24d8d3e8d567deda20cbe3d99fce2ad791cb12bd2c3fb3b655c4b6a1f66cfe8b6e72c871bad67f7164f6ea603310724b688f1327ed6f7c06c11084041529cc
  | 6, 0 => 0x466ceeea445b43ab436ce6d0406b18f5403d35b23ef7dcb63ed88b2f3c67b2cf3c4a03b63c37a09a399e1cfe3701c371363df180363b5b3e3639497b35ea11a835e811eb33a8e564329064e7323b0058316f7ddb314039d230d6b87e307e2b26302b01d43018b76c2f8e83012f50edde2df2a1a02da74bb62c0753bf2b851b7d299c2dc12887f82d24b62b7323b2a373222e24bc205d063b201e95451f94a1201dc119841c75653e17f6bf5a17bbe1921755f95e1699ffe4156ed7311346b5fc12be29e411545e8b10fc3e4410e4ee351076ae1b0febaa140fa9bf150ddb00dc0d1abe440d030b8f0983afc0086ee13108189f2c0543afe60473cc2e01c00d5f
  | 6, 1 => 0x8ae9f9b5891bd43d890e09fe88bd2a12885af8e488443ee387de4a1d86528ee885e7f97684e8e3e6840586cc82ec0951820d69f281af5ab4814ec4ac812722767ad8dfb7796e947f78d09c4576d2df95763f2d3075ec349f7590461673fe5ce47341870570a76c1570840edb6df56d856935a6c26884aaed66f960bd6656fdac644aa75963a2d1296348bf1e630861a462b8b99a5f13c3a15edf06845ecf53825e38c1ca5e0cd01e5d7662ae5c8b90e75c56cfc9591270ca590af4f358caae2a56d0729256c03b5c54ea9d7252bf9ad051d2bae45164a3b94ff18dc94f5865c34e8cb96a4e36fd8f4a219f0049ae2e9e49919deb48801fd647b0c79446cfca8a
  | 6, 2 => 0xd495482fd450a112d3bb28a1d2690e5cd12d4ba0cec4ab29ccb97054ca5f6e02ca4c3b86ca29011bc8de7b12c7bbb8a6c53dcc31c4cb98d0c3036550c2f10234c276134ec26d1cbcc0bd3067c0aa297bc0577e98bf6d1c39be90ea36bd75e452bb48a983b96108cfb78a3e56b725ab2bb6b954c3b4de579eb12a4c48adb63f87ac28bbc9a999baf8a92e83dda6edea1ca66728e8a63d4067a406c572a1c2ac9aa16e193fa1267f1e9fc4467d9f1986db9ea3e6e49e49d7c39e22e92b9b6b60c99aa0f1cd99a7d87c9832420a966320af95bc03a4953aae5e93d41fde93a5e6349320aeed928e005d928d4486911bc24f8f342f998cf978fa8cdb9e198b72df23
  | 6, 3 => 0xff64cebfff1ddbb8fed3f6a6feb45bfefe0a2758fcfe4c87fcf506d3fcc56e09fa451e10fa1e4ffdf76abe24f47bce37f3114266f30b4596f175f775f1699a26f0eb1e4aef8673c7ee09ac9bed8cf50cec708a7deb90139de704dad0e6925befe66d0c9de42fc448e34db345e1df5beee1d519ffe1014a07e0ea9bdae0d73d9adf4548b4dd4b495edd388ccbda10618ad99e4a44d8c9006ad8b69d4ed7820510d77f6030d61d19b2d50b66dbd4ce861e
  | 7, 0 => 0x12d43c9012ba189012344f2211b08d6d10ffcc9c10e7060f0fdcf1730fd0eae90fa57d720f9881540e977a600e6fa2b50e150fb00d1cb5990d16d6460cfefdb80ced781e0cd582ae0cb1462a0c33e2950bda75390aef4fad0aa1d79e0a91bd830a577950094af262091783d608ff05a508de5eac08b4d95c089a90f10894db8b0891d3ec07f001d10789692e074f518406e6a5af06477c6805b0d54a05a15f600534315804efe59204c274a2049854cd042d1db203d7999b034829b803121f5603037fac02f1115b02d6b59702af43b6029be8b60220a75201faaac1016eee090135b61101314bf400fe0bba00e74c5700babb9b009d9877002bd69100173993
  | 7, 1 => 0x26c7c58d26b56271268b5817261f058325d7aa5325a9658c255e07d7254d36b0241bded523daaaca2398168023622185233bb589232ad979231a64bb231151c22303c0fb228d49a221f97daf21833ea1214d3cad20a2b740208cfc25205b4efb2014f6c61fca32a51faac7411efb0e661ebb6f221def9c091d4dc92b1cb7cc3f1caf01861c402d061c1b4f211bf5e1041bc856901b56186d1b11a84e1ae00c811aa030a61a48036e198f840b194dd8bf194a41271935201219011df918d7ba7018bdad3f1874ded017c28e8f1775f570175e0d31166030cc158ea45c1513d52b13db80c413cca60e1381e76c137d159a133bab9e130fd46b130cb9c813029028
  | 7, 2 => 0x36b1274836ae23583652973f363e06d335f51fdb35d2ac5934ceb49e34c0a980349c32e3347febe23403afd533b5372333a2557d33153461328181fc327e91ab327dfa05322e896b320abe71311bb38730d7436830c18748306723463020404e300a00b02f81dc8a2f4f3ae72f2bfe132f1cdf502eb9c2762e2d98992e2afef12e06bcc32e018f942dcef4e22db8c1c32cf1b2a32cc663a72cbc75032c76e7bc2c6000622c46766c2bf82b272bc41b672bb7946e2b895bc02b87e9732b18875c2ae907422a9d141729e3487529a0a3a429777cd02970dfbe28c82b4228727a4428453d97279c0d672799171d2792ed33278b7ca5274327e327085b0226cf67d3
  | 7, 3 => 0x483e998a47f4248547deb861470492d1466de1674603dc3045f6b3fe44c5664a4434ab2043e9dcbf43e4ef95439b6892436c9d5f434e2aa442cc3683428bfec1425cbab8424d1e514234e402422a4e42421dfd1941ee1c4e41d84d5a41c9edef4184ed8141353852406ff8b6406732c94062af31403d35b23f61959f3f4290713f2e5e1d3f0ca2f23efccb483ef08c283ea0d5ee3e9706b43df88bb43df1af803de04a3d3dbcd7213da1925e3d79f0be3d6d90453d53b7463d2e78ee3cc63f523ba5cbe53b8dcaae3af7f12a3a6f4fa03a64419f3a13611739cae2fd395d73d23926d0fb391876fc390d6cb5390a1faa390150a338662754371bbcba36e9b4de
  | 7, 4 => 0x5a42c9925a3f1ea559b50b9857efe95c57ec4b7057c407de57896fd0578360915780e503577b60b057105f8756ab2ee3563011c755e5f96d556ef3b3549a855053f4d42853b74a9a539ffbf05342b96e533f520a530a146a52f646eb528bda6c5249aa2d52374711520bfec0517d032a50145d9c4fee32ef4fe2b4ad4fd735c54f9dc3754f6d14b64f52bb704f2f8ef04ee0a3f94e8a9fb74e6690584e04f6154ddd520a4d9eef3e4d974eeb4d9065bf4d51dbb64d4045134cdeec904cbfb1264c4c2cf64bf7bf074be9b81f4b526d134b4d97c54afb74aa4af7ca634aa28d594a80849f49dd75b749680422496638ed48fb6fdc48eba98648d1af4748471d16
  | 7, 5 => 0x6e93a4626e6c0d696e3170506e3149cd6e295eb96e13b0096ddf322d6db19ede6d97da976d61a6ed6cf2899a6cd6c8606cc0946c6ca1e6526c11d7556b7f01cc6b71051d6b12ba756ac05b686a5d6d8d69e78fee6931d896691ce45e690c891668f20d4768da98a768d99ab16889e07368493ead6819581967daed8f67d199da675cdf696747949567429e44670364cb66c92d0465f834e665cc0cbf65a1aa9e6546d6d464e4a61b64b2fce36491f54963f6989a6317390162ccf2c462750143624f41de610e0eaf5fc444005f57bf115ef794da5e542e935e2af37d5e211ece5e0501665db06e0b5d448e255bd404c65b5bdba75b2b97465ae63bb05a9addfb
  | 7, 6 => 0x800163fe7f7740317ed72b9e7ebd748f7eaf71887e8e2aa37e1a41d17e0913087dd0fff87d0aeaf37cd4847c7c58bdbc7bf5e21c7b3c80897b3c6fc47b2df68d7b2246947b1d2f1a7b1569587b0c71ee7ad33f027ab94d377a4ecad679bc33b4799058d57929fe9e7911f3f07907e91678bfb3597884e67878804a33778dfa27769aab27768628ac7671f94a7635c756761e3c1675eb62dc75ad67497567283f74ffc07c7480cfe8744e17f473ec8ea5737609257372886073364a8e7321822a7318b35072d14ab672395a88722f1a60722188bb71f0a60171865e39713c407e70abd6ca705a60a26f776f6e6f6c7b246f5a18086f25e08c6efde4a66e997a44
  | 7, 7 => 0x95ee74c195c5ea9c949cb6d394750ca2945846b494520a2793ff3e45936090b092cbdb9a929e47d19248a43491a06b6c916babf39110daea90fd3acd90faa97290e9361a90d4fcc89098da1c90892e688f212ce38f1e1dd48eea1bbb8ee289038ebddac68eac1c1c8e8f31768e441ff08e1477308da15e9c8d6196138c492e8e8c3ed3a78bbf66068b333b408ac96ee18a6c67b389f3052f89a81592894eb3d189085e8f884a06e7882df267880d14e087ef607b87e6404787741d35875cc5a7875bae16868e90528653a9c88597b3f085325e86848f9194847892e483fe0d728395fa1283276b4f831405378303c5de81ab1ba08146080f8039c57b80174aec
  | 7, 8 => 0xa2d128c4a2c6791ca2af6169a2836283a22520e9a1ce645fa0a7deefa08d7b9ca05e6b1ca01590729ffe549f9f59dd809ee8402f9ed2da6d9ec525f09e937c8b9e7a98829e5b78069e2165459e176ecb9d693aad9d6834e89d39b84f9d29943f9d1992669ce38a169cbc98229c8253ef9c7455d99c5f68719c5450049c542b6c9c00885b9bfcf2f59b7673659b196dfa9a552cae9a3f7dfe99f3d26399eba47299d39a8b99c3a88c998e81dc998d9e2a9969f8b99918633098c4220c98a8cb259886f9ef9856b9959841accc983e43a2979656a2975b89c197363a6f97332a1497047a5c96ec295d96c8486896845e39963086bf962e593b9620472195fee267
  | 7, 9 => 0xb2f71c90b2df2d80b2de4f3db2b0923cb27856c8b203ce36b1fa7147b1c24a7fb1bad7c1b13acbfab135f105b03607c1b02dfc91b00c6a1bafc067caafbc9d27af9c5338af7b352aaf750a15af533944af2f93d3af18598aae5f5c4cadc1bc9cadc0bf04adbe34a5acabc3d2ac9d4b7eac5bd2c7ac52b293ac124d99abbbaa1bab7527d1aafa63baaae040eaaac9d32daa9420a4aa7ec95ea9f31830a9e134e3a999d69aa98b533fa961a49ea9479204a93de178a92d2baba92d13a9a8b2df49a833ebf6a8069e47a7a34756a7732e94a72c1fdaa71f7285a6d67604a6572f44a613cea2a5e7331fa5d11986a56db6dba544fc09a3f43a8ba3a68649a2d4b0bb
  | 7, 10 => 0xc1fd2207c1ef4465c1e76144c1dcdf04c1ae1c07c18604b2c1816788c1609695c148890ac03691f8c000232dbff10ca5bfdc2143bf6b2baebf4c849dbf46046bbea16afebe8be309be4758f3be3080c9be1f067cbdcc3961bced9093bc405162bc21c0afbbe24509bb70eca8bb5dcec1bb427227baae640cba4cdd92ba2102eeb9cded57b9b84eddb94cd0e8b9375b9fb9012b50b8e1ccfeb8d73c9cb8d0c4b4b8c18decb8adcae5b89a4bd5b874fc83b845b87ab75f0935b71e3614b6c11026b6a0808bb678c9cab60cddb8b5f18713b5f12616b5d0ae22b57b861fb56e394bb530286ab50f4362b458f66fb4098ec8b3dd09e5b3c947ffb32dd002b3121ee2
  | 7, 11 => 0xd6d0b800d600ba5dd5f4d95dd5e11923d57f5945d54e76d7d52a6721d4f9c91cd4d97a80d4a27a0dd4a25d6ad46da0e1d42cda16d3984e2ad29feb48d275bea4d21ab375d1b12bfdd126340dd0f8e240cfdc693acf007eb0cefcf6b9ceb9b6ddce16b383cdd54932cdb1a3c1cd726d92cd274301cd184e09ccf611f9ccf1fc32cccb1e18ccb985a7cc88d239cc731093cc709eafcbc0b069cb80df74cb64243acac3a190c945605bc91bed65c8f6e72fc8de7b12c89e641ec861f688c81f2730c81d73e1c812f895c77b0414c66834e2c639282cc6380503c61fa058c616139fc5fd5b5ec5c6048cc537b917c506b13dc45af3f8c3eaac78c38757b6c27469e5
  | 7, 12 => 0xe835be74e83190e8e7d97a98e7c77049e7962871e776c717e734feb3e6c04563e6b13fbde5eb0704e5dd8716e5d3c32de575d4bfe4e0213ce4d3fea7e4a1b046e485ba91e4721336e43dce63e41a6e12e35992b9e2ecde1be2989782e270f368e2443485e243d4c0e238abade20e9720e20967a4e1db0a1ce13de105e123dac1e0f8803fe0e1e53edfcc4edcdf565032df0f2d53de50faa1dd749ccbdd455094dd34b1b8dc9f5b07dc4e494fdbbbd8b2db8b9fa6db126aabdaeafa2fda655b93da208f12da10618ad9ec8cf9d9c529f5d969bdaed9653f2fd95125ffd944bbf7d9310d54d88265d2d86c86d8d8456cc3d7c9d0fdd74b9fccd72631afd6f70c71
  | 7, 13 => 0xf874c9fbf86e9ce7f8333437f7fd7f57f7f60feef7db01daf7aedcd5f798f85cf798801bf7361cbcf6f0d14df6be1b59f5a8419df5603df3f5261e7ef4ba3161f4a67251f48dc47df419dd68f4119e02f3ff4328f3e928d1f3a3e26ef3704b79f33ec79ef2fa4a83f2f19ae5f264f621f22a66b7f19ff405f0cbc6f1f0af8180efeb3a30efc171bdefc10a88eed6e28beed4678eeed2b9b3eeb9d944ee936416ee5c41c7ee1f48c2edee4617edb1d2a7ed828e9eed7f06a7ed3d216ced30e0a1ed003f12ecdbbd2aec5b0c38ec3446d8ec1a5c24ebcdba36eba62559eb5b6847eb502601ea5c4ebeea42f387ea2a57a9ea27aeb4e99abfefe95de944e9061e23
  | 7, 14 => 0xffd52eb8ff3a73d5fed634b2fecbb93dfde618fefdd85e3dfdcf3e09fd9c6aa0fd8d0b63fd44abd8fc5978d2fb9fd784fb762a92fb3a3182fb0291e7fa7ade33fa6d2ca9fa2780ecfa1d9856f9494da8f93ef24ef9335969f8b10098f8aa079bf87c35dc
  | 8, 0 => 0x1d29cf891cca14431cb620801bfa5e071ab0bdc01a69146e1a017ca419cec22119adf713191da05118d249fc182316f117beeb92168f19c116410bfc15ecdf7b155b231b14e4c63813e066d313e03d4013d5d67113b9b29913b0aa691398ef50137f559c1344524f13172ba7127e084311afeca810cf47f7105fae6e100ddd370fc3b1df0f5790440f0eb80d0e0eabe20cf90b1c0c773f860c61d3620c3965cf0b0609310ab35a530a7b81a90a6e173a0a1fa6d60a1983df08f35af207c4f17b074f51840703f3cf069910f804c0635403c5ab72039fa6b50373a729030b9f2e01dbcf0801701e9d012c952500e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x379bce5137839df3375cae673758d8c136a4a3bc36703f89360b263135758c3a351f28e73517af45346eef69342fa72933fa8a6f33dd33093380ffa732f7a62632624d2e326090e2321af59831e4c1ee31cf51d531cd2cc230f8a76830e2f8b830dfb2f830672346304d10ac2fa0f73f2ee480802dbc729b2d8fa4172d5db3a82d194d4a2c54b4db2c05ae5b2b7606152b18875c2adb030f2a709c152a23fcd82a134ad929c14690299e18fb298a64c9292cd5a028e43b1e28d3e307281f5435273c54d626e769e8263c19f42629e4ba2603f20d254a64ef24582c842406283b239cfdf322643afd211ed87820d44a1520413c611f62a8161f598dcd1d6b1424
  | 8, 2 => 0x5297923151b693ab5146eedb50a5f51e5024b8534fd860234fb656414f3dc68f4f23b3f54f18773d4ef8d9b44ea4dd984e0283ef4c976bcf4beff0934b8bd0864b7de2204ad6c4c94a80849f49d14abc4982a83a4979bcf248ecdfec48c49ed04881287347aa86504747e7a8466ebc01462e36a1460f732745f6b3fe45d30e8d454ab35b451c491b451b37f944cc331244bce07c431145a44273a13c41bedf3841579f7d4129e34b40c7e70740bb7374404f1c0b3fa2db913f6bf1183f565a033f3c68383ef803273ea9d6383e70b6583d79f0be3d0801793ceb48163bef7fd43b6409d339d18c613969f3d6394fb8b4392c4c5d38b59803386f3fd638334b8d
  | 8, 3 => 0x67c38335670c27f966d67f9366a83bea66a00faf6673a3f36633c4bb65a3f96a65a071736589e6d0648b31c76341849a62fdb38362ec7d2c6256236e61acaf4061437d3a60e2837260800df65fe8db155faa0f485f9c88fb5f09e6af5f0070025ed814615ec4e5225e46c38d5e10b92b5df356535d9313835d2be6265d220a4f5ccd19515cc31b125c99a7b05c6d87de5c2fe5c95b9c324c5b9300ff5b104e755abc8ed05aa362225a718fc25a659f515a2ad2705a10bfd658afec9557f54dac5709eed656dcfc7455eec6f455b5695755802c59555817c9551c322b551bf51d548865cf547a381d546fb41b53af9a6d53a138d5536d36bc53064a7252f4ce40
  | 8, 4 => 0x7e1a41d17df89e587dbe67387cc8d37b7c6652a27be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0689127b0410d47aa961167a72d59579eed83c79eac4a479e8677d79925e63799058d5796de2c778dc2667781bbe887761408c7703944876ccd57276c6f0657610422375ae762f75a33844748f851c7433b9e773f2d57473d6544573ce2ab673c806ee733d97b772b08f16722f1a60712eded37124643070c409cc709007b36ffad12e6ff842d26fe72bac6efb5b9c6e9f6f316def1a866ddf391b6dc9ac696d7021b16d097f346c7230226c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6a971b2969a020e9698745fb68cac957
  | 8, 5 => 0x9a1ae87b99ef25fd99eba47299d191d89980045f98c4220c98a02c33980b9786971b78fa96d0746a969dce7695a94f0e956f33f79430861d93ef512a9258643392251e76916cbbed913ca0a89132947790f3b9b090bb5efa9016997d8f7e85b78e6174548d7d2b808d6196138d217f1f8cf5db518cbc55858bfe1f158bd5dd3d8b313f378abc432d8a80765f8a59084f8a2e6d01891d8b73890870db89002969887fc317878f7c00873abcfc873a781285f394f3855fe1768552cf17848e733984833e2e847427a684554d6184515c628379858d80ffc97880bf2f298065600a800163fe7fc58d287f3218677ee8f9c37edfe1557ed6088b7e29b6107e29734e
  | 8, 6 => 0xb3294770b2eae545b2c3d893b2840b19b2716118b1c03c6db1b07a29b12b8a76b0ba412eafe6373aaf7b352aaf18598aae9e95c5adeac070adb40031ad3efc7bad2b887fac03c689aba938e9aba72f48aa57ed2ba9167427a8fc6209a854886da850758ba7d6ccb2a7a34756a7325707a6c36e48a69ea38aa641cd3da6132c8fa5b90342a5131d6fa4dddfcfa46d1040a2dc573ea22ad984a1b7ccb9a1227608a08a9f8fa0580e3aa01ea3699fdffdca9f7083209ee876949eb37de09e937c8b9e3da5289db428559d7dd3be9d5b548d9cc887c49cc2dcc39c8387569c702a6a9c5450049b53d3019b3bcf879af4a6149ac5a49b9a6434249a412a469a24df75
  | 8, 7 => 0xcf2bfc21cd75390eccf611f9cb64243acb56f0a8cb0bf4d2caa8a944ca58b1ddca247a61c95ae30ec8ddcc02c8056c20c7bf2e41c78ef939c77abe22c749d4ecc6961c3bc5c05a0ac5b466f5c5abd254c520b378c4c3a943c404d970c401c7bcc397ce49c2838668c25b793ec24a4dcbc1c961a3c1c7c6d9c1a17268c174ce48c0b1d38bc05ae385c01f313fbf6ba5fcbf203be4beaa9bedbea0b357be9151c1be46a967be3cff8dbd29a123bceb6dddbc61b383bbe65413baf6b536ba7e2584ba6412eab9a9397fb91fb8a3b917cd8fb8c5c946b8a6039ab89cf869b7f3667ab7304f88b6e81122b6b87180b6ad522db68da774b54ee1f2b5416367b36f1e86
  | 8, 8 => 0xe98519f3e955a311e92f5526e815afe5e7b46f4be7ab06f8e7a23e5ee646e807e6351d4ae60659a2e5d309aae5b9d19ce5b3348ae5439b84e4f1973be4ee52bee48b24f7e42de242e3db6be9e2b31bb3e28d7487e152439de145aa89e052c65fe04b7191dff6d8e6df7e4a35df752a01df632782df333469deea97d0ded08536de979f3fddcd5c28dd836026dcdb46dbdb9cc1d4db1f1e4fda40aaa2da3e4308da3bba91d92f797bd8bf007fd8a058a1d86244efd7575791d70629ebd6d9413cd64c5e49d5d1d8d7d56a2110d4289873d4029aa7d3261dd9d303e22ad2ef6187d170931fd134612bd0cad57cd0a58c92cfa4cb5dcf7e006acf539ec1cf3c511c
  | 8, 9 => 0xff958801fea82cddfe751494fe1aa226fe02d276fde618fefd23babefc959272fc53be82fbb7c077fba678c4fb8c9ad2fb7f6cb6fb357003faea3f8cf886cad6f7705476f6b1a46cf5fca222f5d284e5f589f083f52ca743f4d53b27f4ae1d67f4a87c20f43ab31cf3f7ad9df3a764faf2d80fa1f2a17b2cf284aa95f27bd459f2721ab8f1714c2bf16dda4df110d2ecf0fd7c3cf0fa02bdf0ed0e96f08bbb4aef56e089ee9ef714ee936416ee573222ee40ed3becdca221ec02065ceb9773f1eb6e52dfeb387d72ea5ac554ea52f08fea1cb7a9e9c11186
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c2f82f95b777c4cfac905a35abfe9dd5aa83b7faa31aba40a11191f49222e770904481bd823aeeab7be7163e7b9511f56aa615616992b6f75c4f4d0e586cdc5d4d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f00000fafa0000fafa0000fafa0000fafa0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffff00000000ffffffff00000000ff00ff00cc00cc00ff00ff00cc00cc00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaa0000aaaa0000aaaa0000aaaa0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xee00ee00cc00cc00ee00ee00cc00cc00f0f0f0f0f0f0f0f0f0f00000f0f0000000000000ffffffff00000000ffffffffff00cc00cc00cc00ff00cc00cc00cc005555ffff5555ffff5555ffff5555ffffaaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ff33ff33ff00ff00ff33ff33ff0000000000000000ffffffffffffffff
  | 0, 2 => 0xccccccccccccccccccccccccccccccccff00ff00cc00cc00ff00cc00cc00cc00ff00ff00cc00cc00ff000000cc000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ee00cc00cc00cc00ee00cc00cc00cc000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f055555555555555555555555555555555ffffffffaaaa0000ffffffffaaaa0000aaaa000000000000aaaa000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f00000f0f00000f0f00000
  | 0, 4 => 0xffffffffccccccccffffffffccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000ffff0000ffff0000ffffaaaaaaaaaaaaaaaaaa000000aa000000fffffffff0f00000f0f00000f0f000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffaaaa0000aaaa0000aaaa0000
  | 0, 5 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ffff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaaaaaaaaaa00aa00aa00aa00f0f0f000f0f0f000f0f00000f0f00000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0
  | 0, 6 => 0xaaaa0000aaaa00000000000000000000cf00cf00cc00cc00cf00cf00cc00cc00f0f0f000f0f0c000f0f0f000f0f0c000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffff0000cccc0000ffff0000cccc0000ffff0000fcfc0000ffff0000fcfc0000aaa00000aaa00000aaa00000aaa00000fffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 7 => 0xfff00000fff00000fff00000fff00000f0f0f000f0f0f000f0f0f000f0f0f000ffff0000ffff00000000ffff0000fffffff00000fcf00000fff00000fcf00000ff00ff00ff00ff00ff000000ff000000aaaaffffaaaaffffaaaaffffaaaaffffaa55aa55aa55aa55aa55aa55aa55aa55ffffffffffffffffaaaa0000aaaa0000
  | 0, 8 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0a000f0f0a000f0f0a000f0f0a000cc00cc00cc00cc00ff00ff00cc00cc00fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffff0000ffff0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00f0f0f0f0f0f0f0f0f0fffff0f0fffff
  | 0, 9 => 0xaaaaaaaa55555555aaaaaaaa55555555f00ff00ff00ff00ff00ff00ff00ff00feeeeeeeecccccccceeeeeeeecccccccc00ff00ff00ff00ff00ffffff00ffffffffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffaaff00ffaaff00ffaaff00ffaaff00aa000000aa000000aa000000aa000000
  | 0, 10 => 0xaaaaaaaaaaaaaaaa0000000000000000fffffffffcfcfcfc0000000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffccccccccffff0000cccc0000ffff0000f0f00000f0f00000f0f00000aaaa0000aaaa0000aaaa000000000000
  | 0, 11 => 0xffffffff00000000f0f0f0f000000000ffffffffffffcccc0000000000000000ffffffffccccccccffffccccccccccccfaf00000faf00000faf00000faf00000aaaa0000aaaa0000aa000000aa000000ffff0000ffff00000000000000000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a000000000ffffffff0000ffffffffffff
  | 0, 12 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffccffccccccccccffccffccccccccccffff0000aaaa0000aaaa0000aaaa0000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8fafa0000f0f00000fafa0000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffff0000f0f00000ffff0000f0f00000
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a05555aaaa5555aaaa5555aaaa5555aaaaffffffffffffffffffffffff00000000ffffffff000000000000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa888855550000555500005555000055550000ffffffffcccccccc0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 14 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0aaaaaa00aaaaaa00aaaa0000aaaa0000ccffccffccffccffccffccffccffccffaaaaaaaaaaaaaaaaaaaa0000000000000505ffff0505ffff0505ffff0505ffffffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 15 => 0xfafafafafafafafafafafafafafafafa55555555555555555555ffff5555ffffffffffffff00ff00ff00ff00ff00ff00ffff0000ffff0000fafa0000fafa00000f0f00000f0f00000f0f00000f0f0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0a0a0f0f00000f0f0a0a0f0f00000aaaaaa00aaaa8800aaaaaa00aaaa8800
  | 1, 0 => 0xaaaaaaaaaaaa0000aaaa0000aaaa000000000000333333330000000033333333aaaaaaaaaaaa0000aaaaaaaaaaaa0000eeeecccccccccccceeeeccccccccccccffffccccccccccccffffccccccccccccf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffcccccccccccccccccccccccc
  | 1, 1 => 0xffff0000ffff0000ffff0000cccc0000aaaa0000aaaa0000fafa0000fafa0000ff0000ffff0000ffff0000ffff0000fff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaa0000a0a00000aaaa0000a0a00000ffffffff0000000000000000ffffffffffffffff00000000fffff0f00000000055555f5f55555f5f55555f5f55555f5f
  | 1, 2 => 0xaaaaaaaaaaaaaaaaaa00aa0088008800aaaa5555aaaa5555aaaa5555aaaa55550f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ff0f0a0a0f0f0a0a0f0f00000f0f00000ffffffffeeeeeeee0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888ff00ff00ff00ff00ff00f000ff00f000aaa0aaa0a8a0a8a0aaa0aaa0a8a0a8a0
  | 1, 3 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffaaffaaffaaffaaffaaffaaffaaffaaffffffffaaaaaaaaffffffffaaaaaaaaaaaaa000aaaaa000aaaaa000aaaaa000555555555555ffff555555555555ffffffffffffeeeeeeeeffffffffeeeeeeeeaaaaaaaa88888888aaaaaaaa88888888ffff0000eeee0000ffff0000eeee0000
  | 1, 4 => 0x55505550555055505550555055505550ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000ffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000ffff0000000000000000ffff0000ffff0000
  | 1, 5 => 0xffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00fffffffff000f000fffffffff000f000aaaaaaaaa0a00000aaaaaaaaa0a00000f0f0fff0f0f0fff0f0f0fff0f0f0fff0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffff0000ffff0000ffff0000
  | 1, 6 => 0xfffffffffffffffffafafafafafafafafffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffff0505ffff0505ffff0505ffff0505ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000fffffffffffffffff0f00000f0f00000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 1, 7 => 0xaaaaaaaaaaaaaaaaaa00aa0000000000050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0555555555555555555ff55ff55ff55fffffff0f0f0f0f0f0fffff0f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffff0000fafa0000ffff0000fafa0000
  | 1, 8 => 0xa0a00000a0a00000a0a00000a0a0000055555555505050505555555550505050fffffffff0f0f0f0f0f0f0f0f0f0f0f005050505555555550505050555555555ffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ff00ff00ff00cc00ff00ff00ff00cc00
  | 1, 9 => 0x55555555555555555500550055005500ffffff00ffffff00ffff0000ffff0000fff0ff00fff0ff00fff0ff00fff0ff0000005555000055550000555500005555ffffaaaaffff0000ffffaaaaffff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000ff00ff00ff00fffafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 1, 10 => 0xffffffff00000000ffff00000f0f0f0f0f0f00000f0f0f0f0f0f0000ff55ff55ff00ff00ff55ff55ff00ff00ccccccccccccccccccccffffccccffffff00ff00ff33ff33ff00ff00ff33ff33aaa0aa00aaa0aa00aaa0aa00aaa0aa00f5f5f5f555555555f5f5f5f555555555aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0
  | 1, 11 => 0xffff0000fff00000ffff0000fff00000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffff0000ffaa0000ffff0000ffaa0000
  | 1, 12 => 0xccffccffccffccffcccccccccccccccc00000000555555555555555555555555000000000000ffff0000ffff0000fffffff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555
  | 1, 13 => 0xaaaaaaaaaaaa0000aaaaaaaa00000000fffffffff0f00000fffffffff0f00000f0f0fafaf0f0fafaf0f0fafaf0f0fafa0000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffa0a0ffffa0a0ffffa0a0ffffa0a000000000000000000000ffff0000ffff
  | 1, 14 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffffff55555555ffffffff5555555555555555000000005555555500000000ffffffffffffccccffffffffffffccccffff0f0fffff0f0fffff0000ffff0000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafffffffffffffffff0000ffff0000ffff
  | 1, 15 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f05050f0f05050f0f05050f0f05050ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffff0000ffff0000ffff0000ffffaaaaaaaaa0a0a0a0aaaaaaaa00000000
  | 2, 0 => 0xfffffffffcfcfcfcfffffffffcfcfcfcaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffff0fff0ff00ff00fff0fff0ff00ff00ffaa0000ffaa0000ffaa0000ffaa0000000000000000000000000000ffffffffaaaaa0a0aaaaa0a0aaaa0000aaaa0000ffff0000ffff0000ffff0000ff000000
  | 2, 1 => 0xffffff00ffffcc00ffffff00ffffcc0055555555555500005555555555550000ccccccccccccccccffffffffccccccccccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fcceecceecceecceecceecceecceecceeaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 2, 2 => 0xffffffffffffffffffff000000000000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffff0000ffff0000ff000000ff000000555555555f5f5f5f555555555f5f5f5fffff0000ff000000ffff0000ff0000000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f000003333333333330000333333333333
  | 2, 3 => 0xaaafaaafaaafaaafaaafaaafaaafaaafaaaaa0a0aaaa0000aaaaa0a0aaaa0000f0f0f0fff0f0f0fff0f0f0fff0f0f0fffcfcfcfcccccccccfcfcfcfcccccccccfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffa0a0a0a0ffffffffa0a0a0a011111111333333331111111133333333ffffffff555555555555555555555555
  | 2, 4 => 0xfff00000f0f00000fff00000f0f00000ffffffffffffffffff000000ff000000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 2, 5 => 0xfffa0000fffa0000fffa0000fffa0000fff0fff0fcf0fcf0fff0fff0fcf0fcf0ffaaffaacc88cc88ffaaffaacc88cc88ff00f000ff00f000ff00f000ff00f000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffffffffffffffffffccccccccf0f0f0f0f0f0fffff0f0f0f0f0f0ffff000000000f0f0f0f000000000f0f0f0f
  | 2, 6 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0555555ff555555ff555555ff555555ffaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0fafafafaaaaaaaaafafafafaaaaaaaaaffff5555ffff5555ffff0000ffff00000000aaaa0000aaaa0000aaaa0000aaaaff00ff00fc00fc00ff00ff00fc00fc00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 2, 7 => 0xffff000fffff000fffff000fffff000fccffccffccccccccccffccffccccccccfaf0faf0faf0faf0faf0faf0faf0faf0ffffffffffffffffff00ff00cc00cc00ffffaa00ffffaa00ffffaa00ffffaa00aaaafafaaaaafafaaaaafafaaaaafafafffff0f0fffff0f0ffff0000ffff0000000f000f00ff00ff000f000f00ff00ff
  | 2, 8 => 0xddddddddccccccccddddddddcccccccc00000000555555550000000055555555555555555555555555555555ffffffffffffff00cccccc00ffffff00cccccc00ffff0000ffff0000ffff000000000000000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 2, 9 => 0xfffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000aaaaaaaaaaaaffffaaaaaaaaaaaaffff000f000f000f000f000f000f000f000faaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0f0f0fffff0f0fffff0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 10 => 0xff00ff00ee00ee00ff00ff00ee00ee00ffffffffffffffffffffaaaaffffaaaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f055555555555555555555555500000000aaaaaa00aaaa0000aaaaaa00aaaa000000ff00ff00cc00cc00ff00ff00cc00cc
  | 2, 11 => 0x55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00ffffffffffffffffaaaaaaaa0000000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccccddccddccddccddccddccddccddccdd00ff00ff00ff00ff00ff000000ff0000
  | 2, 12 => 0xffff0000ffff0000f0f00000f0f00000ff00ff00ff00ff00ff00ff00cc00cc00000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ff555f555f555f555f555f555f555f555fffffffffffffffffaa00aa00aa00aa00aaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 2, 13 => 0xffffffffffaaffaaffffffffffaaffaafafaf0f0aaaa0000fafaf0f0aaaa0000aaa0aaa0aaa0aaa0aa00aa00aa00aa00aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000ffff0f0fffff0000ffff0f0ffffffafafafaf0f0f0f0fafafafaf0f0f0f00303030333333333030303033333333300000000333333333333333333333333
  | 2, 14 => 0xffffffffccccccccff00ff00cc00cc00fafa0000aaaa0000fafa0000aaaa0000fffffffffffffffffffff0f0fffff0f00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0acccfcccfcccfcccfcccfcccfcccfcccfffff0000ffff0000aaaa0000aaaa000000550055005500550055005500550055ffffffffff00ff00ffffffff00000000
  | 2, 15 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa00aa00aa00aa00aa00aa00aa00aa00aaccccffffccccccccccccffffcccccccc0000ffff0000ffff0000000000000000000000000000ffff000000000000ffff55555555555555555555000055550000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a055555500555555005555550055555500
  | 3, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffaaffffffaaffffffaaffffffaa00000000aaaaaaaa00000000aaaaaaaaffffffffffff0000ffffffff00000000fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000ffffffffff000000ffffffffff000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 3, 1 => 0xffffffffaa00aa00ffffffffaa00aa00fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000000000000000000aaaaaaaaaaaaaaaaffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0
  | 3, 2 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 3 => 0xff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaaaaaaaaaa0f0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff000000000000ffffffff0000000000000000
  | 3, 4 => 0xffaaffaaff00ff00ffaaffaaff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0ffffffffffffff00ffffffffffffff0000ff00ff00ff00ff0000000000000000fffffafafffffafafffffafafffffafa
  | 3, 5 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fafafafafafafafaf0f0f0f0f0f0f0f0ffffff00ff00ff00ffffff00ff00ff00
  | 3, 6 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00ffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 3, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x88580e100028102a0708001408030385000a040384c020050200c0212002844060708001408070780400a0401838020050181c020d002810180700801408030382c00a040181c140050201c0209002820080303805408030301400a040180802005
  | 6, 0, 0 => 0x4010061d080958081e0383c200061381032070500180803130404a006020640e17120018081e0e804120060c81c2e1406801808191185c020060c85c021206801810040f00c2022602078061d10801808190385c400060207c061d0080183c030e8701a0060d8640e170d001808190c05c02006
  | 6, 0, 1 => 0x20cc06070800180832018742000602078061d05001808190385c6200613810320705801808300181c2000613810060700801808190105c16006020bc0e17008b9808070b8285a0060f0b03a1708001810040f0303a10602078061d15801808191505c0200602078061d14801808190385c50006
  | 6, 0, 2 => 0x2078061d058018081e018747400602078061009001810040c81c2e0a604078061d08035808030e8044a006020783a171c8018081e0808812006020783a0f0e001808030307420006020640e171c0dd8081e1b0404400602078063508001808070b82c5a0060207832171a0018081e0180444006
  | 6, 0, 3 => 0x2078061d20801808190181c020060401032070b82d808190b80480006020642e01090018083f0187420006088642e10090018081e018f8200060c8182e050680184e19038041a0060c8082e0106801808190e85c203d602078181d008018083c018742000602074200912801876070b8401a006
  | 6, 0, 4 => 0x20781810110018081e0181c380060f07420090680184e040c838020060200c202212801808070b840980060f00c3a0106801822190385c14006259280e1700801808490385c900060f0648e1708001808192305c02006040103c450e8418081e01910204360385c022d06801808420187402006
  | 6, 0, 5 => 0x2078061d29801808520c8740200602064a21700801822190385c38006020780626080018081e0180820006020640e1728001808030e81c02006020382e011680183c190e85c9e006040640e17008358080c0e8404a006040103c1d078418081e2705c20006088ec3a1700801808190393402006
  | 6, 0, 6 => 0x20783a0f00801822070b8405a006020640e172d8018084201874205a601874202506801808030384002006020640e172c801810040c8382e01608864aa1708001832070b840b00060f00c20220680184e110c81c20006020640e171c15d8081e0187420566020780655080018081e0c95020436
  | 6, 0, 7 => 0x1381032070a001808650c81c02006088ec3a1708169808190385cc8006138103201090018081e01874c600602064c417028018081e019842000602180061d080018c0192f85c2000602078061d08179810040f00c0e106020ec2e100900183c1101874200062e844320708001808192e05c0a006
  | 6, 0, 8 => 0x20643a17370018da190385c026c602078061d35801808070b8505a0060c81c2e0a068018081e01874d40060205c021216801808520c874205a6020cc061d008018081e0c98420696020ec0e1705001822190705c020060404432070b841808193405c20006338643a17080018081e0c8742e666
  | 6, 0, 9 => 0x401032070b851810040c85c02126020640e7300801832070b82c1a006020780e10048018083b0385c38006020640e1739001810040f00c3a1c6020780607008018081d078404a006020642e05388018081e01874e057602078061d0a001808190385cde006020783a13008018081e0784044006
  | 6, 0, 10 => 0x2064f817028018081e01840f600602078067a08001808193c85c02006020082e01168018081e01874f000600010060700801408190705c16006020780677080018081e0e85c2076613810320602801808193a85c02006020640e173a00184e040c8080200613810760708001822190385c02006
  | 6, 0, 11 => 0x20640e84008018083b0705c020060220c320700801810041d81c2e106020783217082098081e0ca0420566020781807080018081903a000200602078067f02801808190385cfc006020640e170500180803038404a006020783a1c048018087d0385c02006020182e051680184e04038045a006
  | 6, 0, 12 => 0x200c3a3a1280180819032302e006020640e17458018081e01870440060f0643a1708229808420181c20006448640e1708001808190385c16006020640e1744001810040c8182e0560409c081903805808190c05d0e0060c8382e0106801810040c8082e016020640e01430018081e018750a006
  | 6, 0, 13 => 0x20642e0b09001808910385c2000602078061d48001810040f07420096020ec0e17008018223b0385c200060223c061d08001810040ca383a176040103c030e8058081e0607438006022343a1708001808030e8704a0060f00c0e1006801810040385c022d6020cc321d08179808190b82824006
  | 6, 0, 14 => 0x2260061d080018081e018752e006020643a174b001808190b8052a00602065281700801808190385d0e00602078060e0800180807398045a0060223c321d081a5808520c81c2000602078061d0824d8081e0187524006
  | 7, 0, 0 => 0x103c194f84044007000103c650c87438007000103c2f0b840442e7000103c1d0b9045a0070009c0819080884a007000200819030742e107000103c9e01874200070001032260b8044a0070001084190e85d0a0070027408190385c02007000103c190e85d38007000103c030e840004370009c3c190e8041a0070001032070b8045a007000103c190e85d3600700268081e0c87532007
  | 7, 0, 1 => 0x105e1d0b8404a2e700020081e0c8742e0b70009c081e0c81c38007000103c190e85c28007002843c190e85c20007000783a73080b41a00700020081e0c8742e3a70001140190385c200070009c081e0184044007000103c190105c38007000103c440b8405a43700020081e0c85c20127000103c19039cc20007000103c191305c740070002008190e85c0225700010841d0b8045a007
  | 7, 0, 2 => 0x10c0190385c20007000103c192a85c380070001150190385c20007000783a17008b41a007000103c190e85d4e0070009c08030e8404a0070000008190705c02006002994a190e85d0a00700078321d0ba141a00700010761d0385c20007002903c190e85d460070001084190e85c145a7000103c1901874020070007822190385c20007000103c190e85d44007000103c191305c38007
  | 7, 0, 3 => 0x10832070b8401a007000103c490e85c90007000103c190e85d5a007002b04e1e0c8742000700020083f0c8742e1070001060190385c020070009c081e0c80820007000103c190e85d5600700010843b0385c200070009c08190e81c020070001032aa0b8404a00700020081e0c8f82e107000102e10110b44a007000103c195485c2000700010321d0b82cd400700010321d0105c02007
  | 7, 0, 4 => 0x229432b10385c2000800020081e0c8742e4170009c081e0c95420007000114a190b84024007000643a171d0941a0070007832170e0881a00700010321d0bac04a0070009c081e0c874a60070007822190e85c1400700010320e0b8404a0070009c081e0c89820007001b43c190e85c386c700298081e01874200070012c3c4a0e85c02007000103caf0e85d5c007000103c070b8705a007
  | 7, 0, 5 => 0x1084190e85c385a7000103c190385cd4007000643a170e0941a007002d832b50b8404a0070001032070b80438007000103c020b8405a007000103a070b8045a0070006564070b8401a007000103c190b884440070001168190e85c2000700000081e0181c200060009c081e0c874205670001032070b80416007000103e190b804440070001166b20b840440070002008420c8742e017
  | 7, 0, 6 => 0x103c190e9cc38007000103c190e85d78007000203c190e85c020d70001176190385c200070009c3c19080881a0070001032060e85c02007000103c1d0b94c5a00700010321d0b8844a00700020081e5d2e42e107000103c7d0385c2000700010327f0385c02007000103c260b8405a0070001170190e85c200070009c081e038405a007000103c190e93402007000103c195b85c0a007
  | 7, 0, 7 => 0x1032060b8400a0070009c08190384002007000103c190b8a444007000103c190385ce05770000022190385c20006000103c190385c28007000103c1903a0020007000103c190b8157c0070001032020b840020070002008190b84044257000103e190e85c16007000103c190e85ca0007000103c550b8405a00700010321d5885c02007000103c190b804240070001032260b8417a007
  | 7, 0, 8 => 0x1182190e85c20007002743c1d0ba8c5a007001b43c1d0b8405a6c70009c3c030e8401a007000103c030e8400a007000103c19018404400700020081e0c81c2e1c7000103c190b8ac440070009c081e60074200070009c08420c874205a700020081e01874200070009c081e4f0755c0070007822190e85c38007000785e1d0b8401a2e70009c321d080941a007000103c190e85d7e007
  | 7, 0, 9 => 0x103c196405d8e007000113c190385c02007000103c190e85d8c007000103c190e85c70577000103c191f05c02007000782e10110b41a007000103c196285c020070001060190385c28007000103c190e85d8800700010321d0b8a44a007000107e190e85c6200700010c0190e85c380070001186190e85cd4007000103c190b841840070001150190e85c38007000103c190b840f6007
  | 7, 0, 10 => 0x78320e0b8401a007000100e17080045a007000103c190385d9400700020081e0c8082e1070002008190e81c2e017000103c1d0b841922e70001032070b8404a00700010c0190e85d16007000103c19038410c007000107e190e85c02007000103c3b0705c200070001032030e8404a00700020081e328643a10700011061e0c81c2000700010321d0b8ac4a007000103c190385d56007
  | 7, 0, 11 => 0x9c08600c87420007000103c190e85d9e00700020081e0c8742e537000119c190e85c020070010822190e85c02007000103c190b828440070009c081e0c874205e700020081e0c8982e107000119ab20e85c2000700010321d0b805980070001032070b84070007000204e040f0640e1070012c3c4a0b8404400700010841d0b8405a5a7000742e10168941a0070001196190e85c02007
  | 7, 0, 12 => 0x114a190385c3800700010321d0b8284a007000103c190eb5020007000103c030e840020070009c081e6987420007000103c190e85cb200700010c0190e85c820070012c941d0b8404a007000103c190e85da4007000103c19688742e0070009c081e0c874c6007000103c192205c0243700020081e0c9542e10700000081e01874380060009c081e0c98420007000103c190e85da0007
  | 7, 0, 13 => 0x20081e0385c202d700078321d0b8841a0070001032060385c020070001032070ba8c02007000103c7d0e85c38007000103cba5c85c02007000103c1d2683c2000700078221d0b8405a007000103c192684044007000103c190b841ac0070007c321d0b8041a007000103c190e85d0a007002cd641d0b8401a007000103c190e85cb6007000103cd50e85c380070009c081e0e8705a007
  | 7, 0, 14 => 0x103217008884a00700011ba190e85c20007000103c190b841b800700010c01d0b8405a007000103c190e85db6da700011501d0b8405a007001b4081e018742000700011b2190e85c020070001032b10385c020070001032060b8404400700011b0190e85c2000700078321d0b841ae007000213a1e0c8742ea370000008190b80424006001b43c190e85ca66c70029808190385c02007
  | 7, 0, 15 => 0x11be190e85c200070002008190385c200170001032c80385c02007000103c190b82c44007000644c17080941a0070009c081e0c874d40070001084190385c20007000103c190b8e844007000103c190ea00380070009c08330c87402007000103c030e8404400700010321d268404a00700010321d0b8057a007000103c190e85dbc0070000008190385c28006000203c190b840440d7
  | 7, 1, 0 => 0x1032070b841d00070001150190e85d0e007000103c3b0385c20007000103c1d738405a007000103c190e85dcc00700010321d0b841ca00700078321d0b8a41a007000103ce40c8742000700010321d0b8e84a0070038c321d0b841c4007000103217080484a007000103c190eb84200070009c081e0c874d6007000103c190e85dc057700020081e4f0742eae700020321d0b8404a0d7
  | 7, 1, 1 => 0x103c190105c020070009c081e0c87428007002994a190385c2000700020081e0c874e6107000103c190e8710c0070001032ed0b8404a00700010321d0b841d800700011d6190e85c200070007832030e8401a007000103c650c87402007000103c1d0b841d400700011061e0c8743800700011d2190e85c02007000103c190e85cc800700078321d0b8ac1a00700010321d0b82c4a007
  | 7, 1, 2 => 0x103c190e85dde007000203c110c8742e1070002008190385c02007000103c191305c0200700010323e0b8404a0070001032c50b8404a007000119ab20385c20007000204e040f0643a1c7000103c190305c0a0070009c081e0c81c02007000114a070b8405a007000103c1d0b9a85a007000107e190b84044007000103c490e85d5c0070009c081e0c874e0577003b94a190e85c20007
  | 7, 1, 3 => 0x10321d0b804d400700078321d0b8281a007003d83c190e85dea0070002008600c8742e1070001084190b80444007000103c07398405a007000103c190b90444007000103c192a85c02007000103c190385da4007003d008330c87420007000103c3b0e85c1400700011e6190b84044007000103c190bbc844007000c032070b8401a007000103c190e85de20070001032070b841e0007
  | 7, 1, 4 => 0x1084190e85c16007000783217008881a007000103c190e85df00070001032440b8404a4370001084190b84024007000103cf70e85d5c007001b43c190e85c026c7003b808190385c0200700020081e0e85c382d7000103c070b8045a00700010321d0b9044a007000103c190385d0a007000103c1d0b9c05a577000103c196405c0a007000103c1d0b8505a007000103c1d400405a007
  | 7, 1, 5 => 0x1084190e85c025a7000103c1d0bb285a00700020081e0c8742e6a70001032b20b84024007000643a17008941a0070010822190e85c205a7000103c197e05c38007000640c1d0b8401a007000103c1d080b50c0070001174b90b8404a007000103cfb0e85df40070000010040f00c3a10600011061e0e8405a007000103e1e0187420007000103c190e85cde00700010321d0b841f2007
  | 7, 1, 6 => 0x78321d0b82c1a007000103c190ebfc20007000103c3b0e85c3800700011fc1d0b841fa007000103c030e9c02000700078321d0b8e81a00700010321d0385c1400700000083b0385c20006000204e040f074202d70001032070b8e84a007000103c191185c20007000103c190e85ce4007000103c190b870f6007000783217080481a00700010327f0305c0a0070002008a50c81c2e107
  | 7, 1, 7 => 0x103c190e85e0c007000103c190ec1420007000103c650c84044007003b94a190385c20007002994a190e85c38007000103d040e85c38007001b408190385c02007000103c190e9cc020070001032070b8704a0070001206190385c2000700078321d0b842046c7000103c190e85e020070000008190105c02006000103c2f01874200070009c081e0c9dc200070001200190e85c20007
  | 7, 1, 8 => 0x1032070b84216007000103c190ec28200070007822190e85c02007000103c190e85c420070001032070b8043400700078323e0b8401a0070009c081e0c9e820007000103c190e85e1200700020081e0c8742e147000103c190b842100070001084190385c140070000008190305c0a006000004e040c81c020060001140190e85c020070002008a00c81c2e1070041c081e0187420007
  | 7, 1, 9 => 0x103c1d398705a007000103c2f0e85c562e700010c0190e85c020070001150190e85c02007000103c030e840005a70001032020b8404a0070009c081e1d87420007000103c190b94c44007000103c190e85e1c007000fc321d0b8401a00700011061e060742000700010ca190e8404a00700020081e0c81c2e017000221a040f0643a1070009c081e0c840f6007000103c1d860405a007
  | 7, 1, 10 => 0x10321d0b94c4a0070009c081e0181c200070009c081e0c9fc0a00700020081e0c874208670000008070b8045a0060001226190385c2000700010321d0385c160070002008830f0643a1070001032260b8404a00700010843b0e85c0200700010321d0b8422400700010321d0b84222007000103c2f0385c202e70009c0819038404a007000103c190e84220007000121e1e0187420007
  | 7, 1, 11 => 0x103c190e85c56007002743c190ba8c44007000103c190e85e30007001b43c190b840446c7000103c17081ec5a007000122e190385c20007000103c190e85c520070007832440b8401a4370001032550b8404a007000103d1601874200070001033150385c2000700108321d0b8041a00700078321d0b9041a007000103c030e84000697000103c190e85ce8007000103c190e85e28007
  | 7, 1, 12 => 0x642e10110941a007000103c7f0b8145a007000114a190385c020070009c081e0c8750a00700274321d0ba8c4a007002994a1d0b8405a007001b4321d0b8404a6c7000100e17080b44a0070007974b90b8401a0070001084190385c3800700000081e0187402006000103c198e074380070001236190385c20007004683c190e85d460070001032070b84014007000103c190e84232007
  | 7, 1, 13 => 0x103c030e8404a007000103c190ec8c200070001032b20385c380070001166b20e85c52007000103c190e85e44007000103c1d0bc845a007000103c190e85e40007000103c7d0e85c02007002d8081e0187420007000103c190e85e3e007000103c190e85e3c00700000081e0e840120060001084190b840445a7000103c9e0bab8440070009c081e0e8045a007000103c198e85c20007
  | 7, 1, 14 => 0x124e190e85c200070001033260385c200070000010040c81c2e016000103c190385c42007000103c190705c14007000103e190385c020070001166b20385c20007000103c190ea000200700020081e0cc943a177000103c190e85cfc00700012481d0b8404a007000103c1939840440070009c08420c81c20007000113c1d0bab84a007000103c190e85c140070007832070b8701a007
  | 7, 1, 15 => 0x1032070b9c0020070006c3c190e85d460070007832020b8401a00700020081e0c85c207b7000643a070b8041a007004a8081e018742000700010321d398404a0070001084192a85c200070007822190b840440070009c08190e8e84a007000103c199485c200070009c081e0c870440070001032070b84016007000103c1d0ba145a0070001032060e85c005770007832b50b84250007
  | 7, 2, 0 => 0x44321d0b8404a0070001032070b841c40070007832260b8401a00700011061e0c87402007000103c2f0e85c382e70009c08190e8704a0070009c3c19038401a007000125e190e85c2000700010c0190b8404400700020081e1d8742e1070001150190b84044007000103d2e0187420007000103d2d0c8742000700010332c0385c200070009c08195901c2000700010332b0e85c02007
  | 7, 2, 1 => 0x9c081e98874200070001032070b8049000700010321d0bcc04a0070012c08b20385c20007000214ca50c8742e10700020081e820742e1070009c081e018743800700010321d0b8044a00700078321d0b94c1a0070002008190385c20257000103c190e8050c0070001084070b8405a007000103d1c0e8405a007000103c190ea10020070001032060e85c20007000105e190385c02007
  | 7, 2, 2 => 0x1092190385c02007000103c190385c56007000103c190e85d10007000103a171d0b44a007000103c190e85e6a007000103d340e85c5a007000204e040f0643a0170001032070b80400377000103c170e0885a0070001266190e85c38007002994a192a85c200070007832550b8401a007000103c190385c520070001032070b84264007000103c190e85c7400700020081e0c9fc2e057
  | 7, 2, 3 => 0x103c190705c3800700020081e0e9cc202d7000780e17080b41a0070009c081e17874202e70001032070b804005a700010841e01874200070001272190e85c02007004a8081e0c87420697000103c197685c20007000103cd30e8410c007000103c1d0b84270007000103c190181c20007000103c190e85e6e0070009c088f0c87420007000103c190e85e6c007000103c190e85c16007
  | 7, 2, 4 => 0x9c081e0c874209370009c081e080885a007000107e190e85c20007000103c199e85c0a00700268081e01874200070001032260385c2000700020081e0c8742e857000103c190b9a844007000103c032207420007000103d3c01874200070001276190e85c02007000103c190e85d160070009c081e0c8752400700010321d0bce84a00700000081e0184044006000103a170e0b44a007
  | 7, 2, 5 => 0x640e17080041a007002d83c195a85c3800700010321d0705c02007000103c030e8400057700010321d0bd044a00700010325c0e85c200070001033400b8404a007000103c7d0b84044007000127e190e85c200070012c3c4a0385c200070000008030e8404a006000103cba0187420007000103c192a85d0a007000103c1d9f0405a00700010843b0e85c205a700020081e0e85c022d7
  | 7, 2, 6 => 0x10fa1d0b8404a0070001084190e85c02007000103c1940040440070002008420c81c2e10700020081e0cc703a107000103c190e85c8200700000081e06074200060009c081d080b44a0070001166b20e85c380070009c081e0c838200070001286190385c2000700011641d0b8428400700108321d0b8401a5a7000793c1d0bab81a00700010321d0b9a84a007000103c190385c14007
  | 7, 2, 7 => 0x103c190b804f600700020081e0c85c3822700078321d0ba8e8c00700078321d398401a007000103c030ea04200070001032260b8e84a007000119a190385c020070001166b21f05c20007000103c190e85e8a0070001084190705c020070001032620e85c20007000103c190b9c0445770009c08980c874200070001186190385c20007000103c190b8504400700012881e0c87420007
  | 7, 2, 8 => 0x103c190ed202000700010321d0b8ea640070009c3c190e8701a007000107e190e85c4200700010321d0b9c04a57700010321d0b805d000700010321d0b8504a007000103c3b0e85c0200700010321d400404a007002d808190385c0200700010332b0385c0200700078223b0e85c200070002008190e85c74257000103c19039342000700020081e0ccd03a177000103c190ed1c38007
  | 7, 2, 9 => 0x103c030e81c20007000103c192205c82007000103d490e85c20007000103c0e0b8405a007002d83c195a85c820070009c081f0c87402007002994a190e85c0200700011061e0c84044007000103d040e85c020070009c08b359074200070002008190e85c38257000203c190385c200d70001032070b8044a0070002008195901c2e1070001032060385c200070001032260b8704a007
  | 7, 2, 10 => 0x103c520c874200070001106190e8404a007000103c192885c20007000103c19018743800700010321d0b805e0007000204e040f06420227000103c190385c16007000103c030e84132007000103c190bb28440070001032070b8e00200700180321d0b8401a007002740819030742e0070001032070b8041a007000103c190385c740070009c081e0c87442007000103c19080890c007
  | 7, 2, 11 => 0x10320e0b84002007000103cb90b8429800700011661e018742000700010321d0bb284a0070009c0819130404a007000783a170e0b41a007000103c190e85d0e007002d83cb50b8405a007000103c1d398045a007000103c190e85e960070001032c80385c200070006c08190385c0200700010321d080950c00700010334a0b8404a007000103c191f05c520070012c081e0e85c42007
  | 7, 2, 12 => 0x129e190385c20007000003c030e8401a006000129c190385c20007000103c1d850405a0070001060190385c380070009c081e0c87452007000204e040f00c3a10700044321d0385c20007000107e190385c20007000103c1d0b8845a007000103c190e85e9a007000103cba5c85c42007000103e1d0b8045a007000103c190e95020007000204e040c87420257000103c030e8410c007
  | 7, 2, 13 => 0x103c19a985c38007000119c190385c20007000103c190e85ea40070009c3c1d080b41a0070010822190385c20007000103c190e85ea20070009c081e0e842a0007000103c191305c2000700078321d0b9a81a00700020081e0b840442d700010321d0b840e20070006c3c190e85c340070000008190385c1400600010324a0385c020070012c3c4a0e85c380070009c081e0c87456007
  | 7, 2, 14 => 0x1032440385c02007000103c1d0b8a45a0070009c08300c81c200070009c081eab8742000700012ac190e85c0200700020081d0b8405a25700020081e0c8382e107000103c19aa85ea80070012c081e01874200070001084190385c02007000103c198e07402007000103c190385c82007000104c17080b44a0070012c081e0e85c56007000103c190e85ca6007000103c190e85c40007
  | 7, 2, 15 => 0x1032070b80400577000103c3b0b840440070001032060e85c380070001032b20385c020070009c081e0c874140070001174190385c0200700274081e0187420007000103c190e85c480070041c081e0ca042000700078321d0b9c01a577000103e190105c02007000103c190ed642000700078321d0b8501a007000103c1d0b8ac5a007000103c190e93438007000103c1d0b842b0007
  | 7, 3, 0 => 0x20081f0c8742e0170000008190385c160060002008b3590742e107000103c190b842b6437002994a190b8404400700568081e01874200070009c08320c87420007000103217081ec4a0070001032070b8055c0070002008a00c8742e017000103c190b8702400700011b2190385c20007000103c190e85c50007000203c190e85c380d7000216c1e0cad42e1070007832070b8041a007
  | 7, 3, 1 => 0x103c1d0b8285a0070009c08190307420007000103c190e85ec2007000103c1d918405a00700012081d0b8404a007000103c190e85ec0007000103c190e85ebe007000103c19af05c200070001032070b804006c70001060070b8405a0070009c081e0c8044400700010761d0b8404a00700020081e0c8742e217000103c190e85eba007000103c190e85eb85770009c08330c81c20007
  | 7, 3, 2 => 0x78941d0b842c80070009c081e0c874740070001226190e85c02007000103c650c81c200070009c081e0c840240070002008191305c20257000103c190e85ec6007000103c190e85ec4577000103c2f0e85c022e7000103c191f05c38007000204e1e0c874200d7000103c196285c380070009c08190e8044a007000103c73080885a0070001084190705c205a700010327f0b8144a007
  | 7, 3, 3 => 0x103c190e85c62007000103c190e842d2007000103c190e842d0007000103c17008885a007000103a73080b44a00700020081e0c8742e2970001150190c05c2000700010321db385c020070009c081e0c87416007000103c190ba14440070009c081eb30742000700010321d0b841d05a700010321d0b842ca00700010601e0187420007000107e190e85c380070009c081e0187402007
  | 7, 3, 4 => 0x1022190385c20007000103c19b70742e007000100c1d0b8405a007000103c190e85eda0070007822190705c2000700010327c0e85c2000700010321d0ba144a007000103c190e85ed8007000103c190385ca600700020081e0c80c3a1070001032070b8403400700010321d0b842d6007000103c19b505c0a0070009c081e0e8401200700020081e0c8742e2b7000103c1d268405a007
  | 7, 3, 5 => 0x103c1d0b8e85a007000103c030e840380070009c083f0c8742000700010323b0385c200070009ee01e0c87420007000103c17080485a007005bc081e0e85d5c00700010c0190e85c20007000103c192205c38437000103c3301874200070001166190385c02007000203c1d0b8405a0d7000103a17008b44a007000103c190705c020070001186190385c380070009c081e0c8f820007
  | 7, 3, 6 => 0x1b43c190385c206c700020961e250742e1070000032070b8041a006000103c190e85c7037700010331c0e8404a007000103cba5c85c38007000103c033f8742000700012ea190385c20007000103c190b842e800700000081e0e83c200060001032171d0884a0070002008300c81c2e107000103c1d0b82c5a007000103c190edcc200070001032070b842e4007000103c1d0babae2007
  | 7, 3, 7 => 0x103cc50b8405a0070001166b20e85c02007003d0081e01874200070001033340e85c4a007000783217081ec1a007000103c19bb0742e0070001032170e0884a0070009c08420c8740200700010321708004240070009c081e0c874820070001032070b841fa00700020081e0c8742e0a7002d83c195a85c02007002743c190385d460070001032070b804002e70012c083f0e85c20007
  | 7, 3, 8 => 0x640e17080941a00700294321d0b842f6007000103c190e85ef4007000103c190e85ef2007000107e1d0b8405a007000103c190e85ef000700011743f5c85c2000700078761d0b8401a0070001032070b840280070012c08190385c020070009c081e0c91020437000103c19bb8742000700010c0192205c2000700010321d0b8e802007000103c3e0b8405a007002d8c0195a85c20007
  | 7, 3, 9 => 0x78327f0b8141a00700010321dbe8404a0070009c081e5d2e42000700020081e0c8749a107000103c190e85cd40070001084190385c205a7000103c9e0385d5c00700010321d0b841e17c700020081e0c85c02227
  | 8, 0, 0 => 0x103c190e85c28007000103c190ea0020007020643a17080704a00802078327f0b84044008530103c190e85c0200825878321d0b8401a00802078321d0ba8c020080207afe190e85c20008020643a171d0404a008000103c7d0e85c200070207833340e85c2000802078321d0b842fc0080207832170807044008024ec3c190e85c20008020794a190e85c38008020783a17080885a008
  | 8, 0, 1 => 0x2078321d0b9c03800802078332b0385c20008020643a17080966400802078321d0bab800578020799a190385c20008040103c190e85c200180207832c80e85c02008021083c190705c20008020643a1708095c40084e878321d0b8401a00802064fe1d0b8404a00800020081e0c8742e1c70f0643a17080b41a008000103c190385c020070207c3c190e85c38008000103c190e85ce0577
  | 8, 0, 2 => 0x204e040f0643a10702078321d0b84250008138103e1e0c87420008041b4081e0c8742e108530794a190e85c2000802078321d0b841c0008000103c190e85d94007368103c190e85ca600802078336a0e85c200080207832070b8404a008020793c190b84044008020785e190e85c38008000103c190e8410c00702078321d0b841d000800011061e0c874200075b0103c190385c20008
  | 8, 0, 3 => 0x2078321d0b8429800802078321d0b87000da80207833800e85c2000802078321d0b870005a8138103c190e9c02000818078321d0b8401a00802078321d0b8040a008020644c1d0b8404a00802078321d0b8428c00802078321d0b841e000802278321d0b8404a008040103c190e85c02008020643a170809400438020794a1d0b8405a0080207832070b8401a008040103c190e85c20228
  | 8, 0, 4 => 0x8190385c02006138103c190e840005a80260c3c190e85c20008020783a17380405a00804013041e0c8742e1080f0643a17080701a008530103c190b840440080207832170828c4400802078324a0385c20008258103c2f0e85c20008c08103c190e85c2000800020081e0e85c202d70207974190e85c420088389c081e0c874200080207c3c1d0b8405a008138103c2f0c87420008
  | 8, 0, 5 => 0x207832440385c20008040103ca50c8742e108138103c190e84000698026183c190e85c20008000103c190b840f6007025583c190e85c200080f0643a17080370a008c20103c190e85c2000853010321d0b8404a008020643a170828c4a008023f8321d0b8404a00802078321d0b840420080f064fe1d0b8401a008020785e1d0b8405a008021083c190385c200080207c321d0b84002008
  | 8, 0, 6 => 0x368103c190e85c02008020783a17080b4005a802078321d0b8704a0080207a06190e85c200080207832070b8400057802078321d0b8430e008002994a190e85c20007000103d040e85c200070207832b20385c200080001032070b8404a0070207974190385c200080207c3c190105c200085b0103c190e85c380080207833550e85c38008000103c3b0e85c2000702078321d0b8e84a008
  | 8, 0, 7 => 0x2078321d0b842160080f278321d0b8401a00802078321d0b8405600802078321d0b842b600802078321d0b804340080f0643a170803400438040103c190ee202e10802078321d0b84052008040103e1e0c8742e10802078321d0b8701a00802078321d0b804440080207832070b8415c008021083c190e85c140080009c081e0c87402007040103ca00c8742e108000103c193f85c0a007
  | 8, 0, 8 => 0x207a26190e85c2000802078321d0b84318008040103c2f0c8742e10804010321d0b8404a008000103c190e85d0a007138103c190e8404a0085b0103c190e85c82008040103c190e85ce01080262c3c190e85c200085b09c081e0c87420008000103c1d398405a0070f0643a1708037140080207b12190e85c20008040103c190b840440084e8103c190e85d5c0080207832070b840006c8
  | 8, 0, 9 => 0x5b0103c1d0b8405a0080207832c50e85c200089509c081e0c87420008022cc3c190e85c5200802078321d0b840140080207a2e190e85c2000802078324a0e85c3800802078321db385c200080207833150e85c2000802078321d0b8420400802078321d0b841b6008c70103c190e85c20008020643a17080144a0085301084190e85c200080207b1a190e85c20008000103c1d0b8045a007
  | 8, 0, 10 => 0x20783a17080b41a008020794a190e85c0200800010321d0b8e84a007000103c199a0742e007000103c190b8704400702078321d0b9c00a008022cc3c190385c2000853078321d0b8401a008020783a17080b44a008021083c190e85c3800802078321d0b842f6008c78103c190e85c200080207a36190e85c200080207832b70e85c200080001084190385c20007000103c198e07420007
  | 8, 0, 11 => 0x13810841e0c874200080207833920e85c20008020643a17080044a00802078321d0b870005780207832070b840002e8c88103c190e85c200080207832b20e85c3800800010321d0b8704a0070207974190e85c380080007832070b8401a007c80103c190e85c2000802078321d0b8417c0080001032b20385c20007020643a17080957a0080207832440e85c380080207832170800444008
  | 8, 0, 12 => 0x2078321d0b870006c8138103c19220742000802078321d0b84016008022e87e190e85c20008530103c190e85d0a0080207833260e85c20008258103c190385c2000800020081e0c8742e01702078327f0e85c00578020783a17080b6fc0080009c081e0c8404400702078321d0b8e8200080207c3c190e85c02008022cc3cb20e85c2000802078321d0bab838008368103c190b84044008
  | 8, 0, 13 => 0x20783a17080b7280080009c081e01874200070264c3c190e85c200080207832260b8404a0084e8103c190385c200080207832070b8405a008138103c190e84000578042d8081e0c8742e108020643a17080884a008138103c19590742000802078321d0b9c002008000103c2f0e85c202e70009c08190e8404a007138103cba0c8742000836810321d0b8404a0084d09c081e0c87420008
  | 8, 0, 14 => 0x40103c190e85c200d802078321d0b8426400802078321d0b80490008000103c17080885a00702078321d0385c38008258103cb20e85c20008258103cba0e85c200080f0643a17080141a0080207b2c190e85c20008ca8103c190e85c20008040103c190e85c20258021083c1d0b8405a008138103c190e8415c00802078321d0b8430a008020785e190e85c0200804078321d0b8401a008
  | 8, 0, 15 => 0x22cc3c190e85c38008020783a17080b40057802108321d0b8400200802078321d0b804005a802078321d0b8428400802078321d0b840820080f0643a170803401988000103a17080b44a007000103c190705c2000702079741d0b8405a0080265c3c190e85c20008138103c190ea04200080207892190e85c02008258103c1d0b8415c00802078881d0b8405a00802078321d0b80400378
  | 8, 1, 0 => 0x78321d0b8701a007b80103c190e85c20008002d83c195a85c20007020783a17080b4006c8138103c190e8413200802078321d0b843140080207b36190e85c20008020c03c190385c2000802078321d5c85c38008022cc3c191f05c200080207832260e85c20008020794a190b84044008138103c190e81c20008020643a1708095fa00802078321708088019a802078321d0b84332008
  | 8, 1, 1 => 0x258103c190e85c3800804010841e0c8742e10802078321d0ba8c0057802078321708088f6008138103c190e8410c00813811661e0c87420008000103c190e85c420070207a86190e85c2000802294321d0b8404a008000103e190e85c020070001166b20e85c2000702079f6190e85c200080f0643a17080041a008520103c190e85c2000802078321d0b870002e8040103c19250742e108
  | 8, 1, 2 => 0xb78103c190e85c20008138103c190e840002e85b0103c190e85c020080001032260b8404a0070f0643a17080881a0080009c3c190e8401a007040103c19220742e10836878321d0b8401a008ce8103c190e85c20008138103c190eae4200080207832070b84038008020783a070b8405a00800020081e0c85c202270207b38190e85c200080230c3c190e85c200080207c3c190b84044008
  | 8, 1, 3 => 0x103c190e85c5200702078321d0bb6c38008020785e190b8404400802078321d0b8044a0085b010c0190e85c20008040103c19590742e10802078321d0b842e20080207832060e85c2000802079fc190e85c200080002008190e85c20257040103cba0c8742e1084e8103c190e85c38008020783217380404400802078327f0385c2000802078321d0b8705a0080207c321d0b8404a008
  | 8, 1, 4 => 0x207832c80e85c200080d8103c190e85c02008000783a17080b41a00702078321d0b840a6008020bc321d0b8404a008000103c190187420007020643a17380404a00802078321d0b8e002008000103c190e85c5600702078321d0b8041a008040103c190e85c20ae84e8103c193f8742e0082589c081e0c87420008020643a070b84002008022cc3c1d0b8405a00802078321d5885c20008
  | 8, 1, 5 => 0x12c3c4a0e85c20007020c03c190e85c38008020787e190e85c20008258103c1d0b8405a008ad09c081e0c87420008026803c190e85c200080001060190385c20007020793c190385c20008040103c19cf8742e108cf0103c190e85c2000802078321708088005a802078fa190e85c2000813a74081e0c87420008138103c190e8405a0087b0103c190e85c2000802078321d5a85c38008
  | 8, 1, 6 => 0x20783a17080b401a184e8103c1d0b8405a008023383c190e85c2000802064fe060e85c200082107822190e85c20008560103c190e85c2000802078321d0b842c800802078321d0b841980084e878321d0b841460080232c3c190e85c20008000103c190e85c1400702078324a0e85c02008020643a1708094005a802078321d0bab80a0080207a9c190e85c20008040103c190e81c2e108
  | 8, 1, 7 => 0x203c190e85c200d70207832070b8414600800010321d0b8044a0070207974190e85c0200802078327f0e85c380080001032060e85c200070f878321d0b8401a008040103c190eae42e108d10103c190e85c20008020793c1d0b8415c0080207832440e85c0200813810601e0c87420008000103c190e93420007000103c190b8044400704011661e0c8742e108021083c190e85c02008
  | 8, 1, 8 => 0x20795e190e85c2000802078321d0b8055c0080f0643a170803746008020783217080884a008023643c190e85c200080207832440b8400a0080207832b10385c20008020643a1708094017c8000103c190e85c7400702078321d0b80400578000103c190b84024007020783ab50b8405a008770103c190e85c200080207832b20e85c02008530103c190385c200085b0103c190b84044008
  | 8, 1, 9 => 0x2078321d0b842b8008000103c191f05c20007000103c196285c20007138103c193f87420008026903c190e85c200080f0bc321d0b8401a00802078321d0b804006c8020c03c1d0b8405a008138103c190e84038008020783217080881a0080412c081e0c8742e1085b010321d0b8404a0080f0643a17380401a008138103c330c8742000802294321d0385c20008000103c190e85c16007
  | 8, 1, 10 => 0x2079f6190e85c38008020783a17080705a00802078321d0b841920080f0643a1708034005a802078321d0385c0200871810321d0b8404a0087a09c081e0c87420008040103c190e85c218c8023a43c190e85c20008020793c190e85c38008000107e190e85c2000704274081e0c8742e10802078321d0b87000438040103c190e85c202d802078321d0be9420008020643a17080941a008
  | 8, 1, 11 => 0x26a03c190e85c20008021083c190b84044008138103c9e0c874200080207b4e190e85c20008022cc3c190e85c020080230c3c190e85c38008138103c190e84000438000103c192205c20437040103c190ead42e10802078fe1d0b8405a0080001084190e85c02007000103c190e85c82007040103c190385c200080207833a60e85c2000802078324a0b8404400802078321d0b842c4008
  | 8, 1, 12 => 0x207974190b8404400802078321d0b804002e8770103c190385c20008530103c190e85c3800802078321d0ba8c3800802108321d0b8404a00800078321d0b8041a007025d43c190e85c200080207832440b8404400804010601e0c8742e108000103cba5c85c200070207a08190e85c2000802078321d5c85c0200802078321d0b842e400802078321d0b840d400802064941d0b8404a008
  | 8, 1, 13 => 0x2065641d0b8404a0080207833a90e85c20008022e8321d0b8404a008000103c190385c3800702078321d0b9c02057802078321d0b84028008258103c190e85c020085b078321d0b8401a008020783217082b844008020793c1d0b8405a008020783a17080b40043802064881d0b8404a008020783a17080b73200802078321708088005780207832b20b84044008000103217080884a007
  | 8, 1, 14 => 0x2078321d0b84358008000103c650c874200074e8103c190e85c02008040103c193f8742e10802078321d0b8045a008d58103c190e85c200085309c081e0c87420008020643a17082b84a0080f0643a1708037540087b0103c190e85c38008021083c190e85c205a802078321708088006c8040103c190e85c201c80f0643a17080941a008020643a1708094005780207832070b84002008
  | 8, 1, 15 => 0x20783a170828c5a008040103c190e85c38008000103c190e85ca6007000103c191305c2000702078321d0b840f600802078321d0bb28200080207b5e190e85c200080009c081e0c81c200070207940190e85c2000802078321dd705c20008368103c190385c20008020643a1708094006c8000103c190105c200070207832170808b5a00800010321d0385c02007020643a17083c04a008
  | 8, 2, 0 => 0x1b43c190e85c206c7000103c070b8405a007020c03c190e85c02008021083c3b0e85c20008040103c9e0c8742e10802078321d0bec020008022cc3c190b8404400802078321d0b871f400802078c0190e85c20008022a03c190e85c2000802078333d0e85c20008020643a070b8404a008000103c192a85c20007530103c1d0b8405a00802078321d0b8143800802078321d5a85c02008
  | 8, 2, 1 => 0x1032070b8400200702078321d0b8041600802078321dd905c20008020643ab90b8404a0080f064881d0b8401a0080207892190e85c20008138103c190e8400a0080207832170808b0e00802078321708088002e8000783217080881a007022cc321d0b8404a008020783a17080b7620080409c081e0c8742000821078321d0b8401a008002743c190e85d4600702078321d0b872a8008
  | 8, 2, 2 => 0x207832170808b6800802078327f0e85c02008040103c1d0b8405a0080f0643a17082b81a008138103c190187420008020794a190385c2000802078321d0b843660080f0643a17080340057802078321d0b80438008020643a1708094002e80001084190e85c205a7000103c9e0e85d5c0070f065641d0b8401a008258103c190b84044008000643a17080941a0070f2e8321d0b8401a008
  | 8, 2, 3 => 0x2079ee190e85c200080207b6c190e85c200080009c081e0c874380078d0103c190e85c20008368103c190e85c38008530103c192a85c200080207833b50e85c200084e8103c190b8404400802108321d0385c20008022ec3c190e85c20008000103c190e9cc20007020783a17080145a008020783217080885a00804298081e0c8742e108040103c190e85c20a3825810321d0b8404a008
  | 8, 2, 4 => 0x207832070b9c0200080207833550e85c200080f0643a070b8401a008020799a190e85c2000800010c0190e85c200070001150190e85c2000702065641d0385c2000802078321d0b8058e0084e810321d0b8404a00800020081e0c81c2e107020643a17080b44a008138103c190e840020080007822190e85c2000702078327f0b8400a0080207c3c190385c2000802078321d0b87044008
  | 8, 2, 5 => 0x2078321d0b8410a008138103c190e84044008000103c1d0b8705a007dc8103c190e85c2000802078321d0b871ea008020785e190385c20008dc0103c190e85c20008139b4081e0c87420008020793c190e85c0200802078321d0ba8c0a00802078321d0b870d400802078321d0b80400438020785e190e85c5600802078321d0b8436e00802078332b0e85c20008020c03c190e85c28008
  | 8, 2, 6 => 0x207832070b840005a80d8103c190e85c200085b0103c192205c20008020c0321d0b8404a008024e43c190e85c200080f0643ab90b8401a008040103c190e85c2005800000081e0187420006718103c190e85c2000802078321d0b8407000859878321d0b8401a008020783a17080045a008020c03c190b84044008026e83c190e85c20008020643ab50b8404a0084e8103c190e85ce0008
  | 8, 2, 7 => 0x9c081e0e8405a0070f0643a1708034002e8000114a190385c20007368103c1d0b8405a00802078321d0beec20008000103c190e85cd4007
  | 9, 0, 0 => 0x258103c190e85c2000802078321d0b840002e800078321d0b8401a00702078321d5c85c20008022cc3c190e85c2000802078321d0385c2000802078321d0b840006c802078321d0b8415c00802078321d0b840005780207832b20e85c2000800010321d0b8404a0070207974190e85c200080207832440e85c20008000103c190b84044007021083c190e85c2000802078324a0e85c20008
  | 9, 0, 1 => 0x368103c190e85c2000802078321d0b84002008000103c190e85c3800702078321d0b8400a008040103c190e85c20008000103c190385c20007530103c190e85c2000802078321d0b84146008020793c190e85c2000802078321d0b8400043802078327f0e85c2000802078321d0b84038008020c03c190e85c2000802078321d5a85c200084e8103c190e85c2000802078321d0b8405a008
  | 9, 0, 2 => 0x2078321d0b8401a00802078321d0b8404a0085b0103c190e85c20008000103c190e85c0200702078321d0b840005a8020785e190e85c2000802078321d0b9c02000800020081e0c8742e1070207c3c190e85c20008020794a190e85c20008000103c1d0b8405a00702078321d0b840440080009c081e0c87420007
  | 10, 0, 0 => 0x103c190e85c20007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xe0f8000000000000000003e07f81f9fe600000007380000007f9ff0000001c0e6000003300cc0e01cd8000000000007fffffffffe00000000000000000fc00fffc0001f007fc1f00e0730000019806607c0ffc0701cc0000000e70000000e73cc07ffffffffff80000000000000000
  | 0, 1 => 0xe000fcf80001f007fc1f00f87f8000000000007c0ff03ffffffffffc0000000000ffffff800000000007e0078700000f803fe3f8cfffffffc63ffffffc630cfe380e6e673640738000000739e603ffffffffffc0ffc000ffff83fe0000000000007ffffffffffffffff
  | 0, 2 => 0xe7c003e3ce3e0f0e3c301f7c7e00000000001f801e1c00003e00fc00000000003f00000000007c0000e039b81cc001ce6601981ce79b000000000000e000f0e00001f007e3e0ffffffffffffffffff83f00fc00000000003fffc0000000000000e039b99cd901ce666d995ce79b2
  | 0, 3 => 0xffffff339b2ffffccdb32bffffe5fffff000001fffe0000007ffff0383e01f0ff000003fc0ff0f81ffe71fc6466326fe31999266a31864d1c073000000fffffffffff9cf3000000000000007380000000000003fc001ff0003f003fff000ffe01ff07c000000000000000001f03fc0
  | 0, 4 => 0xe7c003e3cffffffffffc1f7c7fc1f00fffffe0001fffffffc0fffc00001fffffc0003ffffff00001f8e039b99cd900000000001ce4000e0f8000000000000000003e07f803e0ff07807ffffe01f80783f000c70001cce6000003336cc0e73cd90e03980000001ce0000001ce7980
  | 0, 5 => 0xffffffffffffc00fffc003ff807ffe000ff80000000000000000000003ffe00fffc0ffc000fff001fe0007ffc01ffffe007ffe000003fc01c0737339b20000ccd80039c8065c1f00f8000000000000007c0ff00701cdcc00000e73336000e73cd900000381cc001ce6601981c039b0
  | 0, 6 => 0x1c0730000000000000000000000000000000001f801e1f80003e00ff83e000000000003fc0000f81ffe01806787cc6fe31e61398bc1b9b100e7c000000ffff00000001f7c01c1ff8000001fffe0000007feff00700000000000000000000e73cc07fffffe1fe07fffff81fe1fffffc
  | 0, 7 => 0xfff80000000fc000000003ffff81c1f00f800000001fe00007c0fff3ffffe0000000003ffffff00001ff07c00000007e000000001ffbfc0ff0007fc000fc000000003ff8000380e6fffffe0739fffffff39e6fc73e33cc1934018f336335e723397ffffffffff81ce0000001ce7980
  | 0, 8 => 0x1f07f83c03f0000ff03fc01f8007c1f00e0000000019800007c0ffc000000000003f003fff00007c01ffffffffffff80007f81fe1f03ffce0f807c3fc000000000000000001ffffffffffffffe0000007ffff0000001c0e6000e73336ccae01cd80f83fc1e01fffffffffffe0fc03f
  | 0, 9 => 0xe3f8c8cc64d039cccdb328630c9bc00fff8007e07fffe0007fc000f0039f000f8f38ff3f3efce07df1f807ffc01fff81ffffffffe003fffff0007fc000fffffffffffff807e00000000001f801fff8000000003fc1cdff0003fe73fff000fffcdf8e00000000000000000001ce4000
  | 0, 10 => 0x1c0737339b200000000000000001c1ff8f87ff80000000000000000383e000000000003fc0ff0f81fe00073e001f1e00007f81fe0003e3c1c0737339b2039cccdb32800000001cf8007c79fffe00000003ef80383e000000000000000000f81fe00e03980000001ce0000000000000
  | 0, 11 => 0xff03fc0000001fffff007c7800000000000000000039f000f8f3ffffc38f0c07df1ffe7c000000000000000001fe7fc01c073000000000000000039c8001fffff0000000000000000000000070001c0e6000003300cc0e73cd87ffffffffff80007ffffffffffff
  | 0, 12 => 0x7fffffffff000000000007e380e6e67365f8c666499a8c61934039f000f8f3ff83ffff0c07df1f8e03980000001ce0000001ce7980000707039b0039cccdb32b9c7365c1f0000000007380000007c0ff0383e01f0ff000003fc0ff0001f1e707c00000007fff8000001f03fc0
  | 0, 13 => 0x1c0737339b2039ccc033039cf361c7f19e67365f8c799b6650c619cbfffffffffffffffffffff00000000000000000000000000000000001c073003830039cccdb32b9cf365c7f19000001f8c60000000c61900039f000f8f00000000000000000707c001e01f8000007e01ff03fc3
  | 0, 14 => 0xe0f80003e000000ff03fc3e07ff9fe000ff800007fe0007ff800ff0383e01f0ff000003300cc0f81ff80e039b9800001ce0000001ce798000fff803fffe3fff0e3ffc1f7ffe380e6e67364073800000000000000c033fffffff18fffffff00c01ffffffffffff81ce666d995ce79b2
  | 0, 15 => 0xfcff37f3ff2039cffdbfebfcfffdc7f19198c9bf8c7ffffff8c619fffc001ff0003f003fff000ffe01ffffffc0000001ce0000001fe7fc01f07f800000ffff00000001f800001c00e07f000001fe07f8700fef383e000000000003300cc0f81fe00e03980000001ce666c001ce79b2
  | 1, 0 => 0x1c073000000039c00000039cf301fe307ff838600000000007c10700701cc0000000e73336ccae73cc00073e001f1e71fe7871e180fbe3f00e7c003e3cfffff0e3c301f7c7fc1f00f87f81fffe01f80783f000c0380000f8000003fc0ff0001f1e0073e001f1e71f07871e180fbe3f
  | 1, 1 => 0xfffff800000ffff00000001f7c00380e600000007380000007f9ff03fc00000fffff000000fffffe00000000381cc000007f81fe1c039b000000000000039c00000038073000000000000000000000007fffffc00000000003fffffc0ff000000071fc647e33ffe3199fe67e31864f
  | 1, 2 => 0x1c0737339b20000ccd80001c0064380e6198c9a073866499af39e6347c1fe3f19fffffccff33f07e007f07c0381cc000000000001f03fc01ce7f733fbe00000000000000000380e6e67364073999b665038e0cbfc001ff0003f003fc0000ffe01e00000381cc00000666d981ce39b2
  | 1, 3 => 0xe7c003e3cfffff0ffc3c1f7c7ffe0e6fff365ff39fffe657ffe6fc701cdcce6cbffffffffffe73cd90e039b8000001ce6600001ce79b0e3f8cfffffffc633324cd4630cfe39cfee67f7dfffffffffff3ffefc001c000e0c00e73336cca071c190e73f8000007fff8000001cfff80
  | 1, 4 => 0xe3f800cc640fc003324cc0630c9bfffff000001fffffffffffffff0000000000003fffc0000000000000e039b99cd97fffffffffe00000000000000000039cccdb3280000003e0ffe7f37e073999b66573fe6cc00000000003ffffffffff00001f800000000007fff8000001ffffc0
  | 1, 5 => 0xff0737ff9b2fc00fffc003ff807e38000e60000000199b00073900c8701cdcc00000e73336ccae73cd9700003e00007fffffffffff0003c00000000000039cccdb32b807301c1f00ffff800001fffff87c0ffff83e01f3ff340003fc9ff5f81ffefffffc000007fff8000001ffffc0
  | 1, 6 => 0xfffffffffff039cffdbfebfcfffdc1f00f87f81fffffffffffc0fff0000000000000003fc0ff00000007ffffc06006ffff801200bffffc1fffffffc000fffffffc003fffffffe000000001f8000000007ff0003ffffffffffc0000000000f81fe00e039bffcd901ce7fff995ce79bf
  | 1, 7 => 0x1c0737339b20000ccd80000000000601901801bf8c6004802806000400001f0ff000003fc0ff000001e71fc6466326ffff9993ffe31bfcde0f807c3fc0ffffff03fc3e07ff9fff00ffff81f801fffff87ffffff80001f000000003fc0000f8001e7e7f98000007fff8000001fe7fc0
  | 1, 8 => 0x3807301c1f00180c81f8c666499a8c0193383e01f0ff000003fc0ff0f81ffe71fc6466326fe31801200a31864dfffff8cc64dffff3324cd7ffff9a3e0ff07807ffffe00000003f0003ffffe000003f000000000ffffe07f8000000007e007ffe001ffc03f
  | 1, 9 => 0xe3f8c8cc64dfc00332400063001bfffffff8001fffe0000007ffff03ffe01ff0003f003fff000ffffff800000663268000199266a00000dfffff800000ffffccdb32bffff80380e6e67364073999b665739e6c8000000000000ffc000fff001fe07e7f9be1fe001ce7f81fe1fe7ffc
  | 1, 10 => 0xfffffffffff00000000003ffff803e0ff000001fffe01f80783f0003fc001ff0003f18ffff335ffe01f8073e001f1e71f07fffffe0fbe3fff183ffc1c3fc00fffc003ff83fe38000e60000000199b000739e6cb8fe32331937f18ffc9ff518c3268e039b99cc001ce666d981ce79b2
  | 1, 11 => 0xfff80000000ffff0000003ffff80380e6e6736407ff99b7fff39ffcbffffe0f00fffffc000000ffffe18f83fc1e01fffff807e01e0fc003ffffffffffffc633324cd4630c9bc7f19198c9a00000000000000003fffffcce6cbfffc000000ffffe07f8398000007fff8000001fff980
  | 1, 12 => 0xfff803fffe3e0f0e3c301f7c7fc7f19198c9bf8c666499a8c6193400001fffffc0003ffffff00001f80700001f007e007ffffe00fbe3f000007fffffffffffffffc00007e000000000000001ffffff800000003ffe00ffff8f83c38f0c07dfff800000000007e31999266a31864d
  | 1, 13 => 0x1c073000000039cccdb328000001c1f00000001fffffffffffc0ff0383e01fcffc80003ff6ffaf81fff000003f9ff900007fedff400003efffff800000ffff0000003e07f8001fff007ffe07fe0007ff800ff03fffffc0e603ffff300cc0fffff80000000000000007fffffe00003f
  | 1, 14 => 0xff0007ff980fc00ffff303fff37fc7f19198c9bffffffffff8c6193400000000003f18ccc93350000007ffffc01f1e7fffffffffffffffffffff83c03fffff0000003ffff803e0ffe7f37e073999b665739e6c8701cdcfe6fc0e7333fccfe73cd9fffffffffff80007fffffe00003f
  | 1, 15 => 0xe7c003e3ce3fff0e3ffc1f7ffffe000fffffff801fffffffff00fc00001ff00000003fff00000001ff07c006032000001980661f03fccfff8cffc64dfc63fffccd7ff8cffc6000198001f8006648000c6003400001fffffc0003ffffff00001f80000381cc001ce666d994000000
  | 2, 0 => 0xe0ffc7c3ffcfffffffffffff7ffe380e6e673640739fffffff39e6fc039f000ffff8f83c38fff07df1fff8003fe0007e007ffffe1ffc03fff073000000ff9c0000003fff3000000000000000000000007fffffc701cdc0e6000e70000000e73cc07ffffc000007fff8000001ffc000
  | 2, 1 => 0xfffff800000fffffffc003ffffffc7f19000001f8c666499a8c61900039f000f8f3ffffffffff07df1f807fe001ffe71f07871ff80fbfff0000003c03f000000fc03c00000601cfe007f7dc7f9e1c7e703efefc701cdccfffc0e73336fffe73cd90f83fc1e0007fff807e0000fc003
  | 2, 2 => 0xfffffffffffffff0000000000000380e6e67365ff39fffe6573fe6ffffffe000003f000000000ffe0007ffffc7e33ffe31999266a3fc64fff000000000ffff0000003ff800000000ffff800001fffff800000fc00001f0ff000003ffffff00001e7f8c1ffe0e18000078e1e7f041c0
  | 2, 3 => 0x1c07ff339bf03ffccdb33f9cf364380e60000000739980660739e60383e01f0fffc0003fc0ffff81ffe0073e001f1e71f07ff1ff80fbe3ffff807c3fc0fc00ff03fc3fffff800000e07301fffffffffff00e6c3fc60fff070c700c0c1031f820e071fc6466326fe31999266a31864d
  | 2, 4 => 0xe0f80000000fc000000003e07f81ffffffffffff8000000007ff0000701cdcce6c80e73ff6ffaff3fff7f8003fe0007e007ffffffffc03f00fff803e3ce3fff0e3c301f7ffe380e6e67364073999b665739e600701cdcce6c80fff336fffe73cd90e039b99cd901ce666c001ce79b2
  | 2, 5 => 0xffff3000000ff9c0000003ffff81c1f00f87f81f801fffff87fefffc001c000e0c3fe73fffcca07dc1fff8003e00007e007f80001ffc03cfcff37339b2039cccdb32bfcffe5fffffffffffffffffffff83ef8ff83e01fffffc0003fc0ff0f81fff8f83fc1e01f800000000000fc003
  | 2, 6 => 0x1c000733980039cccdb32b9cf365c7f1919fffff8c6664fff8c61934701cdcce6c80003336cc0e73cd90e039b99cd901ce7fedff5ce79b2fffff8cc64dffff0000003ffff8000000e67364000199b66500000cb80001f00003f003fff000ffc01f8e039bfffff81ce666d995ce79b2
  | 2, 7 => 0xfffff80003fffff000003fffff8001cf8007c79c7ffe1c7ff83ef8fff3e01fcff000003ff6ff0ff3fff7fffffffffffe007ffe0000f803fffffff30000ffffccd8003ffffe4380e6fe7fe40739ffb7fd739e6fbffffff0ff03fffc000000ffffe0007ffc01fff81ff800001e003fc0
  | 2, 8 => 0xe7c003e3cffe3f3e7cf41f7c7fc7f19198c9a00000000000c619378fe32331937f18ccc9335ffffff8073e0000007ffffffe0000fbe3ffffff800000ffff000000000000000000007ffe00000007ff8000000701cdcce6c80e73ffffffe73cd9707c03e1fe000007fffffff03ffc
  | 2, 9 => 0xffffff03fc0000000380e6000001fffe000000739e600701cdfffffc0e73336ccae73cdf8003fc0001f81ff800001e0000001c0737339b2039cccdb32b807361c1f00fffffe0001fe07f87c0fff3fc001ff0003f003ffffffffe01f8073e001f1e7ffff87fe1e0ffe3f
  | 2, 10 => 0x1c000730000fc00fffc0039f807ffffffffffffffff99b6657ffffcb8fe33f3ff37f18ffc9ff5f8dffef07c00603200000198066030064ce3f8cfcffcd0000ff03fc3e07ff9c7f19198c9bf8c666499a8000000701cc0000000e73336000e73cc00073e001f1e01ff8001ffe003e00
  | 2, 11 => 0xe3f8c8c0640fc633300cc0630c99c1f00f87f800001fffffffc0fffc701cdcce6c80e73336ccae720197ffffffffff81ce666d99400000000000000000ffff00fc03c1f8007ffcf8fffc79ffffffffffffff8fc03ff200f9f78f8fc38f3d07df3f807ffc01fff81ff8000000003fc0
  | 2, 12 => 0xfffff80000000000000003e07f81fe000ff8001f801fff80003e00fc001fffffffc0fffffffff00001f807ffc01fff80000000000003fc0e3fff8cc67fffff3324cfc630c9bffffffffffe000199b00073900c8701cdcc00000003336000e720190e039b99cd901ce666d995ffffff
  | 2, 13 => 0xff0737ff9b2ffffffffffffff37e380e60000000739fe07f8739e60070001cce6000003336000e720190e039b81cc001ce666d995ce79b01f07fffffff0000ffffffc1f807fc1f00f87f800739ffb7fd7c0fff3fc60fff070c707c007003f820e07f8c1ffe0e18e0f878e1e7f041c0
  | 2, 14 => 0xe7c003e3cfc00fffc0001f007e380e60000000738000000739e603ffffffffffffffffc0ff0fffffe0f83fc180197fff806c0140fc00200e7f803e3fe3fff0e3c3c1f7c7ffffff0000000738000000739e60003e32001934018c0003350003207f8003fe0007fffffffffe000000
  | 2, 15 => 0xff0737339b2ff9cccdb32bfff364000e60073640738000665000e600039f000f8f38f83ffffff07df1f800003fffff80000000000000000000007fffff0000000000000007fc7f19198c9bf8c60000000c6190000001c0e6000003336cc0e01cd871fc64660007e31999200031864d
  | 3, 0 => 0x1c073030032039c00d80281c8005ffffffff365fffffffe657fffffc701cdcce6c80000000000e73cd97ffffc000007fffffffffe000000ffffffc0000ffffff00003fffff800000000001ffffffffff8000003fc000000003ffffffffffffe0007e039bf9cd901ce7fed995fe79be
  | 3, 1 => 0x1c000730000fffffffffff9c8065fff00ffff81fffffffffffffffffffe01ffff03f003fff000ffe01f8000000000001ce666d995ce79b2fffff800000fffffffc003ffff81fffff00000000000000007ffff0383e01f0ff03f003fffff0f81ffe0000000000000007f81fe1f03ffc
  | 3, 2 => 0xfffff800000ffffff03fc3ffff81fffffff8001f801fff8007ff00fffffffcce6cbfffffffffffffff90000000000001ff8001ffe0000001c0737339b2ffffccdb32b9cf365ffffffffffff801fff8000000003ffffffffffffffffffffff81ffe7fffffffffffffffffffffffc03f
  | 3, 3 => 0xfc00fffc003ff807fffffffffffffffffffffff39e6cbf3fcdfcffcbffffffffffff3fff7ffffffffffffce7fff995fff9bf1c0737339b2ff9cffff32b9cf3643e0ff07807e0000000000000000003ffe0000000ffc000000001fe07ffffffffff80000000000000000
  | 3, 4 => 0xff0007fc000ff9cffff32bff807ffff00ffff800001fe07f87c0fff3f3fcdfcffc80e73336ccae73cd97ffffffffe07ffffffffe1ffffffe0f807c3fc000000000003e07ff9fffffff8001ffffffffffffffffc03ffe00fffc00000000000000007ffffff9ff97fffffedff5fffffe
  | 3, 5 => 0xffffffffffffc00fffffc3ffffffffffffffffe0001fe07f8000000000000000003fffc03f00f0000000e039b99cd900006601981c039b0ffffffffffffffffffffffffff81fe000ff800000000000007ff00fff3fcdfcffc80003fc0ff0f81ffe7f8003fe0007ffffffe001ffc03f
  | 3, 6 => 0x1c000730000039cccdb32b9c8065fffe6ffffe5ff39fffffd7ffffffffffff0ff000003fc0ff0f81ffe0f80001e0007e00007e0000fc003fffffffffff0000cc03303807361ffffffffffe0001fe00007c000f003e0000ff000000000ff0001fe07f839bffcd901ce666d995ce79b2
  | 3, 7 => 0xffffff339b2039cccdb32b9cf365ffffffffffffffffff8007ffffff83e01f0ff03ffffffffff0000007fffffe1fe07fffffffffffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8f9120108048a55501543e57fa9f9fe6402100df7aaa92a87fbff50a0a45c0e6000213300cc0e11cd8494a56552b5ffffffffffea454c0d74245fca14fd08fffc001ff947fd1f22e07300914bba06e87caffd0f0bcc8042009e71112440e73cc87ffffffffffc929555b55f09212b
  | 0, 1 => 0x55424574a14e508fcf8001bf947fd1f22f87f80914bfe07f87cafff1b5ad4d56a500000000000add59feba120aa50a7e847af4000ffca3fc3d0cdfef7fd863bbb6efc630cde785e6e673644f3999b665739e6c8a2f6e80d7ac0bdc000fff801ae00000000000036d6aaa4aa0f6ded4
  | 0, 2 => 0x45e7c157e3ce3e0f0e3c30bf7c7fae848bf9429fa11fff8003ff28ff5d0917f2853f423fff0007fe51f9e179b81cc013ce6625981ce79b055424154a14e508f4e8001bf947e2e0ddbfdeff6eb555fd5783500ae4a52b2a95afffffffffff522a601e179b99cd913ce666d995ce79b2
  | 0, 3 => 0xffffff339b2ffffdddb76bffffedfffff402101fffeaa92a87ffff53a3e45f0ff012297fc0ff0f95ffe61e86466326ec31999266a31864dbebfbeab5ebfffffffffffdcfba0200840000004f388892202114203fd091ff2853f423fff000ffe51ff47c8b41ae02452ff81fe1f2bfd4
  | 0, 4 => 0xd7f7edfff7fffffffffffdfffdffd1f22fffffe914bff6ffffcafffc000017fbdfc0002aadaaf0000159e179b99cd9138c666d115ce6932fafdbeab5ebdaf7ffb7fffe57fa82e0dd07807f6eb401f807835000cf0ac5cce6409633336cc0e73cd95f5fdf55af5dbef777fddfce7990
  | 0, 5 => 0xfffffffffffff5afffeabfffd67ffe848ff9429200155680042400ac02f6e00d7ac0bdc000fff001ae049148a548407e847ffe000a461003c2f37339b22718ccda22b9cd265d1f22f83500914bfe02a87cafff0f0bcdcc62409e73336440e73cd91c169b81cc013ce6625981c679b0
  | 0, 6 => 0x3c2f320108002100000002104200ae8482f9429ea11e1f80017f28ffa3e45f06a012297fc0550f95ffe1594ef87cc6c863661398bc339b1d7f7e801000ffff5549541fffda9fffff402101fffeaa92a87ffff50f0ac48042009631112440e73cc87fffffe1fe07fffffa5fe1fffffc
  | 0, 7 => 0xfffb5201080fdad5549543ffffa9d1f22f83500914bfe02a87cafff3ffffe80420249480000008490807ffda9008407ed6aaa4aa1ffffd4ff4247fca14fd08fffc003ff947e785e6fffffe4f39ddff77f39e6ecf24a3cc316495af336335e726397ffffffffffdbef777fddfcf79bb
  | 0, 8 => 0x8592449655448a5ff03fc1522987d1f22e03100914bba02a87caffd115090552853b423d7a0007fe51ffffffffffffed7bffdbffffbbfffe8f917c3fc00000aa02a82004251fffffffffffffffffffffffffffce0b4dc8e6889e73336ccae33cd80b83741e01fdbad007e01e0d4003
  | 0, 9 => 0x51446466326279cccdb3292ba51bd0895f8145694a5fe0007fca28f1579f95dfcfb9ff3f3efce6fff5f805edc01af5817b8001ffe0035c0ffd6effef7ffffffffffffffbdff24000950001fa11fff8002910003fdbddff6a53fe73fff440fffddf9e01010000012842224001ce4810
  | 0, 10 => 0x3c2f37339b20210889222a104245fffffffffff24a5556d57c2484afa3e45a0d7012297fc0ff0f95fea6bfbf6fffbfed7bffdbffefbbeff3c2f37339b2279cccdb32b18e345afefdbffeffffffffffffbfffbffebf6e8042036bdd540550f95fea1e17990084013ce22248818c7180
  | 0, 11 => 0x9294acaa56bdaf7ffb7ffd402981fffffffffff24a5556d57c2484af5fdfb7ffdffffffffffff7fff7ffe7d890084036d6aaa4aa1feffd43c2f3201080271844480039cd221fffff40210124a40000004248400f0ac5c0e6009633312cc0e73cd836b5a9aad4a000000000015bab3f
  | 0, 12 => 0x9294a954a14ffff554954148a9d6785e6e6736494633324cd4e29d9b5f9f17ff8f3ffa3ffff0c7fff1fdf5fdd008405bef2224881ce79903c2f37339b2279cccdb32b9cf365f1fa6402100df7aaa92a87dbff53a3e45f0ff012297fc0ff0f95ffe7d7edd008407fffaaa4aa1f6ffd4
  | 0, 13 => 0x3c2f37339b2279cccdb32b9cf36587a19a65265b0c73324cd0c6199bfffffffffffffffffffffd6baf5c94a56552b5c929555b55e0000003c2f37339b2279cccdb32b9cf36587a19000001b0c62200880c619135fdfb7ffdfe494aaadaaf049015f47c891e85fa452aadaabff2bfd7
  | 0, 14 => 0xe8f917c3fc048a5ff03fc3e57ff9fe848ff9429214b556aa842453afa3e45f0ff012297fc0ff0f95ffe1e179b98c4813ce666c881ce79b245fff957fffe3f7f0e3ffcbf7ffe785e6e673644f3999b665631c6880c0337fbdfe410aaadaaf008015fffffffffffdbef777fddfcf79bb
  | 0, 15 => 0xfcff37f3ff26fbdffdbfebfdfffd87a19198c9bb0c666499a8c61937ff5bbffbdfffd6bfffaafffe51ffffffd008407fffaaa4aa1ffffd41706e800000b75a00480001a8001d1f22f87f80914bfe07f87cafff3a3e4580c6012297740dd0f95fea1e179b98c4813ce666c881ce79b2
  | 1, 0 => 0x3c2f36231a2279cccdb32b9cf3205010240010000000000004000400f0bcd88c6889e73336ccae73cc82af3f0abf1e73fe7a75e98dffebfd7f7e957e3cfffff5ebd71fffdffd1f22f87f804a1154955041184a303c4170fd012297fc0ff0795f7e6bfbf6fffbff9f97d7bf5e5fbe3f
  | 1, 1 => 0xfffffa01080ffff5549543ffffa8785e6402100df7aaa92a87fbff53fd0908095aff421552aafffe50a545c8bc1ee02452ff81fe1e23df0382d3201080279c44491038cf32125295954ad724a5556d5794a28524a52b2a95afffffffffff522a6061e8647e33fec3199da67e31864f
  | 1, 2 => 0x3c2f37339b22718ccda22b9cd264785e659ad9a4f38ccdb32f39e6645c1ba3f19fedd688bf22f06a005f47c8b81cc02452ee81ba1f2bff4fffffffffff9252aab6abe124256785e6e673644f3999b665739e6cbfd091ff2853f423fff000ffe51f9e158b99cc812c6666d981ce79b2
  | 1, 3 => 0x57e7e97fe3ff7faf0ffc3cbffc7ffedeefff76dff39fffe657ffeefefafefeef7effffffffffff73ef91e179b80c4013ce6624881ce79b0c3d0c9dce5dd8633324cd4630cdffffffffffffffffffffffffffffc509c94ce4c89e73336cca673c597ffffd008407fffaaa4aa1ffffd4
  | 1, 4 => 0xc3d040cc644d8213324cc0630c9bfffffd56bd7fffffffffffffff524a52a000003fffd552550522a605f5fdfddefdfffffffffffac75e210042422122279cccdb32908a1007a5eee6f36c4f3999b66573de6ce4a52b2a95afffffffffff522a600000000000036d6aaa4aa0f6ded4
  | 1, 5 => 0xff6f77ffbb6ff18fffe22bffd67e78040e610204a1199b00073920c8f0bcdcce6c89e73336ccae73cd97d6a57f57b5ffffffffffff6defc382d36231a2279cccdb32b8cf321d1f22ffffa8914bff6ff87caffffa3e45f3ff352297fc9ff5f95ffeffffff55af5fffffffffffffffd4
  | 1, 6 => 0xfffffffffffffffffffffffffffff5fb7fd7fd7fffffffffffdbfff2024012095012297fc0ff0500a607ffffd06846ffffaab6aabffffd5fffffffda94fffffffd543fffffffe848400001fa10aa90007ff2853fffffffffff6bdffedffffddfff9e179bffddb13ce777f995ce79bb
  | 1, 7 => 0x3c2f37339b22718ccda22b18c2440601901801b208400480280400040000170bd000002a80aa000001461e86466326ec739992eea3196cdfafdbfc3fc0ffffff4bfc3edfff9fff6affffa9fb5bfffff87ffffffa1001f028012003fc0000f9451e7f7fdd008407fffaaa4aa1feffd4
  | 1, 8 => 0x282912010800084440110384732185a11190c93b0c666499a8c21933ebf6ffaffaf6bdffedffff95ffe21a06426106c821001200a11820dfffffacd6cdffff776ddd7ffffba2e0dd07807f6eb401f807835000fffffe804203fffd552550ffffea7fa123fe50a7e847ffe001ffca3f
  | 1, 9 => 0xc3d0c8cc64dd842332489463041bfffffffb529fffffffaa87ffffffffed5ff6a53f6b7fff550ffffff800000663268000111244a000009fffffe231a2ffffdddb76bffffa97d7f7f77bf76fbdddff77f39e6c8000000000000294000550000a607e7f9be1fe037deffa5fe1fefffc
  | 1, 10 => 0x6d6b5355a9400000000002b7567e2e0dd0500576eb401f8078350003ff4b3ff3977f5affff335ffe73fa2f3e0abf1e71f07871e185fbe3fff4a57fca94fd08fffc003ff967e78562e631204b1999b220739e6cb0f433339d37639ffc9ff558cb669e179b99cc813ce666d981ce79b2
  | 1, 11 => 0xfffffa01080ffff5549543ffffa8785e6e673644f7b99b6ed739f7cbffffe854253fffd552550ffffeb8281200a00a128400240000d4003fffffffffffda73bbb6efe734edf87a19198c9b20844449128040027fffffcce6cbffff776ddafffffb7ffffd008407fffaaa4aa1ffffd4
  | 1, 12 => 0x45fff957fffe3f2f0e3ebcbf7e7e8280808840890422200880c61934000005528500000000000000015ebf9a2fffaa7ed6fffffe0fffeff9294adfef7fffffffffffd48a9d600000954ad60001556d57800000117bf455faf38f83c38f0c2fdf9f8000000000024108880220308644
  | 1, 13 => 0x3c2f36231a2279cccdb32b18e301f5fb7d56bd7fffffffffffdbff53a3e45fcffc92297fe4ffaf95fff000002f97b90000554955400002afffffa01080ffff5549543ffffa800522002100014a0002a8000d703fffffc0e603ffff752dd0fffffa0000000000000000000000000000
  | 1, 14 => 0xff6b57ffb94fd8cffff303fff77fa7a9d9dcedfffffffffffad75b360a422221127618ccc93351002207ffffffffffffffffffffffffffffffffa3d0bfffff55fd57fffffae7e5ffe7f37f6fbd99fe67f3de6ccf0bcdcfe6fc9e7333fccfe73cd9fffffffffffc929555b55f09212b
  | 1, 15 => 0x45e7c157e3ce3e5f0e3d70bf7dfffe848ffdefffa11fffd57fff28fc000017f28500002aad000000015f47c8960b602452bb80ee1f2bfdcffd2cffce5dfd6bfffccd7ff9cff86808198409b0006648000c608364a52b7fbdfe494aaadaaf0000159c169b91cd113ce666d9958471a0
  | 2, 0 => 0xfffffffffffffffffffffffffffe785e6e673644f3999b665739e6c9179f055fdff8f83c38faf2fdf1fffe923ff7aa7ed6fffffe1ffdeffff6f7201080ff9c5549103fff72800000000000000000000014a2850f0bcdc0e6009e73312cc0e73cd87ffffd008407fffaaa4aa1ffffd4
  | 2, 1 => 0xfffffffda94fffffffd543ffffff87a19110893b0c666499a8c61911179f055f8f3bfb7d7af5c7fff7fa2ffe8abffe71f2f871ff85fbfff0000003c03f000000b403c0000068bdfe2aff7dc7e9e1c7e717efefcf0bcdccf7ec9e73336eefe73cd90b83741e00a5bad007e0000d4003
  | 2, 2 => 0xffffffffffffffffffffff5aebd7fedeefff76dff39fffe657ffeeffffffe804203fd69552000fff58a63e9646e32eec31999266a39864fffd6ea00000ffff5549543ffbda800000bfdea80001556d5000000ac000017abdac0002aadaaf00001414040b540e18000050a147000100
  | 2, 3 => 0x3c2fbf339bb27deccdb33f9cf364785e6c063004f39989660739e643a3e45f0ffad2297fc0ffff95ffe62fbe2ebfbe75f2fff1ff8ffbefffffb57c3fc0fdadff4bfc3fffff9757b7f57bd7fffffffffff99f7c2a8606a20304600c0c10319000a069ea76773b7ed39dddb77e31864d
  | 2, 4 => 0xfaf91201080fdad5549543edffa9ffffffffffffeb5fffd57fffacfcf0bcdcce6c9bef7776ddaff7ffb7fa123ff7bffe847fff55fffca3f45fff957ebce3f7f0e3d70bf7ffe785e6e673644f3999b665739e6c8f2fefccf7ec9fff336fffe73ef91e179b99cd913ce666d995ce79b2
  | 2, 5 => 0xffff7201080ffbd5549543ffffa9fff6affffa9fb5bfffff87ffffff5d9d97fecdbfe73fffcca7ffd5fffa123e05007e847fa4001ffca3cfcff37339b26fbddddb76bfdffedffffffffffffffffffffffffffffa3e45f5ff512297fc0ff0f95fff8281200a00a00000000000090003
  | 2, 6 => 0x3c2f37339b2279cccdb32b9cf36587a1919cedfb0c6664ddf8c61934f0bcdcce6c89e73336ccae73cd95e5f9bd9ef937deffedff5ee7df2fffffacd6cdffff776ddd7ffffba00000a652640001112445000008bfd091ff2853f423fff000ffe51f9e179bfffff93ce777fddfce79bb
  | 2, 7 => 0xfffffa010abffff554957fffffa88befd2afeffc7efe1c7ff97efbfff3ec5fcff41b6b7ff6ff0ff7fff7ffffffffffffad7fff55fffeb3fffffff31890ffffddd9543ffffec785e6fe7fe44f39ddb775739e6ebffffff0ff03fffffd2ff0fffffe0016dc008558129000001e002100
  | 2, 8 => 0xc7f7c9dfe7dfbe3f3e7cf4ff7cfe82808088408000000000004608370f432331937618ccc933539c72eebfbf6fed0a7ffffffeaa0fffefffffffa01080ffff55495435aeb8000000004ad600000005578000000f0bcdeef7ec9e73bbfeefe73cd9747c8bf5ff5a452ffdbffff2bffc
  | 2, 9 => 0x9294ac82540ffffff4bfc148a9817d7f7402101fffeaa92a87b9f740f0bcdddeed89e73336ccae73cdd800254000158129000001e0000003c2f37339b2279cccdb32b9cf365d1f22fffffe914bff6ffffcafffffd091ff2853f423fff000ffe51fa2f3e0abf1e73f47875e185ffe3f
  | 2, 10 => 0xff4247fca14fd08fffc003ff947fffffffffffffffffffffffffffffafe77f3ff37639ffc9ff5f9dffee06800603202410998066030864cebf9dfcffcdd8e7ff27fd7e77ffb87a19198c9bb0c666499a8841124f0bcd8842009e73336440e73cc8005ad401ab5817b8001ffe0034c0
  | 2, 11 => 0xc3d0c8c0640d8633300cc0630c99d1f22f87f80914bfe07f87cafff0f0bcdcce6c89e73336ccae73cd97ffffffffffdbef777fddf8d71ab0000000000025080048000088001ffefdfffeffffffffffffffffbfd17df255f9f78f8fc38f3d2fdf3f805edc01af5817b8001ffe0035c0
  | 2, 12 => 0xfffffa01080daf75501543f77fa9fe848ff9429fa11fff8007ff28fc0012b7fbdfc094aaadaaf0000158014880084000000000000002100c3d4e8cc66fda733324cfc630c9bfffffffffff6eb5ddfd57f3da4ecf0bcdcc62409c63336000e734991e179b99cd913ce666d995defbb6
  | 2, 13 => 0xffffffffffffffffffffffffffff797e6d06b80df7bfe97f87b9f740f0ac5cce6409423336880e734991e179b91cd113ce666d995ce79b0050245fef7f0000aab6abc120057f1fa6fc7fc4df7bffb7fd7dbfff0e820e8a020c506800700380208014040900040060682840a1a041c0
  | 2, 14 => 0xd7f7edfff7fff5afffeabdffd47f797e6402100df7aaa92a87b9f743fffffffffffffffffffffffffff8b8374180195bad006c0140d400245e7e957e3fe3f2f0e3c3cbf7c7ffffff4021016fbc88922073de64002422001124018c0003350002207feb77ff7bffffffffffffad54eb
  | 2, 15 => 0xff6f77339b2ff9cdddb32bfff76c005a60063440528000665000c601179f17ffdff8f83ebdfaf2fdf1f800002ff7bf8000555b55e00002b00000154a140000000000000005787a19198c9bb0c666499a8c61934e0a45c8e6009633336cc0e33cd861e864661026c31999222031864d
  | 3, 0 => 0x14062030032271800d8028188005ffffffff76dfffffffeed7fffffcb0ac4c462400000000000a514997fffff55af5fffffffffffad75c0ffffffc1a80ffffff49543fffff800000000000db5aaa92a82915303ff5bbaa95afffffffffffffef6a7e379bf9dd937ce7fed995fefbbe
  | 3, 1 => 0xbe96afbad7bfffffffffffdcb9e5ffffffffffffffffffffffffffffffed5ffff53f423fffaa0fff59f8000000000012c62224880c65890fffffea9080fffffffd543ffffa8dad6a402100000000000056eac53ebe45faff03f6b7fffff0fb7ffe000000000002452aa80aa0f29ed4
  | 3, 2 => 0xfffffe835c0ffffff4bfc3ffffa9fffffffb529feb5fff8007ffacfffffffeef7effffffffffffffffb004a54012b5817b8001ffe0014c0bebfbf339b2ffffdddb76bdcfbe5ffffffffffffeb5fffd57eb584affffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 3 => 0x6d085548001ed9429ffffffffffffffffffffffbdf7effbfeffeffefffffffffffff7fff7ffffffffffffef7fffddffffbbfbe2f37bb9b2ff9cffff32bdcf3642e0dd07807f24a4016807824000c02f6e0042000bdc000550001ae036b5a9aad4a0000000000109212b
  | 3, 4 => 0xff4667feb36ff9cffff32bffb57ffff6affffa9b14bff6ff87eefffff3fcdfcffc89e73bb6eeae73cdd7ffffffffea7ffffffffe1ffffff68691341a8000000000002a55679fffffffffffffffffffffffffffc02f6e00d7ac0948000aaf0010807ffffff9ff97fffffedff5fffffe
  | 3, 5 => 0xfffffffffffffffffffffffffffffffffffffffb5efff6fffea4d7ac4812a0a00aedd6803f00f0220001e179b99cd9014a6649995ca39b2fffffffffffffffffffffffffffeda8486a9428000000000056e28fff3fcdfcffc92ad7fe4ffafd5fff7feb77fe50a7ffffffeaa1ffdeff
  | 3, 6 => 0x3c062732932279cccdb32b9cb165fffeeffffedff7bfffffd7ffffffffffff0ff036bdffc0ff0fddffe0b81201e00a5a84007e0000d4003fffffffffff92d6eeb7bbf967377fffffffffffb4a5ff6d57feeacfc02e4400d7000294000ff0001ae07fb7bbffddb5bce777f995cf79bb
  | 3, 7 => 0xffffff339b2b7deccdb32b9ef365ffffffffffffffffffffffffffffebf6ffaffafffffffffffd23af47ffffff5ff5ffffffffffffffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 111 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 111 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 444 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 444 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 444 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 444 then wireAt i else 0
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
  | 5 => 6
  | 6 => 158
  | 7 => 630
  | 8 => 517
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbe90ea36b249673ba9f2e10aa6b28adb54d4e8384198f2e0
  | 6, 0 => 0x6491f54960e75f9b60a4214f5f4fdd5e5d1a6fec5c0b4c075bcd175f5a5992695994bf0957f1ac9856f498c253af8e67517d93c04f51bcdd4ccfb5004c0251464bc2756b4a99a8694785785646194a9e43d1983342cc36834247a0a1422211613e0b39bc3c7af0b9386627543357e6d931bfdd3c2c986f5729c81c5529021a742858a229273c54d62659195e25d7aa5323ad32a622453b48207dcc2e1ff927501deb2bdb1d568b9d1a802e09198f840b19580339189635dd1885d8371698198415f6436c15ed4b2713badc471393382d12855b0410ee93a10cade46b0c04c1040aa1d79e0a535219092e88c007035de80670bb9c061c0de1051e41c9005b62dc
  | 6, 1 => 0xc9cb0feac84d3cc8c7509e00c628a444c5972aadc3aad766c20b7adfc1f7418dc1ab732dc18e75d8c179a1d2bfd7d315bfce7391bf2435efbc784f37bc558005b8c443e1b5f8c31eb2cd6065b27c2521b123a8c3b0955c29adf6c941ad5882dfab067ba2aa56d0f2aa3d6f73a961a49ea853ad5fa5a314ada4767bf9a3a68649a3515f259825a99095c9a9f49493e9499283f14e90fcffc48ff4f07d8adb393188f378d188d40c7088a329c8880d14e0842a9ca0831405378136a2617fcb194c7f59adb37f54d1e87e0131557c1d93cf7b3ce4de7b212f33758f651e702ee7b76f6c7b246e75fc0b6e5abf4b6da0f3a96cc0946c6b35a5dc6a4915c0690c8916
  | 6, 2 => 0xfb357003f9c0a8e3f9b8d4bdf729d3ecf71fa023f43e72ebf3afcb6ff11638cdf05c9f76efe6a16ce8814dfae731e634e713cbd8e6d859a8e5cd3bb1e567b556e557194fe451d096e31cb60ce05094e7dcc4488ddba10e23db21be2bd8c58c1bd8957359cf7dbccbce8b7f72cd1f37baca9768fcca8af9cd
  | 7, 0 => 0x185335d217c643f81776e90c17496375173278ed16db87d516d9da4616d5794f16aed34e15e7beba15ad69bc146ac20b141e5dc113d5607813b0aa6912e9a75512b0971f12244500120d0f3e10f75cf310d0e74110856c470ff2c9fb0faae4700f951dac0f2360c70e3a65150dd76e550d7abef60d6cdfe80d69f8b30c51f0e90c0893570b4e86960ac65b250ab9361b0a9c659f0a35e04f0975d7d20894833f08740a7a0854b33406d3d5a70684653406702c4b062a64c90605157705ec455c05d2cba305adbcb6059368410562d82e04ef222902cd2a110285c8da02802b10027bfc2401ed1a4101c0a2e701701e9d016d22d900e3454100bde8f6006f4674
  | 7, 1 => 0x30e2f8b830be6335307cf70f3065364c30166e862fce003c2fcb2f6b2f3605002f2ce4cc2ea2529b2e4f5a0a2d8fa4172d3c4e342cee312a2c9b14692c51623f2b6264c42b2ee6b129ffda8d291bb89a28e73446289b556e2859872027b0a806276fbca326bde4b6265d765726041914259602d1258993a2255ab8c624dbb8c024c9a9bf24b64aa322901f12224692d02095c482200418631fd4b6831fc13bd91f8b66d61f83d1e61f6332001f5c86281f23ed1d1ec7a7f41e7de7211e6a217b1e4bb9171cadccc41c9097a41c8d0fad1c71e4881ba8c3501b77b3c31b1bdf051ae511771acd78dd1aa75eb819f6988819edad7f195744361931313f18fa9369
  | 7, 2 => 0x516381265127d968510786b550d842ac4fbbe0534fb0c0464f9b58fd4f794c924f3d0cc04f29e0d14e4c144e4e2ccf5f4d9dd3c94d5727714bdef1464b5b394b4b1d24574a77870c49d14abc498de1cf494534e148a6f8554692d7c64634331745d1dfad45553f88446036eb444e344d43dcc8b443a04d0842b7951a4230800941d6f37d3ff50f153f30f0a73e87bd2c3e4b1ee13e1b4fe13e0eeced3e06d4c33dcf56f83b4f2ebc3b41eb9b3acbca7e3a12801f399419c33969f3d637235dc336ee02383674f55436205800352a87163506e00b34b1ebf2346259883429b5c1335a973e3278888632607e9c325632be320592b631d1dc0f31cb1f3230ea0506
  | 7, 3 => 0x6d7311ac6cf2dada6bdbbe3f6acca3e36a4e91226a31dc946a2a681b69d17f0b6991849b68f996fa687ef32c682b5ec4681828b0679e92206770f194673f4c286667d3646604f7c465a071736551ebee64fbc9a2646f49c6642d229563e0daa363686534624cbc89620cfb826201f7bd61b8fef3616f5571611354e8610723526101f15c60c2b5c860ad96c65ec6fa7f5e8fe5905d81b6995cbea7345bffbba95bf9ce315bce6d9b5bca7e095ac05dc05aaca98e5a4cc4f55a25d20559d13eaa59b2f5d3592b844c5908c12d587d303457b3b768577cac4657070c4f55801ac5557e61a354bf42b85476faa353ba1c8253877f18537025905340ee3e52286dc1
  | 7, 4 => 0x83e2b03383d55b4e82d8d87082af60f1829bc4ac82649a208250c274823aeeab816ef66480ffc97880d89b0680b06233809ab383809a223980980f6f8045f8ba8031dae5801ede117f570ff07f24c8b47f16c98d7eabcc7b7e675c5c7e36f1407d475ee27d0d2faf7b7c66037ad042277a7bde1f796f777579166a9a7900bbea78c7fc7178c4a3f8776d562d775bb92977507b667713c9a176ff402276f40fa17684d7477658443676547652764e922d75b65fd374d11cd373fad5ba73dba2437395e6017279e44271bb6861719899b9716ac3be70dab2b3708e35dd708c04e0706079156febd4686fcc1afd6f8996a36f70c6886ed9ebf36ec6e9996d83f4d9
  | 7, 5 => 0x9ed032089e5494c79dba3eba9d4cdf899c977f4b9b69b2ca9b3bcf879b0e5f319a9a9c9d9a80fad19a53094c9a383f6a99ed0e1c99a96ef699890587993a63059894b0919791c134966ae86f965daa899621f42295d7360a95ae6ec995843d7994880f3c93646bf0929de29c91ef0dee91a252bb9063f77e901c17b58ffa59268f9cdb348f4736618f3b8d548f0e14ce8ef38f198e4e2aeb8df2c8258d38fc838d32f1478d31ab898cd964bb8cbe77118bd8affb8bc33f108aabbf45898c180c8985c13e88e230d888c9ffe5880948ff87df43fd86d7ae1c8698f62586916997867a5c8e8645f255861c2e0f85fcbcd384518e92842f35f484288f378418d0d1
  | 7, 6 => 0xb5e76f9bb5c738d6b5a4d64fb59953ceb561b2ceb55bb435b5582c3eb4dfba77b4d2b738b49bca52b426bb7db3e5304db3e0c6e7b2ab3aa7b12dcce5b123a8c3b0b93c27b0545d2cafa095e0aee0abfdadf88a58ad2a2881ad0468fbac942925ac71c6afac65e7a8abfe9dd5abb50135ab951a5aab5b74a9aaf3e85faa5056b2aa1d5a1ca9da3450a89574a1a890d603a84c7657a7d3d57ba7ce4ed5a5800250a543d05ca5131d6fa4dddfcfa4d3afe8a4acc873a48c7509a454e127a3515f25a284122ba20951b7a1bba7cca1996e1ba147638ea128f1b7a11d15f3a117e473a11191f4a0fb21b0a0d8e4b1a0c97d86a00816c69fc1b3f69f73db939ef5815a
  | 7, 7 => 0xd202a09cd1a91410d08de2d9d0123b11d008803ecfb91ec9cfa4cb5dcf5fe9edced66d1ace4da72fcdd1fc9ccd88a925cd3d5fe9cc478247cbedf5bbcb8678e9cb529d26cb214f4fcaf3d69dcab5d486ca9d48a3ca9390a0ca3cff01c952a32ec94813a0c91f39abc8b49109c7bf2e41c7a5d554c67ed741c603a7a0c56630fac55a2346c54f73bfc1e6d52bc15ab574c11c134cc1062219c07bc497c047c27ebfee87bcbf9f4a40bf7ad17dbf0bf672beb18fb5be9beb92be43c3e4be3befbebe31eb63bdde9a4abda6d551bd816734bce39d11bcc14702bbfe3380bba2bb24bb34bab4bace1b3bb9a207dcb85cbcd7b78e6097b777c4cfb73af671b6ae4e94
  | 7, 8 => 0xebbf6fd7eb8657afeaf38a52eab87239ea5ac554e9e44460e9d2a346e9a35f3de87bdcd7e7e545a2e7cf96f2e753c180e668c321e5d9d306e5d309aae53031e4e500e72fe491634be3e840e8e3cd5a8ae30a9fcfe2052596e08e32fbe07b9efedfc005fcdf6f9a27df5a293cdf293675dedfcd84ded644f6debad3e1deb25148de8d753ade614140de4dcd44de3f65c5de28f310dd777b33dd3d3700dd1950dedccb7daedb57c61adb2d59dedae8fa02da706628da584788d9b7814cd9540efed8c58c1bd8c02ba6d7c0e84fd79fc674d739dc77d654ba97d5723b89d496b3a4d43ee6d4d40d082cd3e17c61d39c51fed34f0269d34d1e49d3407cefd23315a7
  | 7, 9 => 0xff7515ceff32eff5fed5b306fed01455fdc0814afdb3b671fd3b8b21fce35238fc792c06fbcaee09fb357003f9ff19d6f9deadd5f92eead1f921a4ddf905cab7f85763bff798daedf78595cbf76914c4f75b0221f642f83df5e99d22f55246cef5240c81f4cad83af4959a9af4920bdcf4668ef8f306711df255bc5af2426102f23573f8f20a8c73f1d41850f1417604f116c312f0b3f493f05a6807ef68ee2cef241b62ee9f484bee587d50ee573222ee4b3756ee4424d3ed853575ed44dcb7ed10be9eecfba301ec93cc24ec1a55b1ec18f9fbec0c0acf
  | 8, 0 => 0x1f1de2f31dedaf2f1d6cc1251cf51ab41c4f9d401b7a5e6c1b5837d81afe2ed51aea0a4d1a8a871e1a0a9047194af0fa19056fde17e236e6179e92531795e897166637bb165c0719145fd9fd143b447a13741cbf133beb4812afea601203cd3d12034bf411aa665d1134d98b1133706110fb98ac100673930fd78a7a0f597a970f3fa5900f2555520e0815b50dd52f760dc84fe20d82bce40d3268a60c5d09e50c0d30c80bfe0a830b15f2c70a39349c09de22d109362f25090539cd089092cb07db97c8078c2302072f7f9a068a0226066f95b705dedabf04d9263804782a1603b7b6530335e21d029f3d0302364b0c0207384501203cb5011ae94c00e490f2
  | 8, 1 => 0x40fbaa514004bb263ff68f7c3e95daab3e8e344a3d4653de3d421e443cecc7523c82caf53c1a0eb13b7a38d33b772aa23ad1ad2e3ac240543a93fdb63958a0f339278ce538e13390378e462f36b8da2f3674907336652eb03665029134f2412834b61b213415ef49340a2dc333c6600132d3b4783281b02f31f62cad316461b0315793512ecb0af82e8161812e5ad0f42e4d59812de250752d9c2f0a2d4e2c012d0125432c07c3d52b6edaf12b61d0852a4383fa29cf964b294fefd22946da2728d33cda2770017725050bbd23d66c0123d4433c23c8f7f1237cdf75224ab5592192b39b20d53b2f209f6777207f55312073dbac1fdf7d941f6c42e51f233dd1
  | 8, 2 => 0x5ffebdc45f42f66a5e76f40d5dfdfb1f5d7a95f95d2251fb5d17cb925cd9d4965c8529465c09abb45b642e405ad63cb15ab1743c5aa50f235a3189ca5a07587a59d44cdb58d9d417586cdc5d5843cc1457fe302e56f6dacc56bc14ea54faa4b654e7127f52d9dbb352c74340529774c25288adbf528778155259d3f651e8ca485169f3c24fd5168d4f47666b4d654bd94d60ad1d4d54562f4d4d1ae64d1f0d0a4d0926484c197ce34999d4f8490f85aa48729a87485d335648262bfc479eb2bf47311ff74729fcca4719203d46f7d7e646710d2045f21165455186bb4518904744fac76444a1f9124464ac9d43a7e3b54315416943007ac44210a9cf416b83fa
  | 8, 3 => 0x7c5139427b34b1e67a915ed17a73dcc57a4a86af79e4cdcf789c2ad678684b4e775fe21d76f5200b769239d87656ba3b75835276757c98e9757993917506df3b7432ac4a73f5bfea739aba4d723112c2716e180b6ffb47d66fe334a96fdeeb236f7703606ecbe70b6e6463096ddf9bf86ce1db266c6fb5386c3fb0cc6c2af9786aad1ab56990f250696c7d4d6905f1de687be4eb686b79bd67fd978d6722695266849277661c891c65b7cff065ac0cb8658d4dec657e3cb1653f8376650d018564fe0ced63e0daa3637cf86f632cf89862e4a82462c0d36d623d59bb61f6fab761c4ca0961aab76f619d587e6182ff0961705634611f4c9560de9ed76067bfc3
  | 8, 4 => 0x99f3538199e605dd99a889eb99563c299953801d98cdf0cd988a940b9856c76d973ed5bb971576b396bfd52d95f6170295cf9faa95beaa3695b644f095a5e4029575775e9510fdda936e5d7d92e93b1e92b76c1d924c0e4492271bc3904481bd8fd5b8278f7b7f1a8d8d8c8c8cf9d90f8ca08ee28c39ef2c8bf9ac1f8af104c38ac9c9408a31c075897f98c887eccaff87d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca85618e7785096e758429fe23838f1173835820f58335bccb8326c83f82bdd06b82af41db82912c538245fc6c81a96b4a81825f168166b81280f8674380761e008059a2527fd0a08c7f4e6f717e66cd0b7e439ce07cd1c313
  | 8, 5 => 0xbf043721be33af47bcfc50b1bca76cc7bc493651bc2f8825bc1bf5eebbfe3380bbec2fc5bb73ec4ebac7e909ba5dd02cb94a71c2b91526ddb8d96746b873dd03b7687b7fb6d8d75bb6c6f64cb5f3d32ab3a73663b359fd8cb270e6dfb1c7f7b8b1b9b89cb1835a13b07cfb78aedf1bd4aed3962eaec60e88ad236b49ac905a35ac857047ac0707d9abd6dc81ab8343f3aaab0016aa8f5ebaa9dcb0daa8a06769a87d0737a8249728a7b45779a787170ba7451c10a44f8f04a443ceb6a4219285a3bc95ada2ac0e11a2856c09a1f93924a02f27be9f665d639ea809f79e7fde839e6b37349e2ebeaa9ddc40279d99e6009d74f3089d4346a79c2db8489b272991
  | 8, 6 => 0xda67937ed9ce1a0cd980a4dad965f631d8a178c2d85ec19bd76b586dd744e4e4d7202886d5785759d56e1b5dd3360f72d2ef3c3dd2e7ae7fd2cc32a8d220727dd1f2a976d18f0176d14d2c02d12c9509d0c5d5bfd0a04b2ccee4c0d7ce88a557cdfdc547ccf7257bccc2315bccaea0ebcbf8a2e1cb9ed109cb4cccc0cb078035caea6e3dcad798a1cacc134fcaada87dca6f605dca61dc07c9a9074bc9723d2ac93813c2c8f9ad78c8df9adec88e04d1c871ab81c7b2b977c74fc98cc6ff1725c665ab70c5d12534c5abd77cc57e8c6bc3c94e1ec3b2d527c35c2706c33e8f23c31a71ffc28895cfc2054b3fc1666d39c1162fb5bffa6377bf932072bf344d4b
  | 8, 7 => 0xfcfd74c7fc481500fc278b8cfbd7cab9fb443382fad91c3efa8ae9a3fa3b72c5f8213c27f7e6f7f4f6ba45b7f65a6128f4ea3e47f4c26ffbf42ebc7ef2d2750bf29d48ebf1585dc2f1551f9cf11ca230f0cb414af0c94cbff023cf4befced22eef86a911ef602a22ef463ff4ef20aaeeee43f5cfedaebc5ded4cb68cec49cb77eb9a0147eb629153ea6b2033e98d012ee90c618ae8b74285e7ab016fe7919837e7484ecae6c9add1e6b6c017e682d354e59bb07ae548998ee3c899bae2699555e1daa23be1b418c1e17f6a1ee11b01c6e02ff8c6dffc3c88dfdc66f4df995cf2df3041e7def13f23de2301cddd4e61d9dd2676c2dcae7700dc6d9039db22e5a3
  | 8, 8 => 0xff4ee851ff42f187ff1600c5fe4a5a22fdae81a5
  | 9, 0 => 0xfbb07c3ff98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa17977985e9baae63e0daa34328eb013f2081f1343d60ba2efa42271acd78dd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b82088060000710c1300c00006498860180001c8354c4300003804c8a86000005980254c00000021062100000dc6008530000188c01aa6000000000000004000f1b042980000dc2140230000000001082020007980214c0000ea9000a180001d5310c0300003804c9a86000005980214c00006e10a42180000c430080300000000018020600320c4300c00004298860180001c0654c8300000000009820400000004204080084188601803805d20040400621b8c012a800c47018532100388e01b042a00311c0654c8400
  | 1 => 0x1b84280c60000470d5350c0000e012a0918000099320c430000212c010a60000470d5310c0000e010a09180000dc6009530000380c29906000070099310c00000002c84100000dc214c0300003804a81c60000700d8214c00006e1322a980001c4354c0300003804a80c6000070195420c000084990621800001e60095300003804281c60000470d5300c00006418809180001c0214063000002c6218060000154c4300c00000b1b042980000004200220000188600146000070185420c00006203460180000c430012300
  | 2 => 0x190c21926000037059200c00004e98860180001d9320c4300000ba400806000031180254c0000e01322a980000c4260c0300003906298860000264c4300c00006e30a84180001d5320c430000188c010a60000324c8310c00000000062081000c831002300002126218060000714c8310c0000ec9000a1800010936085300001b84a9886000000108038800006e10a0918000095310c0300000008400c4000076480100c00006403462180000001310820200188c018a600003001a310c000084b004a98000000420c0200
  | 3 => 0x640244000000085048800000001409100000003100220000000000000080000006048800000002c60100000003240e200000002a98040000000060388000000180091000000021484200000000101c40000000c404880000001aa621000000032406200000000000000600000c8310800000000000000000002640220000000621804000000059200800000000000001000000640e200000002a8a840000001814108000000004031000000042012200001026218060000058c8310c00006a98860180000d860085300
  | 4 => 0xb00c4000000055018800000019209100000006008520000000609804000000101400800000022a8a100000003100a200000000b0244000000002048800000012a62100000004150420000000c012a4000000099310800000000084080000006110d2000000084900400000009500880000003008a900000000280e20000000c21aa400000010932080000000b2071000000042485200000004c8804000000109420800000030860900000000180a200000004c00c4000000080048800000001c0910000000424c4200
  | 5 => 0xca988400000001a31080000001328a100000003000e200000006c082400000005504880000000344290000000430c4200000006c004400000008131080000001800310000000058952000000084814400000000202880000003006a90000000214c4200000006298840000000800508000000318829000000036514200000000b1884000000118354800000030064900000002540a200000000b01c4000000018028800000000048081000001540e2000000000014200000010900880000001aa6a1000000020480200
  | 6 => 0x4081440000000c403880000003106a90000000324c4200000006c00c400000010930080000001aa0510000000614c8200000004281440000000d825480000001322a100000000580a20000000c2a1040000000810088000000192641000000040480200000004a98040000000d53008000000300829000000031080200000000ca2840000000d5008800000010a01100000003608520000000c2192400000001642480000000b28a100000002640e200000000b004400000001505080000003006290000000068c0200
  | 7 => 0x400804000000188058800000010260100000003240a200000000b1004000000095048800000002c6410000000214c0200000004a92840000000553108000000212071000000042406200000006480440000000d8028800000002c4090000000260c0200000004c9a8400000009503880000001800510000000058d520000000c021a4000000016214800000013260100000002540620000000ca99040000000000484000000100011000000065508200000002088040000000c8008800000021a861000000026504200
  | 8 => 0x10a20000000002104000000000400800000000095100000000018a200000000000840000001322a9000000020412200000004001c40000000c803880000001aa091000000020006200000004c024400000001615480000001900310000000324c020000000ca900400000010925480000000344a900000002040e200000002a814400000008101880000001aa07100000002140e200000004c82840000000c020080000001aa0310000000214062000000064180400000001632480000000aa011000000042412200
  | 9 => 0x25040000000000a0800000000115100000000020820000000003544000000000200800000000109100000000020a20000000000384000000000868800000000100100000000000c200000000015440000000006408000000000d4100000000002a200000000020440000000002a080000000011410000000001822000000000310400000000020880000000010c1000000000192200000000005840000000008088000000000c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa04018080200
  | 6, 0 => 0x58803e060f0583a1c0306c34190c05c2c150a04c24110803c1c0d05830160a048200e06
  | 6, 1 => 0x1a8586833190c41630178b85a2c158a81629140584e261002c16250b02c480b11888421c
  | 6, 2 => 0x23114881621884840b2085c6c16059007e17100f87a3c038ec7439058e00e07058dc6c13
  | 6, 3 => 0x2401cae560582caa54298c0a4510e07c3c500e13c9c20269309616100182c4a059249047
  | 6, 4 => 0xc80521908b80b0584cc61631184c0091d058265f2e89c745e2e970b65a2c9606023
  | 7, 0 => 0x3c9e0da0b3b9d8de69359d4de6b3a1cce471379b4e06f371b4da6c359a82c693419ccc65
  | 7, 1 => 0x3d9b50a69359bcda8434859061609a08d207349bd02803d9fcfc0b3e9f0f6163902cde7a
  | 7, 2 => 0x4aa512606379a4de92489a4dc9034a3cda6947235188b349bd1489441b50e1643058de6f
  | 7, 3 => 0x37a0512a336a88d6a150204d6163682d3e963da793a9c3d1bc169b37a68f69945a612e96
  | 7, 4 => 0x582bd5c6d56a49586d05aacfa6f551a5466f499a5246954aa02c16379a4daa75329538a4
  | 7, 5 => 0x4e2f52ebc37aed746d379b572b85bac40cb65aad0de69359ec0cb3349a564b13aa38fa71
  | 7, 6 => 0x379a5926d641bcdec7631a58ac44e01d866b37a80de973db0982c005864d26f36afcd0be
  | 7, 7 => 0x35858de7b69b4902d16833d266f339bcdac867334decc059e8de6d659a5886e37ac02cca
  | 7, 8 => 0xb059b2a96c35cea6b489f0e86b349a4de6912358d26f3b04daad43d82d6875671a4dabf
  | 7, 9 => 0x469bdc8e3369ed127235a45c4e170059bec936b78f66e36a14d66f6e9edb8db6d1a4d269
  | 7, 10 => 0x36bb80eed34b3d3499763add49836859d2e83684cd66936b20f690739a4d2d16eb99ca6d
  | 7, 11 => 0x3931cdc81489bcdef4349bde668791eccc65371e942f109a04e26b359bcd269781acf4ef
  | 7, 12 => 0x7b8594016369b4dead561bcd279379bcde9c559bcd213551acd8f64b04cdaf5378d54273
  | 7, 13 => 0x349b42c165c23116fd5bbb81606369b40e937e3ed08e87d059f2c4751a4dace593e00caa
  | 7, 14 => 0x349b538c3369ad36d1809a6006b6105880c134bfd2c9435a71ccc8349edfcbd0b1f4de16
  | 7, 15 => 0x84c20d61633a4cdf07831a5526f4bc1609030329df0e065a4cd26f44858da6f37c082c9f
  | 7, 16 => 0x7343cd90e359a4d2b18685a18860b1c8166f642bda8f70b42e14163d9f4d27b34be82c13
  | 7, 17 => 0x3ac117c6d34b8d2ebc5db85c0de349bd4616881296a6f05b6cd20b34a8c2c6f3791cf607
  | 7, 18 => 0x3485a2ec76284dd616359bd900b8b4217b153f4500c160b1a5806f6e818d26989c4a2268
  | 7, 19 => 0x12ace05b34d26d499c4f719489be30960b1bcd26b3d84d90ed
  | 8, 0 => 0x369bcde6d901be411f36b98d31a8f1a4d26d37c7546a38e1bcdb1b379ee346d731a5cc6f
  | 8, 1 => 0x349bcf7229149cdf1a349ee4c1651c98f66d379bcde6991496486f91a8e446d0b39a431a
  | 8, 2 => 0xb48a592f8d1ee5c6f36cb4f67b95c90de6f9648a386d91858db2b951ed472994470d216
  | 8, 3 => 0x979a4de6f3d9b5466d0b058df20904a8de1693468db1a37a46446937cc8f72a98cc240a3
  | 8, 4 => 0x37a45466934c9a40a337c963535349ecf6e69148a5f1d36c80de6d37cc8f72d8f9be6933
  | 8, 5 => 0x34cde5c7b931b65a698fcbe5e690b05a6d203785a35328d1bcf6919028dcd2697c70d332
  | 8, 6 => 0x8dca02c69349bcde6997858df208e8582d22379b65f39911a65a699947cd3269c4ca631d
  | 8, 7 => 0x8d4ca446f91c9244690b398da7b3d9be5e163d9b665268d1a4de6f349a5472f0b49a651a
  | 8, 8 => 0x931ee566f519b635369a4bc2c6f91480de7b731b64ea30b05a75209939a34e634c7a5c7b
  | 8, 9 => 0x8e398de7b3d9be5f223dcdd46163685a586d0b482746d51b98f722349a642a334c7264e6
  | 8, 10 => 0x914966416731a665339146a646f349a64d2f99480f72f0b1bcda7b379a6532234c6cda7b
  | 8, 11 => 0x37cd4d26937a4640e60b0582d2a94858da6f34c80d26f34858d2693d9a4df30731a4d32f
  | 8, 12 => 0x379b4f67b9b4e4d32d3dcca3ee6931b4d320731be5d34379a64f2f8d1b4f7363d9bcda16
  | 8, 13 => 0x349ed47260b1b65f33379bdcc6f3d9ecda699347e4c6d941bdcc6934c823a6f36cc66120
  | 8, 14 => 0x97c98f6160b4e9cd2f8d1a4d26d8f1ee4d329a85a466d0b488d27b48858d26d994be4ca3
  | 8, 15 => 0x9c4be4ce68d1b4db3834b982c16994854720369a6646d37c6a346f934e6446d3dcd26469
  | 8, 16 => 0x6d519be6ea3
  | 9, 0 => 0x369b4da6d369b4da6d369b4da6d369b4da6d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 236 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 236 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_912 : ∀ i, 912 ≤ i → i < 921 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 912 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 921 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)))) (range_split (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))))))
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
private theorem z8_624 : ∀ i, 624 ≤ i → i < 630 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 624 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 630 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 45 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 45 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366914943154778930504639962939392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109858__k11_aux

theorem PEqualNP.Outside.V_meta_109858__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914943154778930504639962939392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914943154778930504639962939392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109858__k11_aux.upper, PEqualNP.Outside.V_meta_109858__k11_aux.lower⟩
