import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96235__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x73757ff57775fff073757ff57775fff073757ff57775fff073757ff57775fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x577757775fff5fff57ff57ff5fff5fff577757775fff5fff57ff57ff5fff5fff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x373777777777ffff3737ffff7777ffff373777777777ffff3737ffff7777ffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x737577757775fff073757ff57775fff0737577757775fff073757ff57775fff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(19, 3), (13, 5), (15, 7), (23, 7), (13, 9), (15, 11), (27, 11), (43, 11), (13, 12), (15, 14), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (54, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (51, 35), (45, 37), (54, 38), (47, 39), (55, 39), (43, 41), (45, 41), (43, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (54, 50), (54, 52), (60, 52), (55, 53), (61, 53), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [19, 13, 15, 23, 13, 15, 27, 43, 13, 15, 19, 19, 23, 29, 23, 54, 27, 29, 27, 29, 60, 31, 62, 43, 51, 45, 54, 47, 55, 43, 45, 43, 45, 60, 47, 62, 51, 51, 54, 54, 60, 55, 61, 60, 59, 61, 59, 62]
def r2sG : List Nat := [3, 5, 7, 7, 9, 11, 11, 11, 12, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 28, 28, 30, 30, 35, 35, 37, 38, 39, 39, 41, 41, 42, 44, 44, 46, 46, 49, 50, 50, 52, 52, 53, 53, 56, 57, 57, 58, 58]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xee12c54db749d50ab03b1c5f69904ec93e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffaaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc5555555555555555
  | 0, 1 => 0xffffffff3333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x43216965432686532167654321665432106
  | 7, 0, 0 => 0x5432166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5ea8003b67635fbaf7fffffffffd08080fffa157ffc49fd0feaff23f6afcf5e7af33ed2fcbde5deed89ca04508000
  | 0, 1 => 0x2f7f7f2d03421a2112
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8003ff36107b8334ffffffff800000fff0007ffc00f80fe07f03f0078f1e78f30ec06c9de4caedc9ef847ccb00
  | 0, 1 => 0x7fffff3f93621b3512
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(13, 5), (15, 7), (13, 9), (15, 11), (43, 11), (13, 12), (15, 14), (43, 35), (99, 35), (45, 37), (47, 39), (103, 39), (43, 41), (45, 41), (43, 42), (45, 44), (47, 46), (99, 67), (77, 69), (79, 71), (103, 71), (77, 73), (79, 75), (107, 75), (77, 76), (79, 78), (99, 97), (99, 98), (103, 101), (109, 101), (103, 102), (107, 105), (109, 105), (107, 106), (109, 108), (111, 110)]
def r1sG : List Nat := [13, 15, 13, 15, 43, 13, 15, 43, 99, 45, 47, 103, 43, 45, 43, 45, 47, 99, 77, 79, 103, 77, 79, 107, 77, 79, 99, 99, 103, 109, 103, 107, 109, 107, 109, 111]
def r2sG : List Nat := [5, 7, 9, 11, 11, 12, 14, 35, 35, 37, 39, 39, 41, 41, 42, 44, 46, 67, 69, 71, 71, 73, 75, 75, 76, 78, 97, 98, 101, 101, 102, 105, 105, 106, 108, 110]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [122524394652933]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2e84daa0
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000cccc0000cccc0000cccc0000ccccff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc000000000000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x347486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc93ff90adedb5ddafa3edf6ffd737dae6fadc935d90fffffffffffffe0900
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc01ff80a4adb4ddaf83e1f07cc731d8e63a48014d801b4fe3f9fffffe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(19, 3), (23, 7), (19, 17), (19, 18), (23, 21), (23, 22), (54, 22), (51, 35), (99, 35), (54, 38), (55, 39), (103, 39), (51, 49), (51, 50), (54, 50), (54, 52), (55, 53), (83, 67), (99, 67), (87, 71), (103, 71), (83, 81), (83, 82), (87, 85), (87, 86), (118, 86), (99, 97), (99, 98), (103, 101), (103, 102), (118, 102), (115, 113), (115, 114), (118, 114), (118, 116), (119, 117)]
def r1sG : List Nat := [19, 23, 19, 19, 23, 23, 54, 51, 99, 54, 55, 103, 51, 51, 54, 54, 55, 83, 99, 87, 103, 83, 83, 87, 87, 118, 99, 99, 103, 103, 118, 115, 115, 118, 118, 119]
def r2sG : List Nat := [3, 7, 17, 18, 21, 22, 22, 35, 35, 38, 39, 39, 49, 50, 50, 52, 53, 67, 67, 71, 71, 81, 82, 85, 86, 86, 97, 98, 101, 102, 102, 113, 114, 114, 116, 117]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 7
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe748af5e9f02f3db225045a94a380826823abe851fdbf5d119d3a87
  | 6, 0 => 0xeda32f29de2c90f5d3ddc9708074a8a066c2c4d164bfc89164980b294c026c3243da4d0933cd162314650098
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa0000000000fa00fa00000000aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa000000aa0000
  | 0, 1 => 0xf0000000f0000000f0000000f00000cc000000cc000000cc000000cc0000cc00cc00cc00cc0000000000000000f000f00000000000f000f000000000ff00ff000000000000000000000000cc00cc00cc00cc00cc000000cc0000cc00cc0000000000cc00cc00000000880088008800880088008800880088
  | 0, 2 => 0xff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffff00ff00ff00ff00ff000000ff0000c000c000c000c000c000c000c000c00000ff000000ff000000ff000000ff330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x104e415482719aa3604cb520c4a328c49415467098aa4188205
  | 6, 0, 0 => 0x6209aa5618829315a8418826624c62099883104c5620c3231588209a25620c46815883784c5620c4132d883105056
  | 7, 0, 0 => 0x83104c56
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe15ffc09bdff3dbfffffe0900ffe15ffc0fc3ebf6ffe7399ce72fffffffff9bdff3dbf
  | 0, 1 => 0xe4389c672fc3ebf6ffffffe0900e7211ce40ffe140900fffffffffffe15ffc09bdff3dbf
  | 0, 2 => 0x1ea003f00001f6fffffffffffe7399ce7203c140900000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf4019f80894bf1d97ffffe0000ffc01ff80f83e1f07cc73998e7236b5e6feb894bf1014
  | 0, 1 => 0xc0381807030340606836b5e0000c70018e00ffc00000036b5e6068368006f800001e0d83
  | 0, 2 => 0x3fe007f00001ffffffffff07c063180e6207c1e0f83c94a19014
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 3), (13, 5), (15, 7), (23, 7), (13, 9), (15, 11), (27, 11), (43, 11), (13, 12), (15, 14), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (54, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (51, 35), (99, 35), (45, 37), (54, 38), (47, 39), (55, 39), (103, 39), (43, 41), (45, 41), (43, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (54, 50), (54, 52), (60, 52), (55, 53), (61, 53), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (83, 67), (99, 67), (77, 69), (79, 71), (87, 71), (103, 71), (77, 73), (79, 75), (91, 75), (107, 75), (77, 76), (79, 78), (83, 81), (83, 82), (87, 85), (93, 85), (87, 86), (118, 86), (91, 89), (93, 89), (91, 90), (93, 92), (124, 92), (95, 94), (126, 94), (99, 97), (99, 98), (103, 101), (109, 101), (103, 102), (118, 102), (107, 105), (109, 105), (107, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (115, 114), (118, 114), (118, 116), (124, 116), (119, 117), (125, 117), (124, 120), (123, 121), (125, 121), (123, 122), (126, 122)]
def r1sG : List Nat := [19, 13, 15, 23, 13, 15, 27, 43, 13, 15, 19, 19, 23, 29, 23, 54, 27, 29, 27, 29, 60, 31, 62, 43, 51, 99, 45, 54, 47, 55, 103, 43, 45, 43, 45, 60, 47, 62, 51, 51, 54, 54, 60, 55, 61, 60, 59, 61, 59, 62, 83, 99, 77, 79, 87, 103, 77, 79, 91, 107, 77, 79, 83, 83, 87, 93, 87, 118, 91, 93, 91, 93, 124, 95, 126, 99, 99, 103, 109, 103, 118, 107, 109, 107, 109, 124, 111, 126, 115, 115, 118, 118, 124, 119, 125, 124, 123, 125, 123, 126]
def r2sG : List Nat := [3, 5, 7, 7, 9, 11, 11, 11, 12, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 28, 28, 30, 30, 35, 35, 35, 37, 38, 39, 39, 39, 41, 41, 42, 44, 44, 46, 46, 49, 50, 50, 52, 52, 53, 53, 56, 57, 57, 58, 58, 67, 67, 69, 71, 71, 71, 73, 75, 75, 75, 76, 78, 81, 82, 85, 85, 86, 86, 89, 89, 90, 92, 92, 94, 94, 97, 98, 101, 101, 102, 102, 105, 105, 106, 108, 108, 110, 110, 113, 114, 114, 116, 116, 117, 117, 120, 121, 121, 122, 122]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 11
  | 6 => 178
  | 7 => 1404
  | 8 => 878
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf9d4f99de8d0f4dbd491a3b5a4a57143976f6da08134fc9c6e1e60f75e0fcd5d22ccb6991680815912b578b2
  | 6, 0 => 0x694c92ca662d074965dbb6056545e1f5636591d66258ab7160baae0c6055ca895f025f985e0cd01e5cfcf68f5ac05c0f5abbcb5356b4dafe569b4d0b55f1f0d755d1a78e4a219f00498012c9441ee503433c5e8341e9ba9a4134d572408e8064404ea8233fa8c5023f7ea7063e0c10933bb39e5f3a183cd7386e5ce63514e71833bf63b12c0753bf2ae019842739be69260e564c2438c85d22d31f4a227dd0b221fe232b1f70f42c1dd4cea51bed8b061b56764c173cbfc416eef7de1658ae891589914e129ce1bf0f3958690d05be740c8e22800c5c2f980b292b2a09b655010863b3ff07d3368a06118d44060f554b056e0cd501f2406601ecdce900740844
  | 6, 1 => 0xb8b6d456b622ba6cb4a5d9cab32ef2cdb2b15729b183454db0aaf1ffafeaf5a9ae2b3b16adf4fb33ada28e45acb4b15aac5953faab8f0718ab4e1d9aaabd16e8a9e8151ca4295ec49fcf54679e2f395b9e09a89f9dab9b2e9bda2ff19aa412959a2dade0992b99d79785756a9608242695a9f76994c008c6937e7c509258d53e907e80cf8f5533f68f2e63ec8cf978fa8cdb9e198ccaeede88b9110684de777b837edfa982c4317e813c848c80b0e9d27e6df59e7d05b28c7caf5e577c933a247c70f80c7acdfe0c789afcba77a4f1527730872e76a622da75e9ce6374cd28596f120a046e95811f6e7844a06e12c5546c7a76186b93b8156a45bbe269897d0a
  | 6, 2 => 0xfed3f6a6fbd40522fba1e4c6fa4d7ccff6a164e3f60f2be0f2d65c3cf251054bf19eeec4efab3228ee503de1edaadba1ecf4d4e2ebb22eade9fe142de9480971e92bb35be807940ee7efbd4ce5fc3eaadfb8eed8dface1cadf62b55adedcfa7cd9f5dd27d9b8a395d761a473d71a8934d5369dcfd442bdced36c7476d2b5fdf5d219c9b0d16d663ecdacf359cd785c10ca5eab3bca18fca6c87059f7c83cb954c6a0f3bec41598a3c405e489c34350f3c3362aebc001035dbfc4bb2cbe74452dbe67bfb3b90ccfcd
  | 7, 0 => 0xc7135af0c51f0e90c50b1400c0c7f810bfe21200bd97f010bc444d70b7efc6a0b5ddb490b54e87e0b39e2650af6a3730af3449f0ada0c450aa9374f0a6f002f0a43a2c80a35e04f09b2c743098f4acd097f32020975d7d209744d75094abd0609380fd40901d23908ec05ad08eb2c8808c240fe08b20ca80790d9d607750b4006f20f9f06795472065e0f15064302cb06309847060a6a3f05bbb0bd05af99e505adbcb60536eaec04efe5920493437b0484cc9b0461506104440cb9040341580395eaeb03804ce3037872b2031df0d202f6ee5302ed060402dd727602c3a51a0285c8da02856101025d319402451e7e023fd4bb0220a75201640d8f00ef0bbb
  | 7, 1 => 0x17d3959d1776e90c176079911720c06616f21d4116e1723716d9da461699bfe7168978ae166030cc164c7bca1603e69b15ff762c15d54432150a3107147ccb7514539d5a1451c209145035bd14445eca1417974f13eb110913de563413a9910b1399e5af12e2719812dba08b12c994d312a98643127d755212705f9c125300e012462bd4123c6cf712373fbc12344f221224450011dea18211b81b0611a581a2115584001132116d1129b4bb10ffd792105a868c102a1e841019c3b40fbba21d0f9f0bbe0f084d450eea72820eb93ba60eb4b3400e8866b00e6fa2b50e470e660e150fb00df4d38e0d5609570d4098cc0d1cb5990d0c48db0ce1019a0ccb350e
  | 7, 2 => 0x23daaaca23aee7d02347ba412311530a22ee679722b6e41b22b048502290d0282281c12e227d3eb22252d8d421fdaa3a21fa3f0921af3d442174f91120e5525020a9d5a32022f7f5200418631fec59ca1fc5d5bb1fa05fb21f84e77c1f6805141f295e471f1d57121f0c3c231ed7b4ba1ea6debe1e99ebb21e2997161e0e51b91db10d271d85e8be1d3c2d0e1cd9d5571cc6a2d91c8dd8af1c5e9a9f1c5b8e121c546f011c463f541c2f00e41c1b4f211bf5e1041bcbd4961b56186d1b0769b31aa858821aa5aeb51a63583a1a48036e19dea58d19a37236195bc1fb1935201219160c4e1903508b18e33e6c18aa258c189a125f18673aa517f7008517e67a60
  | 7, 3 => 0x2edb727b2ea2529b2e2af0ab2df7d7e62dcb7e7b2d93de222d64f8e22d58501c2d147ac22cfff2c22cc663a72c9c45bb2c6d3d172c44e2fd2c0bc31d2becf9ce2be8b1b12be719652bb7946e2bacef902bac62152b8c9e672b18bc0e2aee3e1f2aaf75172a9d14172a9b50a02a994cca2a6230c02a26d4ee2a1d15ee29f5790029cea10f297920bb29689b072920c36128fc4ff828e7c89828e7344628e2a5cc28a985ec287b3a16286b66a5285e38c12763609f26c7c58d26bde4b62694b2782682ce262650a4c82631db7925e8e13425de164a25d2ce66258e4f99254d36b0252bac0a2507276a24a7126b2461f7992460eddc24258b4e241bded523e9e276
  | 7, 4 => 0x3d1af3bd3d0f72d43c7aba583c760c233c73e3483c67488a3c5a87423c58ab683c26095c3c1464d73bcb07e53b8824803a9a0f1739db9451394bfa01393eacb7390fc926390c942a38dd474f3859d1e0380d6a0d377d4003376dc55636d1024436891a8e367e9fd2366f70bd361e1684360fe99035a6f5cd358211e235001e8d347febe2347c9b2f34169700341521d8335a973e333c1dfa32f7a62632cf991732a63d72329d53c33287521c328181fc32794d97323c3d3d321fe7e231f8008331bfae3c31a237ba31478d4f311bb38730ed730b30e893b330e3b6b330773b9f306a84343056d5992fe1f3432fa440a72fa1bc442f89bf642f4bc2502efc0c8a
  | 7, 5 => 0x491384b748ce69e54896ed0a48471d1648275ac4479cdda9478ebddc47297687471cba9c47131963470b1f8f469c61ed46163cbf4610e22945c41d5d45569c9145553f884537fad1449cab7f44904b14448f6a4144795c76446036eb442f350e44046dfa43f332de43c02be143b7b703437aad9d4361a93f435ba18d428ebcaa428bfec1426c37d5422f019d4224088b4213226b41e127b14163bf0d41353852413315254131d7c840cb0ceb4076ae134062af3140383abf400fab323fefa2ee3fdd1e233fc732ad3f9b7e3c3f7ea7063f59df1b3f07dad23ef440913e378b7d3e33f30a3e191ae13e17aa953e06d4c33e02b9c43df16ff83dab0aa53da1925e
  | 7, 6 => 0x52313ac051f78f8651c0cf8251b27c0b519206525180ed0e515b7ef150e83c0450c3279350a5edfa50984c775084ad6250833f6350538bb15046531d5042b19a50146892500991ba50068e5d4fc2f5ee4fa7b8574f746b474f4815b24f3dc68f4efae6c24eee4c044edfaee24ecbf7724ebea1d94e93473a4e868bff4e6690584e60f9c54e520b5f4e3b135b4e03728f4dc826234da5832d4d77ae3e4d77131b4d37351f4d0d4c4c4ce7ac624cafc42b4ca853ad4c761c6b4b96cca04b738f9b4b5df6a84b4903c74b3064a84b302ba04ac5b9a74abd17144ab7752c4a9e4dc54a5f2ddb4a4e73654991c11b4982a83a495805be494dc8ea4935cbf249312ce2
  | 7, 7 => 0x5e1180a65e0f23d95e0501665dfc1d035de4fa225da43b845d8b50955d514b225d3e28165cfcf68f5cde09085c09abb45bd7960f5b73dee65b71bd755acaf7bb5aae5e3e5a85d80d5a7c5bdc5a56edbf5a25d2055a230d735a0651d159c7dc1a59b50b9859b2f5d35948325b5923a62658ee8ee358d6503158ca7a5858990b0c5895347858929e00586e969a585a78fd584ff6c558344fd157bfedd65795859a5786448757815c0956fc462f568b7174566a88155608a6c755e8acb955e5f96d55d7af6755cf86e7557fc666556324d554b6051754930cbc54357bce5428944e542658d05425533753fbc78453a0f7b2533f520a531b31dc52da162352cd7b65
  | 7, 8 => 0x68f7627768e379ff68ddc9ef68c33d7b6884795d686d8b4c67e71fe967daed8f679e922067999f5d67764c096770f1946769073667607f7d670a92a766f34cfd66debf676661ca98664245fb65bef08f65a1aa9e653b971b6524d4b464e7d4c5647e4f74644a9cc8643dc7a9642b931f640b0b216407f08863e67dd563d7187c63d279b563b544da6395eb7f639367c063794d07636292ca62f9466b62e9a1cf6261d50e6252647f61c4ca0961c4298361bb2db461a56128617e618d6171610a61637f866145a55360e0559460bae77760927ba8607ac5af6062d4eb5feac0205fc7cead5fbd65735f389fa25ec008105e8d8d9f5e2b480b5e2745f25e2491bb
  | 7, 9 => 0x74ad0fdc749600877477b3817473effc7442312e73fda5dd73fad5ba73f4cb4673bf77c17367590e732b54337318b3507304484972edbd6672be5d8772b06053729db504725f8ad972524ba971f0a60171b92bee714a6efe70e28eb770d0c99070988420708c04e0705d7914705a60a270303bef7014f6927001187e6ffc1a626fdf06f76fc9fdd06fc74e8e6f9c4b736f2737336eb8d1a76e295eb96e1219f96df680d76def1a866dde2a316dc9ac696dbc86856d6e8c5f6d39e81a6d035f566cec92016cd8ee756ca46c846c1b2c206bdbbe3f6b47c2456ad181df6abb534b6aa783276a6ccfd86a5f63026a1c89146a0edf7b69fa57be69ed824b691db11f
  | 7, 10 => 0x802fc3ba7f7740317ed3be277e7d88217e36f1407e09bf007dfc3e277ddf8e827ddc7ee47dc0c5337d6d98b07d65569f7d5f779a7d4c2e8a7d0a8db37ceb60327cc6eb497c674eb07c43909b7c35fc257c1008897bf9abe97bd4c2487bb1d2817b783ff27b4e4f277b4e07a07b49d2327b3f20127af48ec67a7d51517a3f320a7a31278c79fd4f8379f6d08479d63599799459167959983a795538f878273e627821608f7802883377d0a06477cfcc48779fa388779bd3e477919002779110357787a4287746886f76ba1dcf76b23ea3763c3336762482bc760a71ff75fe789e75eb62dc75b65fd37595b231759330d2758401bd7570a549755ad77574b47f20
  | 7, 11 => 0x89da4aa789b927fc89aa108289a8159289693b0d8962b7ef8953f0368916932e8903e7df88fc8f4688a4eff7887a3a628839f47e88367220881f9cfd881d97e087ffda0c87fec4f387ed9a8b87cf05168794cdf6875cc5a7875bae16873b829a868e90528627a000860231e385a3ed95857a6e24856f2fa7856ed5b2856b7e6685516362853763cd85325e868524b87e8505c93884a3647c848f9194846045eb84601dc683d55b4e83c1538f83b5fb2483a7999a8387904d834844aa832ecf4a8323c835831cc392830044b182f714d682f4d4ae82d82a3882af60f182831ddc82327c3681f99a1681da1edc81d7a2ad81b5bea880b0623380aea1b480761e00
  | 7, 12 => 0x96ed4e8596ce4bb0961813fc95cf48e895b5d2c495ae316295a3c70c94ce982d94b41c9b949cb6d3946e819f944ae957943093a293c5aa7593c53f139331d94c92b5d6cb92165aca91c827d091b0050d91a05ec59199fc1391560a8891549cab9113a2ba91132d5b9110ded090faa972901edd42900e0a3a8ff38e718ff1716e8fe67b148fce88dc8f9568fc8f9538d68f156fc48f025e848ee398e88ee33e398e7b51c78e6a9e758e40b9f28e31ceff8df3f5888deb1aab8dd0d5ac8d52e4ff8d4fec4b8d1a424e8d003f0a8c2609d38c1f03558bfecba98bb55d1a8ba7fbe18b85b24d8b66dfbc8b3524d48af8dd748a89fb078a6765408a4b8ca989e1cbbf
  | 7, 13 => 0xa15f104fa15a5326a140f655a13bc272a12ecd69a11191f4a0d8e4b1a0c6a2d0a0aa0458a09adba9a08deef7a08012299fcf6de89f5a37549f2ea13a9f2cd8c89ef5815a9ec982f99eb96a409eb422719e36c5729e0ff80c9d7fe0ee9d68ba619d65f69e9d2e6ea19d1992669ce06c6b9cc61d6a9cc42ee09ca86cda9c8dd2db9c89cc839c542b6c9c122b1a9bfd82819bf03e879bc3ee259b02a3d69a9a9c9d9a948d5a9a85c86d9a70e3e49a5ced4f9a552cae99ffa31e99f0740999ef1d2d9982f66d993a630598b731ef98aea37a988a48ab98825a89985ee45898537f8a9804587d97ed280797b68f5e97ad9c0c97acbdb19751a6df972a67f696f80db6
  | 7, 14 => 0xb07fffe4b05c0b84b0121dedaff01394afe18784afdf39f1afa095e0af5c0aa0af489187af44ccefaec08c48aea20834ae46bcf3ae1cc239ad89a750ad6f6092ad62c5d4ad5428b2ac2585f0ac247027ac013418ab5100c9aafa63baaa0b4670a9f04521a9e6cc51a9d98de9a960d11da935aa2fa8b96270a8b25cb7a852ecffa82e5aaba8140be6a80442f3a7cc7f8ea7be4cdea7a7a77fa7a3524ca73b2015a71b6004a70b66daa69eee82a6469128a610798ba5c18c38a5b70c88a5b5c75aa592a6daa4e6f120a458f83ba454e127a450281ba44f2b4aa44f03dca40dcb03a3af0e4da380803ba2d4b0bba2853630a27a91eba257c8cfa2116139a1dd5d1f
  | 7, 15 => 0xbbc864ccbbc58c82bb7b86f0bb68b61dbb59c0d1baf17c84bab0694fba97fc73ba7e2584ba15e299b9ff00ceb9af5be2b9a02ccdb99cdd83b96777a6b966b376b938f66fb9344ae2b922d80eb92198a4b8dcf838b89d9fb5b89a4bd5b87a1d51b7ae08a2b7a1f54db76fe95bb7599c14b73af671b7103733b6a008e4b69e559db65761bdb5d5901db5c738d6b5a043ffb57f9fa7b55bb435b55554a6b526920cb4e29900b47d58dfb45d2689b456f3e3b44c6f97b43d0f41b404ef9ab398956eb367b9b9b3669ddeb3540f91b33107d2b2df2d80b2de4f3db2d4fcb7b18643e4b1639adfb11e3baab0fca786b0eb1d55b0d04163b0b8af4db0b3ed14b0a4bdff
  | 7, 16 => 0xc7846e85c7699c7ac72e71cbc6d4cfb4c6a0f3bec67dd385c671ebdfc647bb61c639282cc61e73d1c5d9fc4ec5bcbad1c5786091c56630fac55a2346c5321e52c4fb06e9c45af3f8c40d475ec3e25d53c3a53f24c3936b41c374aec6c350593fc2d5e48fc2ac82fec2931cfdc27c6a58c18604b2c1609695c1597586c14624c7c0dd8786c0ad0e6bc0a6ba70c07bc497c078fbfbc038cd43c014774ec013559ac0042685bfdbd7c6bfccaf11bfc77b96bfba1f23bf9f4a40bf96c1c2bf8c0a66bf5a0d45bf07bd26bee675f9be8e421abe642babbe31eb63bdbb3942bda6d551bd816734bd4ba2e9bd3adb21bcfaebbbbcc14c03bc5973f2bc1a0e58bc041709
  | 7, 17 => 0xd1705148d16d7973d16cd05cd157af5fd154afbcd1154594d0e5aa67d0563805d02833bad00e1af0cfcce651cfca8e96cfc1de9bcf87cb7fcf0cfdf0cf007eb0cedd88d5cecab364cebc9fcbceb9b6ddce696cdece4a44c1ce2a00c4ce143b7dce0d0bd6cdf675b7cdf4cdc0cdd61c36cdb88d33cd97494dcd787ffecd679067cd5319d4cd12eb77cd05974acd0551eeccd5d24dccab5ddbcca3d347cc439624cc20b489cc1419cbcc057ca9cba89c1ecb8a6b6ccb77d926cb48cbdbcb214f4fca468591c9f764f9c9f6ecd5c986beeec968ecfbc952a32ec951df9bc945605bc92b83a1c9004430c8bc9a67c89102e4c87374a0c80901c9c7bf2e41c7a5d554
  | 7, 18 => 0xdede61eade8040dbde6b731ade0466f8ddf0bf48ddecd82cddde13f9dddc6545dd568e15dd4a099fdc9f5b07dc8699b5dc3e8f5edbe5464adbe4d9c2dbc9c71cdb6756b3db5596eadb3d6d18db3c7957db1e9a87db0ac7e9dabbe70eda4d867dda208f12d9f4ebb4d9b80ec6d972d370d969bdaed92f797bd8c02ba6d83a4ea8d82af19bd7d4ee3dd7c3d499d7a19b35d74b9fccd72631afd70ced4bd70629ebd6e6c563d6d07c34d69e9c4fd61c71efd5f4d95dd59d7278d54ca8d4d4f474f5d4a25d6ad45b1f47d45a6f6fd40d082cd3e51f19d3b13f3bd3adea41d3a10dfcd32dbdead30e7a80d2ce584ed2bf24a6d2b6aafed240b5b8d1dbd2ded17678ae
  | 7, 19 => 0xea86bbddea6f674aea67ecfbe9f04f17e9e88da2e9d2a346e97b99cce963fb27e92d4776e89fd68fe87bdcd7e86c532be83f0724e825346ae7e12112e7dad2e7e799b72ee74256dbe73c13c8e6cf90ece68a3127e651a75de6179b62e5affc6ae592816be55aa006e54b70f1e53bde67e4d4099de4cb9d88e3fe676ce3f6a68ee3d9d697e3d2522ee3cd5a8ae3ba87cde36cade1e2e37376e2e25028e2b9c69fe2b2ccc4e289872de243d4c0e22dc0d4e188a6dce16b748fe1693461e16874dae15cfaa1e135bd76e123dac1e0f797ace0f272aee079ee87e0466f40e02ea024dff7b3bbdff4de15dfc005fcdf70e45ddf5dfbe3df0e1470deea97d0dedfcd84
  | 7, 20 => 0xf5aa601df574474bf53ae9b1f4dc82a0f4d683f2f4cad83af4a99a02f494a606f477ebd1f45160bcf42a4c94f417d57ff3f94533f3bcc0f0f3991c26f3667e36f360f7fff33ec79ef336eebcf3186fdbf2ec0243f2eaf353f2967310f2840f3ff264f621f25253aef22a3494f2192f25f1fdc921f19517eaf1910b3ef167fef5f110260ef0efa983f0e783b6f0c94cbff024e4b7efe3c371ef3eaf65eef3e85ceeeea0d1eed4f82aeed04ce3ee7c383fee6f2e3fee5d2287ee5af4e4ee090659edc5d298edbe51e7edb1d2a7ed4b5bdbed1a1a08ecd489f7ec644924ec5b0c38ec454f7cebc01723ebb5356deb5b6847eb50b2f4eac15222eabfdbbdeab87239
  | 7, 21 => 0xfff47b90ffd52eb8ffcfb59fffa8eba3ffa11d82ff744fa0ff369139feea95fdfece8086fe4105c2fe3a0db3fdf6a0d1fda31b0afd1a809ffd0886c5fcef2995fcb7da38fc5978d2fc3f4841fc3421c7fbf45abefb7b65c8fb3a3c78fb33ed66fad6c525fa6baccefa64b857fa63eaaefa61d661fa2780ecfa20baa8f9ff19d6f9c4f1b7f9ac929ff9a1b9dbf90bad43f8d8aad7f8d6993df8996d6ef870220ef85308cbf81a5c8df7e7fcb5f7aedcd5f75f624af75b0d17f7231d4af6d31acff6abdb76f6a4da74f6819ca5f6769268f672d0adf6650233f6393c69f60eada8f5edb246f5c9ffdaf5b61788f5b5b326
  | 8, 0 => 0x10cf47f7101f7d6e100673930fd78a7a0fccaf800fc3b1df0f0eb80d0f06994d0e6cd5970e2d3f570e249e6c0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60d22c3c10c773f860c5d09e50c54853d0c51f0e90c0d30c80b0609310af6a3730ab4a1890ab35a530a7b81a90a6e173a0a39349c0a332f5109ec4ea909d68ccf09bf261d09b19a35090539cd08f35af2089092cb0833f08107db97c8074f616d072f7f9a06d3b6a906d230d8069910f8068a022605dedabf053879fc04fe4a4c04e437b204dcbd2404d9263804c063540449746d03b7b653039fa6b502c61e3b02aad2c5029f3d0302073845012c952501203cb500ddf2a30028e6e600274461
  | 8, 1 => 0x25050bbd24ebbc02248a766324582c8424088cbf2406283b23af9e43234f5f792337f35b22a83ace224ab5592167a44920e76f1520d8266620d44a15209f67771f6c42e51f598dcd1f1de2f31dedaf2f1d8406f21d4ba48b1d29cf891cf51ab41c4f9d401c429a3b1b7a5e6c1b5837d81b23c1681b0398801afe2ed51ac0a6871a69146e1a53f0ab1a23b76719adf71319056fde18d249fc1795e89717200d3a168f19c1166637bb15ecdf7b15dc6f64156a93051526407d14e4c638145035bd143b447a13e901b913b9b2991383d228137f559c13741cbf13172ba712d340b412afea60128c14af127e0843120d0f3e12034bf411f56dd811c0a85811aa665d
  | 8, 2 => 0x357fa90235758c3a356cfdb3353ad8eb351f28e73517af4534f24128344f0f293415ef4933eafd3e3396ca933320e7c332f7a62632cb6311321af598320ae77e31cd2cc231a90883316461b03152d1b9311d5e6430f8a76830c70ccf30be63352fb62c572fa0f73f2f2a78582f1c316e2ee480802ecb0af82e5ad0f42e4d59812dbc729b2d85324f2c54b4db2b7606152b1fd4852aef8e702adb030f2a709c152a6313172a4c6ab92a4594b82a4383fa2a2b821e2a134ad929fa667029d9da5e29cf964b29c1469029bd37e229b35931298a64c92946da27292cd5a0284eb304281f543527b71d742770017726babd89264ef7d72629e4ba2617efd5254a64ef
  | 8, 3 => 0x48dc8e6448c49ed04881287348729a874858a7fc47aa8650479eb2bf4772ad2b475dbbe84747e7a84729fcca4719203d46710d20460f732745fe17f945ec0c41455186bb454ab35b44fac76444fa1db344bce07c44a1f912431145a442cb515e4210a9cf41a5e610416b83fa4129e34b4127055141063c8740fbaa5140c7e70740bb737440883beb407cc6ea404f1c0b404bf1993fe11f963e95daab3e191ae13dd5d1c13d6e44253d5b38783d4653de3cecc7523c5a87423bfeaee53ac240543ab1dd713a93fdb63a5d6d8d3a4ef6f63a18cd32394fb8b438e13390379bce513783c7cf37839df3375cae673758d8c136b8da2f36650291361a260f35d682b2
  | 8, 4 => 0x5f42f66a5f26e47d5f0070025ec4e5225e76f40d5e48a0085e46c38d5e10b92b5df314645d97506f5d9313835cf92bd15cd9d4965c99a7b05c4f4d0e5c09abb45b642e405b61707b5b104e755af5aeb05abc8ed05a85d80d5a3189ca5a0e8d6458e90c7558afec95587cebf4586cdc5d573356b757071c38560e573b55ca6f1f52f4ce4052c743405288adbf51800ebb4fd860234f76e66f4f47666b4f40881c4f3dc68f4f23b3f54efaa39d4ef8d9b44eee4c044ea4dd984e37e7e94dc826234d8b8bdc4d1f0d0a4c976bcf4c3883bc4c197ce34beff0934bc1e32f4b8bd0864b7de2204b68370a4b5e176b4a3e12424999d4f84982a83a493fdda948f6e8af
  | 8, 5 => 0x724cc6ed723112c2715d841070c409cc70a561d7709f29e06ffb47d66ffad12e6ff842d26fe334a96fdeeb236ed8514c6ecbe70b6e864d036def1a866ddf9bf86dc9ac696ccba2d86c9dac1a6c78d0ac6c6fb5386c3fb0cc6c2af9786bc50eb06b6945db6aad1ab56a2af34b697b8d366905f1de68745794686b79bd685e33e16822534b67fd978d67f4ec4c67c3833566a00faf66963696668492776673a3f365c4115665a3f96a650d0185648b31c7640b0b2163edca6b63c0dad363794d0762e4a82462c0d36d6256236e61fde9e961c4ca0961aab76f619d587e61586c7561437d3a611f4c9560e2837260de9ed75fe8db155faa0f485f9641625f78e8c6
  | 8, 6 => 0x80761e00805cdfa18059a252800a23d07fdacc907fd0a08c7f4e6f717f07cb617eb1fcf27eb028c67e439ce07e29734e7df89e587ddf8e827dc0c5337dbe67387d7af2fe7c64df8a7c35fc257bf5a68f7bf0e1537be7163e7be06ce07b9511f57b6dd1c67b6994847b4f81ea7b34b1e67b0689127b0410d47a7d51517a4a86af7a3f320a7a27f81c79eed83c79eac4a4796de2c7790dfdbf78daf5bc78cb407b78bbf1df7761408c7703944876f5200b769239d87610422375b4b9f875ae762f75a33844757c98e97579939174b531aa748f851c7487d28874558c937433b9e773f5bfea73f2d57473ed845973d3da2d73c806ee739aba4d72f0848b7276fc04
  | 8, 7 => 0x95152c9b943c37c0941f9bb89415222e9403e07a9402cd0293ef512a93ed392e93cd976f92e93b1e92e0a5cc925f47ca924c0e449222e7709176e311916cbbed9132947790bdf75290222cbd9016997d8fd5b8278fa7fb968f7e85b78eb3789d8e6174548e158a828d9ed34a8d8d8c8c8d7d2b808d7050208ca08ee28c564a1f8c32cbff8bf9ac1f8bd5dd3d8af104c38abc432d891d8b73890870db878f7c0086ca8c49869920c38679d8ee863e8dca85e9baae8552cf178514227e84a3647c848e733984833e2e847d64f584554d6184515c62841082cd8379858d8376031f8315e72a82de9adb82912c53826e746481b5bea880f8674380f84f0980bf2f29
  | 8, 8 => 0xa6132c8fa5e45308a5b90342a5131d6fa437d960a4219285a4050625a390573ea34f92c2a2dc573ea22ad984a1f93924a1dd5d1fa1a54eb9a1227608a11191f4a0cdf1f5a0580e3aa025d6c4a01ea369a0191daaa011c4b79fe86e8d9fdffdca9f8195439f8059509f7083209f665d639ea809f79e6b37349e2ebeaa9e2240289d88b8ae9d7dd3be9d5b548d9d4346a79d1ccf2c9d08d2879c2db8489b8539029b0997579af4a6149ac5a49b9a24df759a1ae87b99f3538199e605dd99e04af999a889eb9980045f991d9b8b98c4220c98a02c33988a940b983b62c497e95e7b972a67f6971b78fa971576b396a4d8cf9684ea82960bf54e95cf9faa95a5e402
  | 8, 9 => 0xb7304f88b6e81122b6c6f64cb6ad522db640ec43b624cd16b5f3d32ab5e96aa3b4cd11d0b3a73663b398956eb38bd90ab3294770b2f317fab2eae545b2840b19b270e6dfb1fbc708b1c03c6db1835a13b104b73fb0ba412eb09a4fd3b07cfb78afee8840afe962b7afe6373aafb0ccd5af8570ebaf547629aedf1bd4ae13f666ad2b887fac905a35ac857047ac6a2aeaac0707d9ac040c56ac03c689aba938e9ab623f55ab5143c1aaab0016aaa0bd87aa68ffddaa5b6ceaaa15d0baa9dcb0daa920f00ca900583aa8f03e1ea8557bcba850758ba8249728a7ed7759a7d6ccb2a7b45779a7a3524ca787170ba7451c10a7325707a707e295a689d07ca64c4c6f
  | 8, 10 => 0xcaea6e3dcaa8a944ca5ab8dac95ae30ec9317ce4c88e04d1c7bf2e41c7b2b977c78ef939c78e6c5ac74fc98cc6961c3bc665ab70c647bb61c5abd254c56e85b2c4c8dfafc4c3a943c433563ec3c94e1ec35c2706c31a71ffc28895cfc2838668c267a10bc2501cf3c23db30dc1c961a3c1c7c6d9c19dc935c15f4a0cc07263b9c01f313fbffa6377bff9b859bf043721beb3deafbeaa9bedbe9151c1be33af47be137c31bd28fa69bd248dbdbceb6dddbb533fbabb22517abaf17c84bab74564ba7e2584ba6412eaba5dd02cb995bea1b94a176eb9344ae2b917cd8fb8df237ab8c5c946b8a6039ab87c35b6b873dd03b85fc0c0b84fe4f7b7f3667ab76a8e48
  | 8, 11 => 0xdf424ec7df333469df23b7b0deea97d0ded08536de410a85de2301cdddcd7784dda70b2cdd5f96a2dd2676c2dd19f566db9cc1d4db78ca7cdb368354db30b50fdb1f1e4fdb1011a3da67937eda3e4308d9d7a6ccd9c165f0d980a4dad9690896d964576dd92f797bd8bf007fd76b586dd7575791d744e4e4d70629ebd6d9413cd64c01abd5a17579d57b2f68d56e1b5dd5615f69d5459bb7d46d5c29d4029aa7d3803890d3360f72d303e22ad2cc32a8d21f3832d2093797d0deac72d0beb292d0a04b2ccfb04a49cf7e006acf539ec1cf2bfc21cee4c0d7cdfdc547cd221a8ccd12eb77cd087d4bcbf8a2e1cbd11ae8cbc2a3a1cb9ed109cb4cccc0cb2b9d74
  | 8, 12 => 0xf2d80fa1f2d2750bf2721ab8f2510bcaf1b3c92ff19e7e90f1585dc2f1551f9cf11ca230f110d2ecf0fd7c3cf0c94cbff08bbb4af023cf4befe3c371efced22eefbcf3f8ef8f5aa1ef56e089ef463ff4eea1b74dee9ef714ee7c383fed407379ec795decec49cb77ec3b263cec02065ceb9a0147ead83302ea52f08fe9c11186e98519f3e970ad47e955a311e93f53c7e8a21715e8509b6ce83dbd95e815afe5e7db7955e7b46f4be7484ecae6c9add1e682d354e646e807e61bc707e6156434e60659a2e5c202e2e5b9d19ce5439b84e54102c5e4f1973be4ee52bee4a5043de474394ae3fb291be1daa23be1777f9de1693461e145aa89e04b7191dfb9ecf3
  | 8, 13 => 0xff432bf7ff369139ff27f417ff1600c5fe9a5094fe803dfafe1aa226fdcbb131fdae81a5fd5e2e2ffcfd74c7fc959272fc481500fbf0e057fbd7cab9fbb7c077fbb07c3ffb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5f9cf5244f9a04af3f98822def97d5452f8df323ff886cad6f8213c27f7e6f7f4f7705476f6b1a46cf605fcfef5fca222f5d284e5f5c31063f59ee1c6f589f083f584cf2cf4d53b27f4a87c20f4611a7ff4062968f3f7ad9df3b5d1abf3481209
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e77085e9baae7c19601d7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d56d215b1506e1bf94d8b8bdc4772ad2b475dbbe84328eb013dd5d1c136c21e2330be63352efa42272a92cbe4227957f712462f1e120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccc0000cccccccccccc0000cccccccccccccccccccccc00cccccc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0c0f000f0c0f000f0c0f000f0c0f000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaa88aa00aa88aa00
  | 0, 1 => 0xcccccccc00000000cccccccc00000000ffff000000000000ffff000000000000ffccffccffccff00ff00ff00ff00ff00ffccffcc00000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000ffffaaaa00000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xcccccccccccc0000cccccc00cccc0000ffffaaaaaaaaaaaaffff000000000000ffffcccc00000000ffffcc0000000000cccc0000cccc0000cccc0000cccc0000ffffffff00000000ff00ff0000000000f0c0f0c0f000f000f0c0f0c0f000f000ffff0000cccc0000ffff0000cccc0000ffccffccff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ffffffff00000000ffffff00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccc8888cccc8888cccc8800cccc8800ffffffcc00000000ffffff0000000000ffffffff00000000ff55ff550000000055555555555555555555555555555555ffffffff00000000ffccff0000000000
  | 0, 4 => 0xffffcccc00000000000000000000000033333333cccccccc33333333ccccccccffffffffffffffff0000000000000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffffaaaaffff0000ffff0000ffff000000000000ffffffff00000000ffffffffffffffff00000000fff0fff000000000
  | 0, 5 => 0x33333333333333333333333333333333aaaaaaaaaaaaaaaa0000000000000000333333333333ffff333333333333ffffffffaaaaffffaaaaffff0000ffff0000ffccffcc00000000ffccffcc00000000ffffffffffffffffffff0000ffff00000000ffff0000ffff0000ffff0000ffffffffcccc00000000ffffcccc00000000
  | 0, 6 => 0xffff3333ffff0000ffff3333ffffffffffffffff0000ffffffffffff0000ffffffffffff00000000000000000000cccccccccccc00000000000000000000ffffffff000000000000000000000000cccccccccccccccc0000000000000000ffffccccffffccccffffcc00ffffcc00ffffccccffffcccc0000000000000000
  | 0, 7 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffff0000ffff0000ff000000ff0000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffccffccffccffccff00ff00ff00ff00cccccc00cccccc00cccccc00cccccc00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffffffffffffff00ff00ff00ff00ffffaaaaffff0000ffffaa00ffff0000
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffff0000aaaa0000ffff0000aaaa0000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaa00000000aaaaaaaa00000000ffffccccffffccccff00cc00ff00cc00ffffffff00000000ffff000000000000fcfc0000fcfc0000fcfc0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 9 => 0xffffaaaa00000000ffffaa0000000000fc00fc00fc00fc00fc00fc00fc00fc00ffffaaaaffffaaaaffffaa00ffffaa00aaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fff00ff00f000f000ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000
  | 0, 10 => 0xcccc8888cccc8888cccc8888cccc8888ff00aa00ff00aa00ff00aa00ff00aa00aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffffccff00ffccff00ffccffccffccff00ffccff00ffccff00aaaaaaaa55555555aaaaaaaa55555555cccccccccccccccccccc0000cccc000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 11 => 0xffffaaaaffff0000ffffaaaaffff00000000000000000000ffffffffffffffffaaaaaaaaaaaaaa00aaaaaa00aaaaaa00ffccffcc00000000ffccff0000000000ffffaaaa00000000ffffaaaa00000000ffffffffffff0000ffff0000ffff0000cccccccc88888888cccccccc88888888f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xcccc3333cccc3333cccc3333cccc3333ffffffffff00ff00ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c03333333333333333333333ff333333ffaaaaaaaaaaaa0000aaaaaaaaaaaa0000fa00fa00fa00fa00fa00fa00fa00fa00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 0, 13 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffff0000ffff0000ffcc0000ffcc0000cccccccccccccccccc00cc00cc00cc00ffffaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000ffccffccff00ff00ffccff00ff00ff00ffff888800000000ffff888800000000
  | 0, 14 => 0x33333333ffffffff33333333ffffffffffffffffffffffffffff0000cccc000000000000ffffffff000000ffffffffff55555555aaaaaaaa55555555aaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffaa00000000ffffff0000000000ffffffffff00ff00ffffffffff00ff003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 0, 15 => 0xcccccc88cccccc88cccccc00cccccc00ffccffccff00ff00ffccffccff00ff00cccccccccccccccccccccccccccc0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffff000088880000ffff000088880000ffffffffaaaaaaaaffffffffaaaaaaaaaa88aa88aa88aa88aa88aa00aa88aa00ffffffffffff0000ffffff00ffff0000
  | 1, 0 => 0x99999999999999999999999999999999ffffffff00000000fff0ff000000000066666666666666666666666666666666fcfcfcfc00000000fcfcfcfc00000000ffffffff00000000ffffcccc00000000fafafafa00000000fafafafa00000000fafa0000fafa0000fafa0000fafa00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
  | 1, 1 => 0xffffffffccccccccffffffffcccccccc5555555555555555555555ff555555ffff00ff00aa00aa00ff00ff00aa00aa00cccccccccccccc00cccccc00cccccc00ffffffffccccccccffff0000cccc0000ffffffffaaaa0000ffffffffaaaa0000fcfc0000cccc0000fcfc0000cccc0000cccccccc33333333cccccccc33333333
  | 1, 2 => 0xfffffffff0f0f0f0ff00ff00f000f000ffccffccffccffccffccffccffccffcccccccccccc00cc00cc00cc00cc00cc00ffffffffcccccccc000000000000000000003333ffffffff00003333ffffffffcccccccc000000000000000000000000ffccff00ffccff00ffccff00ffccff00ff00ff00ff00ff00ff00aa00ff00aa00
  | 1, 3 => 0xcccccccccccc8888cccccccccccc8888ffffff00ffffff00ffffff00ffffff00ffffffffffffffffaaaa0000aaaa0000bbbbbbbbbbbbbbbb3333333333333333ffccffccffccffcc0000000000000000aaaa5555aaaa5555aaaa5555aaaa5555aaaaaa88aaaaaa88aaaaaa00aaaaaa00cccc8888cccc0000cccc8888cccc0000
  | 1, 4 => 0x44444444444444444444444444444444ffaaffaaffaaffaa0000000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fffffffff0f0f0f0ffff0000f0f00000ffff2222ffff2222ffff2222ffff2222fafafafafafafafa0000000000000000ffffffffffffffffcccc0000cccc0000ffffffffffffffffffff0000ffffffff
  | 1, 5 => 0x33333333333300003333333333330000ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000ff44ff44ff44ff44ff44ff44ff44ff44eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888aa88aa88aa88aa88aa88aa88aa88aa88dddddddddddddddddddddddddddddddd
  | 1, 6 => 0xfcfcfcfcfcfcfcfc0000000000000000fffffffffffffffffff0fff0fff0fff00000ffff0000cccc0000ffff0000ccccffffffffffffffff00000000ffffffffffffffffffffffff0f0f00000f0f0000fffffffffffffffff0f00000f0f00000ffffffffffffffff5555555555555555cccccccc00000000cccc000000000000
  | 1, 7 => 0xffffffffffffffffff33ff33ff33ff3305050505ffffffff05050505ffffffff0000000000000000000000ff000000fff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffaaaaaaaa000000000000000000000000ffccffcc00000000ffccffccaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffaaffffffaaffffff00ffffff00
  | 1, 8 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a80000000000000000ffffffffffffffff000000000000ffff0000000000ff00ff00ff00ff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0eeeeeeeeeeeeeeeeee00ee00ee00ee00
  | 1, 9 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffccccffffccccffffccccffffccccffffffffa0a0a0a0ffffffffa0a0a0a0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222f0f0f000f000f000f0f0f000f000f00003030303ffffffff03030303ffffffffffffffff00000000ffccffcc00000000
  | 1, 10 => 0xbbbbbbbbbbbbbbbb0000000000000000fefefefe00000000fefefefe00000000555555555555555555ff55ff55ff55ffcccccccccccccccccccc8888cccc88880000ffff0000ffff0000000000000000fafafafafafafafafafafafafafafafaaaaaaaaaaaaaaaaa00000000aaaaaaaaffffffffffffffffffffff0000000000
  | 1, 11 => 0xffffaaaaffffaaaa00000000000000000000000000000000ccccccccccccccccffff0000ffff0000ffffccccffffccccaaaaaaaaaaaaaaaa2222222222222222aaaaaaaa000000000000000000000000ffaaffaaffaaffaaff00ff00ff00ff00ffffffffffff0000ff00ff00ff000000ffffffcc00000000ffffffcc00000000
  | 1, 12 => 0xffffffffffffffff3030303030303030ffffffffffffffff3333333333333333ffffffffff00ff00ffffff00ff00ff0000000000000000000000ffff0000ffff88888888888888888888000088880000ffff0505ffff0505ffff0505ffff0505cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 13 => 0xbb00bb00bb00bb00bb00bb00bb00bb000000000000000000ffccffccffccffccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffffffffffff3333ffff3333cc88cc88cc88cc88cc00cc00cc00cc00ffcc0000ffcc0000ffcc0000ffcc0000dddddddddddddddd55555555555555550000000000000000fffffffff0f0f0f0
  | 1, 14 => 0xfafaaaaafafaaaaaf0f00000f0f00000000000000000000000ff00ff00ff00ff00000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f00000000000000000aaaaaaaaaaaaaaaa88888888888888880000000000000000fcfccccc00000000fcfccccc00000000
  | 1, 15 => 0xffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ffffffffffffffffaaaaaaaaaaaaaaaaccccccccddddddddccccccccddddddddffffffffff00ff00ffff0000ff000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffffffffffff000000000000ffffffffffffffffffff5555ffff5555
  | 2, 0 => 0xffffffffff00ff0000000000000000000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f11111111111111111111111111111111ffaaffaa00000000ff00ff0000000000aa88aa88aa88aa880000000000000000ffffffffffffffffffffff00ffffff00ffffffffffffffffccccccccccccccccffffccccffffccccffff0000ffff0000
  | 2, 1 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff1111111111111111ffffffffffffffff3333333300000000c8c8c8c8c8c8c8c800000000000000000000000000000000fcfcfcfcfcfcfcfcfafafafa000000000000000000000000
  | 2, 2 => 0xffffffffffffffffff00ff00ffffffff00000000ffffffff0000fffffffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f000000000000000000000ffffffff00000000fafafafafafafafafafa0000fafa000000005555000055550000555500005555ffffffff88888888ffffffff88888888
  | 2, 3 => 0xffffffffffffffff0033003300330033ff00ff00ff00ff00ffffffffff00ff00ccccccccccccccccc8c8c8c8c8c8c8c8fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc000000000000ffff0000ffff0000ff000000ff00ecececececececececececececececec03030303030303030303030303030303
  | 2, 4 => 0xfcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88c8c8c8c888888888c8c8c8c888888888ccccccccffffffff00000000ffffffffffffffff555555550000000000000000ff0fff0fff0fff0fff0fff0fff0fff0fccccccccccccc0c0ccccccccccccc0c0eeeecccceeeeccccaaaa0000aaaa0000
  | 2, 5 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffffffff333300003333000000000000000000000000ffff00000000fffffffff0f00000f0f00000f0f00000cccccccccccccccc4444444444444444ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 2, 6 => 0xdddddddddddddddd00000000000000000000fafa0000fafa0000fafa0000fafafafafafafafafafafa00fa00fa00fa00ffffffffffffffffaaaaaa00aaaaaa00fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffff00000000aaaaaaaa00003333000033330000333300003333
  | 2, 7 => 0xffffffffffffffffffccffccffccffccffffffffffffffff4444444444444444eeeeeeeeeeeeeeee0000000000000000cccccccccccccccccccccccc88888888fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffcccc00000000ffff000000000000ffffffffccccccccff00ff00cc00cc00ffffffffcccc0000cccc0000cccc0000
  | 2, 8 => 0xf0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff00000000ffffaaaa0000000000000000000000003333ffff3333ffffffaaffaaffaaffaaffaaff00ffaaff0000003333000033330000ffff0000ffffcccccccccccccccc888800008888000000000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fc
  | 2, 9 => 0xaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000ffffaaaaffffaaaa333333333333333333ff33ff33ff33ffffeeffee00000000ffeeffee00000000aaaaaaaa00000000aaaa000000000000cccccccccccccccccccc000000000000ffffffff55555555ffffffff5555555555555555000000005555555500000000
  | 2, 10 => 0x33330000333300003333000033330000ffffffff03030303ffffffff03030303ffffffffffffffff555555550000000055775577557755775577557755775577aaaaaaaa00000000aa00aa0000000000ffffccccffff0000ffffccccffff0000ffffffffffffffffcccccc00cccccc00cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 2, 11 => 0xcccccccc88880000cccccccc88880000cccccccccccccc00cccccccccccccc00ffffffffffffffff00000000ffff0000ff00ff00ff00ff00ffccffccffccffccaaaaaaaaaaaaaaaaaa88aa88aa88aa88f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e000000000000000000000cccc0000ccccffff3333ffff3333ffff3333ffff3333
  | 2, 12 => 0xffffffffffffffffffffffff000000000000000000000000ffffffffaaaaaaaa00000000000000000000aaaa0000aaaaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff55ff00ff55ff00ff55ff00ff55000000000000ffff0000ffff0000ffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffffffffffffffffffffffffff00ff00
  | 2, 13 => 0xcfcfcfcfcfcfcfcf0000000000000000fcfcfcfc000000000000000000000000ffffffffaaaaaaaaff00ff00aa00aa000f0f0f000f0f0f000f0f0f000f0f0f0000fa00fa00fa00fa00fa00fa00fa00faffffffff00000000333333330000000000ff00aa00ff00aa00ff00aa00ff00aafffafffa00000000fffafffa00000000
  | 2, 14 => 0xdddd0000dddd0000dddd0000dddd00000000000000000000ffffccccffffccccffccffccffccffccffcc0000ffcc00000f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffff55555555555555555555555500000f0f00000f0f00000f0f00000f0f33333333333333333333ffff3333ffff0000000000000000ffaaffaaffaaffaa
  | 2, 15 => 0xffffffff33333333ffffffff333333333333333300000000333333330000000088888888888888888800880088008800f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0505050505050505333322223333222233332222333322223f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffffffffff0000000000ff00ff
  | 3, 0 => 0xffff0000aaaa0000ffff0000aaaaffffffff0f0f0000ffffffff0f0f000077777777777777777777777777777777ffff0303ffff0303ffff0303ffff0303ffff0000ffff3333ffff0000ffff3333ff00ff00ff00ff00ff00ffffff00ffff00000000000000008888888888888888fcfcfcfcfcfcfcfcfcfc0000fcfc0000
  | 3, 1 => 0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c8ffffffffffffffffffffccccffffccccf050f050f050f050f050f050f050f05055555555555555555555ffff5555ffff003300330033003300ff00ff00ff00ff
  | 3, 2 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffaaaaffffaaaaff00aa00ff00aa00ffffffffffffffffffffffffffff000000000000000000000000ffffffffffffe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0fff0f0f0fff0f0f0fff0f0f0ff0000000000000000aaaaaaaa00000000ff00ff00ff55ff55ff00ff00ff55ff55
  | 3, 3 => 0xf0f0f0f0f000f000f0f0f0f0f000f00003300ff003300ff003300ff003300ff00ff00ff00aa00aa00ff00ff00aa00aaffffffffffffffff2222222222222222ffffffff333333333333333333333333ffffffffffffff00ffffff00ffffff0037373737373737373737373737373737005500550055005500ff00ff00ff00ff
  | 3, 4 => 0xffffffffffffffff5050505050505050ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffffffffcccc0000ffffffffcccc0000fafafafaf0f0f0f0fafafafaf0f0f0f0aaaa8888aaaa8888aaaa0000aaaa0000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 3, 5 => 0xcccccccc00000000cc00cc000000000033337777333377773333777733337777ffffaaaa000000000000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffffffff3333333300000000000000000000000000000000ffffffffccccccccffffffffffffffff000000000f0f0f0fffffffffffffffff0000000033333333
  | 3, 6 => 0xaaaa0000ffffffffaaaa0000ffffffff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffccffcc000000000000000000000000fff0fff000000000fff0fff000000000aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaadddddddd00000000dddddddd00000000fafafafaaaaaaaaafafafafaaaaaaaaa
  | 3, 7 => 0xffffffffffffffffffffff00ff00ff00fcfcccccfcfcccccf0f00000f0f0000000ff00ff00f000f000ff00ff00f000f0000000000000000000aa00aa00aa00aa00000000fafafafa00000000fafafafaffffffffffffffffff55ff55ff55ff55ffffeeee00000000ffffeeee00000000ffffffff0f0f0f0f0000000000000000
  | 3, 8 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aa88aa88aa88aa88aa00aa00aa00aa00ffff0033ffff0033ffff0033ffff0033ffffffffffffffff77777777777777773333333377777777333333337777777732323232323232323232323232323232cccccc88cccccc88cccccc88cccccc88
  | 3, 9 => 0xfffffffffffffffff0f0f000f0f0f000ffff0000ffff0000ffff00ffffff00ffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffff22222222ffffffff22222222fffcfffc00000000fffcfffc00000000ccccccccccccccccc0c00000c0c00000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 3, 10 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa00afafafafafafafaf0000000000000000ffffffff00005555ffffffff00005555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55445544554455445544554455445544ccccddddccccddddccccddddccccddddcccc8888cccc88880000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c8
  | 3, 11 => 0xcc00cc00cc00cc5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fcccccccc888888880000000000000000cccccccccc88cc88cccccccccc88cc88000000005555ffff000000005555ffffccccccccffffffff0000000000000000aaaaaaaaffffffff000000000000000000000000555555550000000055555555
  | 3, 12 => 0x55555555ffffffff55555555fffffffffcfcfcfcfcfcfcfcfc00fc00fc00fc00ff00ff00ff00ff00ffaaffaaffaaffaaffffffff000000005555555500000000ffffffff05050505ffffffff05050505cccc8888cccc8888cccc0000cccc0000ffccffccffccffccffccff00ffccff00aaaaaaaaffffffff00000000ffffffff
  | 3, 13 => 0xffffffaa00000000ffffffaa00000000ffffffffaaaa0000aaaa0000aaaa0000fafaaaaa00000000fafaaaaa00000000ffffffffffffffff00000000ccccccccffffffffffffffff0055005500550055ffffffff00000000fafafafa00000000ffffffffaaaaaaaaffff0000aaaa0000ffffffffffffffff00000000f0f0f0f0
  | 3, 14 => 0xfafaaaaafafaaaaafafaaaaafafaaaaa0000000000000000fafafafafafafafaccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fcfcfcfc00000000cccccccccccccccc00000000cccccccc00330033ffffffff00330033ffffffff
  | 3, 15 => 0x50505050505050505050505050505050ffffffffffffffff0000555500005555c8c88888c8c88888c8c88888c8c88888f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ffff0000ffff0000ffffffffffff0000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000000005555000055550000ffff0000ffff
  | 4, 0 => 0xffffffffffffffff5555000055550000cccccccccccc0000cccc0000cccc0000ccccccccccccffffccccccccccccffffffffffff00000000aaaa000000000000aabbaabbaabbaabbaabbaabbaabbaabb000000000000000000ff00ff00000000ffffffffffffffffffaaffaaffaaffaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5
  | 4, 1 => 0xffffffffffffffff000000005555555500000000ffffaaaa00000000ffffaaaafffffffffffffffffff0ff00fff0ff00ff00ffffff00ffffff00ff00ff00ff00cccc888888888888cccc8888888888880000000000000000cccccccc0000000000000000000000005555ffff5555ffff33333333222222223333333322222222
  | 4, 2 => 0x333333330000000033333333f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffffffffccccccccccccffffccccccccccccffffffff00000000f0f000000000000054545454545454545454545454545454ffaaffaaffaaffaaffaa0000ffaa0000
  | 4, 3 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffffff55555555ffffffffffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff5555ffffffccffffffccffffff00ffffff00ffffffffffffffffffaaff00ffaaff00
  | 4, 4 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000000000000000ffffffffff00ff00eeeeaaaaeeeeaaaacccc0000cccc0000ff0fff00ff0fff00ff0fff00ff0fff000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fabababababababababababababababab00005555ffffffff00005555ffffffffffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 4, 5 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50000000000000000eeeeeeeeeeeeeeeeffff0000ffff0000ffffaaaaffffaaaaaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8f8f8f8f800000000f8f8f8f80000000000000000000000000f0fffff0f0fffffffffffffaaaa00000000000000000000ffffffffffffffff0303030303030303
  | 4, 6 => 0x57575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff03aaaaaaaaaaaaaaaaa0a00000a0a000000000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffff0000000000ffffff0000000000ffffffffffffffff0000333300003333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 4, 7 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000ffffffff00ff00fffffffffffffffffffffffffffffff0f0fffff0f0ffffffffffffffff33333333ffffffffffff8888ffff8888ffff8888ffff8888ffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00ff00ff0fff0fff00ff00ff0fff0f
  | 4, 8 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0ff05ff05ff05ff05ff05ff05ff05ff05aaaaaaaaaaaaaaaa8888000088880000ffffccccccccccccffff000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffff00000000cccc000000000000
  | 4, 9 => 0xeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc000000ffff000000000000ffff00000000eeeeeeee00000000eeeeeeee00000000ff33ff33ff33ff33ff33ff33ff33ff33aaaaaaaaaaaaaaaa8888888888888888fff0fff0fff0fff0fff0fff0fff0fff0
  | 4, 10 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c000000000000000005555555555555555ffaaffaaffaaffaaffaaffaaffaaffaaffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000
  | 4, 11 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeeeaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000f000f000f000f000f000f000f000f
  | 4, 12 => 0xffffffffffccffccffffffffffccffcc000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000000000000f0f0f0f0f0f0f0f
  | 4, 13 => 0x3333333333333333fffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0cc88cc88cc88cc88cc88cc88cc88cc88fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 4, 14 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc000000ff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 4, 15 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaff55ff55ff55ff55ff55ff55ff55ff55f0f0f0f0f0f00000f0f0f0f0f0f00000a0a0a0a000000000a0a0a0a00000000000330033003300330033003300330033
  | 5, 0 => 0xaaaa8888aaaa8888aaaa8888aaaa8888fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaaaaaaaaaaaaaaaaaaaaaa000000000000cccc0000cccc0000cccc0000ccccff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfc
  | 5, 1 => 0xccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff008888888800000000888888880000000080808080808080808080808080808080ffffc0c0ffffc0c0ffffc0c0ffffc0c00000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000
  | 5, 2 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffff8888888888888888ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0
  | 5, 3 => 0xfffffffffcfcfcfcfffffffffcfcfcfccccccccccccccccc8888888888888888fffffffffffffffff0f0f0f000000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeec0c0c0c000000000c0c0c0c000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 5, 4 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00
  | 5, 5 => 0xffffffffffffffffffffffffccccccccfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x30600200405503809020170154160240801c055054090201401540304c12004055044100200f01540e0340801c05500c0c02c0101540a0240801c055010030080601540400c02004005
  | 6, 0, 0 => 0x44090200f0142e603809020050b42560102c0240801c05600c2b040080040560a8110240803c05600c090200601421607809020010142960a0090201401427600c09020050982560100302424004236088090200101421600c200241f00405607803024010141d6010030240807005606c030240800405600c1a02408004196
  | 6, 0, 1 => 0x10030240805c05601003024010e8256010030e41200405601038024080040560240803c050dc256038090200701433600c18024080040560d80a024080040560380902007014356038090200701434603809020070142e6044090200f0143360a0090201401432601031024080500560a00902014014306010030240808c2f6
  | 6, 0, 2 => 0x104d024080044c600c0912c01014256038090200701432600c4a1240101448601003024470180561180911401110256044090200f0143260100910c080500560a0090201406425600c420240801c056010030240801805601009104400fc2560100302408004006010090f80801805600c09004050f4256010030f0080ec056
  | 6, 0, 3 => 0x16c5a02408004056044090200f06425600c0911459110256010030240801823601009160571302560100315808004556078030244700405601003150020040560100314c0800405600c09020011482560780302408004056010031380814405605403024080040560a0080500514025613c030240800405601003138400fc256
  | 6, 0, 4 => 0x1a0090201401425601003024081443f60100902067014256010031986500405616c2202408004056010030240801464600c091140118c256010090200108c296010030240108c1d60100318861180256038090200706425617c4202408004056178280240805005601003024080045d6010100200101429600c5c02408004056
  | 6, 0, 5 => 0x1003024051c025600c2b198080040560105a02458004056010091bc010142561b8090200101425601022020010145060106d024081b00560380801c051402560106b024080046a60780302408004236010031a408004056010030242401805600c0904c45004056010030f02400405601003024080181960440803c05140256
  | 6, 0, 6 => 0x1e00e0240800405604409020051dc2561d8110240803c056078030242400405600c090200101475601003024650fc25600c09020011d02561780e0240801c056078030240800419600c0904c7300405601056020571302561c803024080040561c4030300800405600c4a1240101433600c090200108c216178110240803c056
  | 6, 0, 7 => 0x20c03024081440560a0030240814405600c0911407014256024822040118025601003024012002560a0390240805005601003024081fc05600c7e04c0800405600c42024081f4056010030247c0142561ec090200f01425607803024080142f61e822024080044460a00905005074256010030240800479616c0916001130256
  | 6, 0, 8 => 0x1188d020011102560100302408230056010030244700423600c8b0240803c0562282c02408004056024890200f01425601003024080042361180904c0800405600c090208801425600c1a0240800405600c0921008144056010030240821c25600c8602408004056010030240821425600c09210400fc256010030340801c056
  | 6, 0, 9 => 0x1003024060141d6044090200f014946024080500524c256038390240801c056044090200f01492616c560200113025600c91060080040560380901c05074256044390240803c056010030f00b00405601003244081b00560d81602408004056010032400800455623c030400803c05601003024080048e60440903c05074256
  | 6, 0, 10 => 0x780302408018056118090200701425601003244080180560a009020140143360100324408004006010030240800499600c8d020591102560a009020140142e603809020980142560100902006014296010092046118025600c0925c490040560100325808254056010030e40200405600c421280800405600c0904c08164056
  | 6, 0, 11 => 0x10090200126825600c0920861180256
  | 7, 0, 0 => 0x782a00c0902001015c0400c08004a101450700c092100800419095c000a0090201401425601003024570141d095c042800302408004057010030240827c05095c0402408004050a4357010030240801805095c04278030f00800405700c09020010149d085c0400c0904801014257010030240800405271c5e0100920408004057010031980902001065c0402408004050a49b7
  | 7, 0, 1 => 0x100318808004050b9c5e01003024650040570100302465004a9095c0400c4e004050742570109e00c0902006015c0400c09020a829c25716c030245800405095c0402408004050a4a67010030240829405095c5b0240800414014257010030245800419095c0400ca40240800405700c2b024080142f095c03024080046c014217010a30240800405095c040248102001014a27
  | 7, 0, 2 => 0x10030240816419095c04024050bc1d0a42570100302408004b0015c0400c09020052bc2572b8030240800405095c0400c092b401014257010032b00800419095c040a8031280800405700c09020ab2a821095c0400c09020190bc3270a003024080142f095c0400c390240815c0570106b158080044c095c040240815c050a42570100324408004050b9c0400c8d02001014327
  | 7, 0, 3 => 0xc0902001014ba095c0400c0900405074257010030240800419289c0400c09020012e4aa70104e0200101429095c03044090200f014257010b800c0902001015c0400c4e02001014b77010032d80907c01015c0402408004052d42571785b00c0902001015c0302408004052d021701003024010141d2cdc0400c09020b20142f701003024082c4190bdc0400c39024050bc1d7
  | 7, 0, 4 => 0x10030240830001015c0400cbf024080040570d8040b00902001015c0400c082c8010145071c40400c3c02001015c0400c08004b10645071780400c0909001015c0302408004052f8257010010141d14029095c0400c91020010143370100318808004050cdc0400c0902001014bd701003024bc00405095c030240800405084bb70100302001064500c9c2800c0800405140257
  | 7, 0, 5 => 0x100312808004050b9c033203902408004057010093144001429095c0400c090200131c25701003024c600405095c0400c390244500405701003024c5100052ddc0402445004050a4257010030f009020050bdc0400c09020010fcc4701003024080040530dc5e00c0920808004057010030240800405309c040e409020050bc297304030244900405121c0400c0903008004057
  | 7, 0, 6 => 0x10d000c0902001015c03024cf0200f0142570a8030240800405085c0433809020140142e70100315808004050c9c0400c66024080142f73340302408004050cdc0400c09020cc32c25701003024ca00405095c030248202001014a2700c0904c0800405085c09104080040508425700c0902001014c9095c5e0104602408004057010030e40931440015c041180902059014257
  | 7, 0, 7 => 0x1003024080142f35dc0400c09160050bc257010030240b004050c9c03024d6020010142570102c00c0902001065c0400c0902001014d57010030240835005095c0402408004190a4d370102a00c0934801181c03024010641d084257010092040818405095c0400c390244700405700c09210080142f095c0400c0902001014d170100322c0902001015c03024130200103c057
  | 7, 0, 8 => 0x10ce02408050050cdc03024080040539021701003024080040538dc04388090200101425700c840200101450095c0400c093840538025701003158080040537dc041ac090044c07425700c090200137805085c04374030240800405701003024080142f371c0400c4a020010143371e803024080044436dc0400cda0240800419701003024d902001015cd800c0902001014257
  | 7, 0, 9 => 0x10032586602001015c3603809020010142e73a00400c0902001015c0400c09020a90bc2570100302401014b9075c28024080041401425701011024010141d095c0400c09020050bce7700c390240800419085c7a1180902001110257304030e40912401015c090200106429084257304091240101429095c0302408014e60bc217010031600101450095c043940302408004057
  | 7, 0, 10 => 0x10030205901450095c0400c0900405074307078030240800405095c040a803024082acaa7010ec00c09020050bdc0302408004050849b701003024d2004600b9c0400c080142f1403270106b0e40902001131c0400c09020013ac057010ea02408004050c9c0400c09020050bca270100302408004053a5c0400c0902061064257178030ac0902001015c030ac09020012a4257
  | 7, 0, 11 => 0x17804024010141d0a5c9e078030240800405701003024082acaa3c5c03024f00200101425723c030240f0141d095c0400c0800405140a27010030240114405075c5e0a003024080040570100902001014b90a5c0400c083bc050bc257010110e40902001015c0400cee024080040572280302408004050b9c36038090200101435700c0902001014210d5c0400c09020013b4257
  | 7, 0, 12 => 0x1003024083dc01015c0400c090043f0742570100302401014b1075c0400c09348011803370100902001014290c1c0400c0902001064f6700c0902001014f5095c0400c09004603d025700c092080818405095c0400c093cc0101425701003024070141d095c0400c09004053c81d700c090200101421299c04078030240800405701009160010144c095c360380902001014337
  | 7, 0, 13 => 0x1003024010141d37dc040b003024080142f701003024fa00405095c04024080142f0a4d37000110240803c0509580400c09020ab2a82e700c090142f07421095c8f00c390240803c05723c090200f01429095c0400cf9024010141d70100902001144050a5c8a00c090200101433700c090205701421095c0402481004051802571e803024081102f095c043e00302408004197
  | 7, 0, 14 => 0x10030240840451015c0440003024010141d7010ff02408004fe095c0400c42024080041970100302408004fd2e5c0400c09020010fcb77010091600105005095c0400cda024080142f700c4e0200101421095c7a00c0800444140257010030e40902007015c0400c09020fc014257010090200701429095c0400c09004051541d70100902001014f20a5c0400cfb02408004057
  | 7, 0, 15 => 0xc39024080142f085c09020050bc29084257010030240101506095c0400c09020aa414257010030250402001015c0400c09020012a5037011020243e02001015c040b003020010145070102a00c0900419075c0402001014500a4d3700c010141d14021095c0400c3902473004057010032340800419095c0400c39024080043f701009020010fc29095c0402408004052c4297
  | 7, 1, 0 => 0x10030240818405429c0440009020010142970000e0240801c0509585e0100302458004057010110240800405251c03024c51000508425723c030240803c05249c0400c094240800405700c092080800405421c0302445004050842570100902001014550a5c5e00c0921008004057304031284900405095c0402408004050a4df701003024082acaa0cdc0400c0902c01015077
  | 7, 1, 1 => 0x10090200113111095c041188d02001014257440030240803c05095c0400c0943c05438257010030250d00405095c0400c910200101432701003024d200460095c040a80902001064297010030240800405431c0400c62020010143271a0030240800405095c0800405140290842570100910408004050b9c041ac030240800455701003024080040542dc03024450040f014257
  | 7, 1, 2 => 0x10031580800419095c0400c09020013f45570100910408004050cdc0400c09020050bcf67010030e4090200108dc8f00c090200f014947011150e40945001015c0444c03024080041970110200c0911c01015c5e0100302408004a971780400c0902059015c040b009020010144c701003024010641d0b9c030248200405180257010030251202001015c0400c0818405140257
  | 7, 1, 3 => 0x102c0240800414015c0402408004050a51a70100302408464aa095c043a809020052a825701003024010641d0cdc0400c0902001064e6701003024082acaa095c0400c0902c0106425701003024010141d41dc0400c09100054602570100902001064290b9c04338090201401430700d170240800405085c5b00c5602001014257010030240800405459c0400c0902098014257
  | 7, 1, 4 => 0x10411380800405095c0400c0911401014bb70102a00c090142f075c0001003024080180560d8031080902001015c03108090200101444701003234080142f095d1e01003024080040570100310809020050bdc0400c0902001014b470102a00c0902057015c0400c090211d014257470030240800405095c0400c4a0200101432746c030240800405095c6b024080044c084257
  | 7, 1, 5 => 0x17803024010141d085c11024080040f0142570100902001064290cdc0400c0902001015207010031080800405141c0402408004050a50770102a00c4e02001015c04024810040507425700c0902001014b9085c0400c09020010151f7044090200101421095c0400c54244080040571787a00c0902001111c7a00c0902059110257010ea0246500405095c043380902014014327
  | 7, 1, 6 => 0x4a4090200101528095c04024080040549c257010030240800526095c0400c090212501425700c0902001014210c1c03024080040549021701003020190bc50095c0400c0902001065237010ea0240800419095c0400d220e408004057010030240848405095c0400c96024080fc2570102a00c010141d141c0400c0902001064487010031f83902001015c5f0380902001014257
  | 7, 1, 7 => 0xc090200701421095c0302408004053c821701003024050bc1d0b9c5e02408004050a421700c0902001064b4085c040a803024c510005701003024080142f4b5c040e4092040800405700c090200114405085c0400c09020570142e70102a00c0911401015c0400c09020010152c7010093144110005095c0400c090212b0040570100302408004054a9c040a809020050bc297
  | 7, 1, 8 => 0x105a00c0902001065c0402465004050a42570102a00c0911c01015c0400c09348011803271780400c0902061015c03024080043f084257038090200101c05095c0302408004052c42170100313808004050b9c5b00c0900405074257010030252e00405095c0400c09004190742570111300c09020050bdc3603809020070142570102a02001014500a5c360380902001014327
  | 7, 1, 9 => 0x10030253502001015c04024080142f0a42e700c09020010142137dc0400c0902001015347010030240800405391c8a00c090200101432701003025334c801015c0400c09020570143370111300c0800405141c03024080040508531700cf90240800405085c0402408050054c0257010030240818405289c0400c010141d1402e701003158080142f095c0400c090212f004057
  | 7, 1, 10 => 0xc09208010141d095c5b02408004050a42570100302445004050b9c0400d3a02408004057010030253902001015c0400c094cc1f004057010811880800405095c0402408004190a425701003024050bc1d0cdc0400c09020053982f7010030240b0142f095c0400c09020014e00570100302408004192ddc0302408004051542170100302408004194ddc0402408004054d8257
  | 7, 1, 11 => 0x100800405140290b9c0400c09020052702f701003040080040f015c0400c090213c01425701046024010141d095c2a00c09020010642173042a00c0912401015c0408809020010144470100313808004050cdc0400c91020052a825701003024c5100050b9c040a8032400800405700c094ec4900405095d0000c09020010142171e8030240800463095c5b00c3902408004057
  | 7, 1, 12 => 0x1003024080040550dc0920808004050a4257010030240800405509c0400c4e0044001425701009020050bc290cdc0400c09020ab2a832700c090200101541095c0400c0800405500257010034fc090206c015c0400c09020010153e7010a3024080142f095c0402408004050a4db7010090900101429095c0400c09004050753d70100300405074500cdc0400c0800405398507
  | 7, 1, 13 => 0x100800405140290cdc044080302408004237010032340816405095c0400c09004a10141d7010030240818460095c0400c91020010642570acea0240800405095c0400c6202001064257010460e40902001015c0400d440240800405701003024c5100050cdc043a809020050bc2570100302445004050cdc030e4092080800405701003024080142f121d150251400405084257
  | 7, 1, 14 => 0xc09020050bcb4085c0400c090205701425700c0902001064210b9cc100c09124010142e71780400c09020190bdc0400c09020010154b701003024080054a015c0400c0800405140487524030240800548095c0400c090040551c2575182a00c0902001015c0400c0902001015457010030240800406015c0402408004050a53d71e8030241302001015c5e0100323408004057
  | 7, 1, 15 => 0x10030240800419251c8f0a8030240803c0571780400c0800419141c0400cc5138400142570105a00c09020050bdc0400c090215001425701003024080142d095c041ac09020011302e700c2b024010141d095c00078030240800405601003024080040553dc0400c090142f0742570100302408004e9065c045380302408004057010030240800405535c035300902001014257
  | 7, 2, 0 => 0x1003024080040554dc0400c09020050bcb7700c0902001064210cdcc100c091240101433700c09020010142141dc0404409020010142e75480e0240800405095c0402441020010fc2570102a00c0902007015c0400c5616001014257010560200105005095c0400cbf024080142f700c0800405140b4085c0400c090200154405700c821880800405095c040244102001014327
  | 7, 2, 1 => 0x558030240800405095c041ac0902001130337010030240800405555c0400c092c8010141d7010030244500405095c0400c09004b10641d70ac090200101429095c0400c4a020010642571e8032340800444095c03024130204900405701009020050bc29095c04168030200101450701003024010641d0c9c2800c0900405074257010030240800554095c040a803024080043f7
  | 7, 2, 2 => 0x101102408004050cdc0400d5c02408004057010030580902001015c0400c39024080055b7024810200101421095c5e01003158080040570100302001014502ddc043380902014064257010030255a00405095c0400c09020141b0057010030240800405565ccd00c091240101425701003024c510005095c2a00c09020050bc217011580240801557095c033200902001014257
  | 7, 2, 3 => 0x10031284900405095c040e40900405074297228030240857c05095c0400c09020070142e71780400c0902c01015c0400c0902001064d370a8030200101450085c04024d220401180257010030244700405095c2800c39024080040570100902001064290c9c0400c090215e0142570106b0240815c4c095c2802408004050a425723c030240803c050b9c0302408004050855d7
  | 7, 2, 4 => 0x10030240801c050d5d660100302408004057010031980900405075c0400c0902001015657010030256400405095c0400d6302001014257010030240800405589c0400c91020050bc2570100302408005610b9c0400c09020010fc2e7010030240801c050d1c0400c62020050bc257010030f00900405075c030246500405084257580030241302001015c0402408004b1064297
  | 7, 2, 5 => 0x100302408004055a9c040f00902001014297010030200101569095c0400c0925c08004057010030240801c050cdc0302484004050742570d80e0240800419095c035a0090200101425759c031080902001015c030240800419084257010030200101450249cc100c09124010142570100345c0902001015c8f00c090200f0143370102a00c090200108dc03024080142f0842e7
  | 7, 2, 6 => 0x228030240800419095c04198090200101429700c09020010142136dc03024240040508425701003024010141d5bdc0302484020010156e700c0800405140210b9c0400c09020010fc33701003024080142f251c5e01003020050bc507010030256d02001015c0400c09004055b0257178043a80902001015c043a809020012a425701003020010156b095c044080302408004197
  | 7, 2, 7 => 0xc390248402001015c0400d7502408004057010030200101450251c0921008004050a425701003024050bc1d0c9c044080302424004057010030240101574095c030248402001014b7700c200e40902001015c03024080142f0843370100302408004055cdc0402514004055c82570100302408004055c5c0400d7002408004057010030240815c050c9c0400c0902001274197
  | 7, 2, 8 => 0xc0902001014214f5c03020010145008433700c093488200460095c04024085dc010642570117600c0902001015c0400c39024580040570100313808004050c9c460240800405084257010091600101429095d4600c09020010142570111502514004050b9c0400c09004a907425701003024590141d095c0400c4a020050bc25701003024080ec050c9c0400c09020011b0197
  | 7, 2, 9 => 0x10030258002001015c04024080142f0a43275fc03024080157e095c0400c09020010157d7010030257c00405095c0400c09020010157b701003024080157a095c0400c09314055e42570100300405074500c9c0400c0902057014df701003138080043f095c0400c9100801014257118090200103c05095c0400c09020010152470100302408004055e1c0400c0900405074a27
  | 7, 2, 10 => 0xc090200128405085c0460c090200101425701003024c5100050c9c0400c0902007014257010036080902001015c044540945001014337010030240800405605c0400c0911401014327010030e40902059015c0402408004a90a4257010ce0201401450095c0400c0902001064b47010090205901429095c0400c09020050bcd3723c030240803c05095c0400c0902001144057
  | 7, 2, 11 => 0x100302408004054c5c7a00c090044407425701003020010145034dd8600c0900405074257010030247300405095c0400c09314400fc25701003024080040508dc0400c09020010fc2570100800405140290c9c0400c0902001014b1701003024082ad85095c0461009020010142570100302408004192edc0402408004050a4a27338280240805005095c041b43902408004057
  | 7, 2, 12 => 0x1003024082acaa4f5c040244102001064257010030240800405625c0400c09020010158870100302408004194a9c0400c093140814405701003024d21802f095c0440803024080142f70102c00c0900405075c04024080040561c25701009004050742934dc0400c09020050bd0b7010030240800405155c3603809020050bc2570102a00c0919401015c03024080142f084257
  | 7, 2, 13 => 0x100920408004050b9c0400c09020052742f71e8090200111029095c8a00c09020050bc257010036400800405095c040a803024080041970d80e0200101450095c0400c090200163c2571780400c9102001015c0400c090058e6342571780400c6202001015c0400c090218c014257010033680900405075c0462c0302408144057010030258a00405095c0400c0904c08004197
  | 7, 2, 14 => 0xc09020b200405085c0400c0902001064f170102c02408004050a5c0302408004b106421700c39024010141d085c0400c0964801014257024010141d0a421095c0400c090206c0142f7010033480118050095c0302408004190843273040302449004050c9c0400c6202001014a27010030240800405645c5b0a803024080040570104602408004052edc7a00c3902408004447
  | 7, 2, 15 => 0x1003024610141d095c0400c09020010159870100302465004050b9c0400c090200108c2570100302408004de065c043680902001014297010031500902001015c0400c0800405274507228030200101450095c041ac09020011303270102a00c0909001015c0400c09021972a8257010030259602001015d9500c4202408004057010030240800405651c0400c09021932a8257
  | 7, 3, 0 => 0xe4090200101429085c0400c090040567c25701003020010159e095c0404409020010143270100302408064e60bdc0400c09194010149b70100920408004050cdc0400c0800405674257010030240800405671c0400c09020010159b70a8030248202001015c0400c0902001064e4723c110240803c05095c041680e024080040570119a00c0902001015c0400c0902005664257
  | 7, 3, 1 => 0x1003024080142f2edc0400c3902408184057010090206101429095c03025a3124010142571780400c4a02001015c7a00c0902007014257010030240800405689c0400c09020010151a700c3c0240800405085c5b00c09020010142e70106b024080044c37dc0417c2a0240800405701003025a100405095c0400c096800101425701003024080142f2d1c042780302408004237
  | 7, 3, 2 => 0x23c030240803c050c9c0400c0902001015a870100302408004190d5c0400c0800405140b470100302424004050b9c0400c0902001015a770100302408004194f9c046980302408004557178043380902014015c0400c0900405074f6700c660240800405085c030244900405694257690030240803c05095c0400c091940101433701003024080041926dc0400c082acaa140257
  | 7, 3, 3 => 0x10031080900405075c0402408004053d829701003024080043f0c9c03024080040524c2570100302413020050bdc0411809020010142e701009104080142f095c5b00c0902001014337010030240800419299c030245800405084257010030240801c050c9daa010030240800405700c0920808004050b9c0400c0800405140bb70100302408004056a5c041ac5a02408004057
  | 7, 3, 4 => 0x10410200101450095c0400c090642f0742570100302408015ae095c03024080142f08432700c090204901c05095c5b00c09020570142570a8030ac0902001015c5b00c0902001015ad70100302424004050cdc0400c6202061014257010030240815c19095c0400c8d004050742570100302408005ac095c0400c090215f0142570102a00c09020050bdc0400c09020050bdab7
  | 7, 3, 5 => 0xc2b02408004056d5c5e01003024d20046070104602408004050cdc030240800405084a270100302408378050bdc036d00902001014337010031380800419095c0302408005b36c825700c0920808004050cdc0400c09020050bcf1700c09021b100405095c03025b002001110257178360380902001015c0302408004a908425700c090205901421095c0400c09020016bc057
  | 7, 3, 6 => 0x1009020190bc29095c5e228030240800405700c0902001015bb095c0400dba0240800405701003024d200460289c040a8090040507429701003024080142f391c0423408004050a42576e4030240800405095c0400c0900405075b87010030041907450095c0302408004056dc2570a02a00c0902001015c0400c09004056d82570104202408004050a5c030200101450084327
  | 7, 3, 7 => 0x10030200101450391c030ac09020010142e70111502514004050c9c0400c09314400642570100302408015c1095c0400c0902001064257010030240870005095c0400c0902001065557010030244500419095c046fc030240800405701003024086f801015c0400c08004056f4257010030200137805141c830a80302408004057010030e409020190bdc0400c0902001015bc7
  | 7, 3, 8 => 0x100302408005ca015c0400c39025c90040570100302401015c8095c0471c090040571825701003158010141d095c0400c09020050bc357010030240800405715c04710090200101425700c2b024080040526dc0400c0902001015c37010080041914029095c0400c08014e60bc50701003024080142f26dc0400c09020057082570111300c0900405075c5b00c0902001014257
  | 7, 3, 9 => 0x100302001014500d5c0336809020010142170100302408734aa095c0444c090200101429700c2b02408004050cdc0400c09004053981d700c092080800405095c0400c09020050bca67730030240800405095c04024010141d0a42e70b0030240800405085c090200101429084d3700dcb0240800405095c2800c09020010142e71780400c09020ab2a9c0400c0931465014257
  | 7, 3, 10 => 0x100902001014e60a5c040240b004050a42570a00302408004050cdc0400c0902057015d17010030240874005095c040a80302458004057304030244900419095c0415808004050a4257010030240800495015c0e024080040518c2570a8030248402001015c0400c0902059014bb7010030240873c01015c041180911401014257011ce00c0902001015c092104102001014257
  | 7, 3, 11 => 0x1003024d218460095c0400c09020015cc197754030240800405095c0400c09021d42a82570100302408144052a9c0400c090200174c257010030142f07450095c0400c09021d2014257178040244102001015c043a809004050742571ac5b024080044c095c0400c090040507448700c090206101421095c0400c0815c0514025701003138080142f095c04024010141d0a4337
  | 7, 3, 12 => 0xc0900405074b4085c030240800405085d971e80302408004442edc0400c09114050bc2571780400c0900419075c03024080044476025700c0921008004050b9c0400c09020012e419701003024080040575dc0404409020010642570100920408004050c9c0400c39024080180570104d00c0902001015c0400c0900405075d670102a00c09020012a5c040a80302408164057
  | 7, 3, 13 => 0x10030240816405775c0400c09020010146a7010030240877005095c03024080040576c25700c0902001014f6085c04020050bc500a42570100302465004050c9cc100c42024080040570100302408004190c1c0400c0a02408004057010090200101429121c3600c09114010142570100302458004050b9c030240800405085da700c091140101444095c0400c09020050bc257
  | 7, 3, 14 => 0xc0921008004050cdc2800c090200101425702408004050a4b4085c0400c09020013c8197010037840902001015c0302408004057802171780402408004190a5c0400c0902001015df723c030240803c19095c0400cc510005140257010030240800451065c0400c090200156c25701003024d2005de095c0400c450040514025701003258080ec05095c0416803024010141d7
  | 7, 3, 15 => 0x20c030240800405095c0400c0979808004057010037940902001015c0400c0902001015e4700c420240800405085c0400c09020012c41970100302458004050cdc7a0a80302408004447010090040507429095c5b00c090200101432701003024010141d2ddc0400c09020012a42e70100302408164050b9de300c09020010142570100302408005e2015c0400c0902007064257
  | 7, 4, 0 => 0x16c03024080040537dc030240800405085e87010030240800455065c0400c0902001064df7010030245815c05095c7a00c090200179c25700c8d0200103c05095c03024080642f08425730403024490142f095c0400c0909001014327010033e40902001065c03108090200103c0570a803024010141d085c04168090200101429700c8d0200101421095c0400c09020012a49b7
  | 7, 4, 1 => 0xc097b40800405095c0400c09008010142570110000c0902001065c041ac090204c0bc257010030258a00419095c032104e0200101425700c0902001014217b1c0400c09020012a43370100302408164050cdc0302482020010143270a003024080040509dc0400c0902001015eb70100902001014292ddc03025ea0200101425701003024080142f5a9c0400de902408004057
  | 7, 4, 2 => 0x102a00c0902061015c041ac080044c1402570100302408014b90bdc5e010030240815c05701011024080142f095c7a00c09020011102e701003244010141d095c030240800405085f1701003188010141d095c0302408004057c02577bc030240800405095c2a02408004050a421700c080041914021095cc100c49004051402570104602408004050c9c0400c0902001015ee7
  | 7, 4, 3 => 0x10110200101450095c0400c09020050bc3071780400c4e02001015c0400c097d8080040570000400c090200108d91300c090200101421700c093148410005095c030248402001014257011150251400419095c03024087d4057d02570100902001015f3095c03024010141d0842e759c030241302001015c5e01003024050bc1d700c200240800405095c03025f202001014257
  | 7, 4, 4 => 0x10280240805005095c7a00c09020011103370100302408144050bddfb0100302408004057010032443902001015dfa00c09004057e425701003024010141d251c5e0100300405074507010030240800405371c0400c0902001015f8700c560200101421095c0418808004050a4257010090200101429249c0400c4a02001014487010030245800405095c0400c097dc01180257
  | 7, 4, 5 => 0x103100c0902001015c0400c090205901425700c2b02408004050c9c2800c09020010143071780400c0911401015c0400c091145901425701003024080040539dc0400cac0200101425700c0900405074210cdc03024080040539821700c0902c0101421095c0400c09020053c82f70100323408004052edc0902001014290842e70100302001014500c1c5e01009020050bc297
  | 7, 4, 6 => 0x10030240800405809c0400c0902001065a770100380409020012e5c0400c09800017fc257078030e40902001015c040a803024081f405701003128010141d095c8f00c0803c051402570100302408004057f9c0400c09020610142e701003024087f405095c0400c080045101450701003025fc00405095c0400c090203f0bc2570100302408014b10bdc5e01003024c5100057
  | 7, 4, 7 => 0x110200c0902006015c0400c09020051542f70a00302408004050c9c0400c08004052c4507010030240800405811c0400c09020050bcdf701003024080041941dc0400c090200180c257010ce024140141d095c043b00302408004057010030200701450095ca000c0902001014217010033e409020050bdc0400c08004053c8507010090200101429251c5e0100800405140297
  | 7, 4, 8 => 0x106b024580044c095c040a803024080642f70100302408184050cdc03020050bc500842570104a0200101429095cea024080040508425701003024010141d34dc0400cf9020010145070110000c09020050bdc0302408004050844870102a00c8d02001015c0400c09194052a82570100900405074290c9c0400c090220501425702408004050a4210cdc0400c080043f140257
  | 7, 4, 9 => 0x1003024080060a015c0400c096c001180257010030240800405825c03024086c401064257178030240800419085c5e30403024490040570110000c0800405141c7a00c0902001110257010030240801608095c0400c09020010660771e8030244500444095c043383902408050057010092040800419095c0400c0902001818057010030200101455141c0400c0800405140df7
  | 7, 4, 10 => 0x1003024080040583dc03024080040583825701003024080142f671c0440803024010141d701003024080159b0bdc5a00c0902001014217010ce00c0902051015c0400c0919401064257178041ac0902001131c0400e0d024080040570120c02408004050a5c0400c090220b0142570d80e024010141d095c03024010141d08425701115025140142f095c040a80302001064507
  | 7, 4, 11 => 0x84c030240803c05095c03024840200101432700c0902001014212ddc04278031940101425701003024010149d075c030380904c0800405722803024010141d095c0400c090221200405701003024080642f0b9c5e0101102408004057011154500101450095c092088102001014257010030240800611095c0400e1002408004057010036e80902001065c0400c8d020010142e7
  | 7, 4, 12 => 0x10030e40934801181c0400c08004191402e7010093480118029095c0440809020010142970121900c0902001015c0400e180240800405700c09210080043f095c030240803c0585c2570100302458004050c9c0400c090046c0141d700c098580101615095c040a803158080040570d80e0e40902001015c5b00c090200106425702408004050a421095cc100c0900405850257
  | 7, 4, 13 => 0x1788f00c090200f015c8a00c3902408004057012200251400405095c0400c09020190bc33701003024080142f41dc0400c090040587c257010030261e00405095c040a8030240b00405700c090200101421345c030244900405874257010030242400419095c0400c8d02001014337010030240800405871e1b00c0902001014257010030240818405095c048680902001014257
  | 7, 4, 14 => 0x100302001064500cdc0318808004050842571780400c09020010fdc04400090200105005701003024010141d2d1c0411809020010642570102a00c0902006015c04024080046c0142971780400c0902007015c0400c09020012a43270100302408164050c9c0400c0916001014df700c092080800419095c0400c092acaa074257010030240800622095c030240800405884257
  | 7, 4, 15 => 0x1009020ab2a829095c030ac09020052a825701003025cf09001015c0400c09020018940570105a0240845001015c5e00c09020050bc217010033486200460095c043e0030240800405701003024084046c015c0400c0900405074bb701009204080142f095c0400c56020010142e701003890010141d095c0400c090040588c25700c910200101421095c0400c09020010653d7
  | 7, 5, 0 => 0x2280302408004058a5c030240800405084947178030200101450085c0400c09020010162870100302408004a1065c0400c09194050bc257010034883900405075c0420408004051402570100902001014292d1c0400c0902001015e07010030240b004050b9c0400c090200189c2578980400c0902001015c040a803020050bc507010030e409020ab2a9c0400c090207d014257
  | 7, 5, 1 => 0x122d00c0902001015c0400c09020018b025700c098ac0800405095c0400c09020190bc257010110240803c05095c040a803024010141d71e80302408004440c9c0400c09020010162a74081e00c0902001015c0400c8d114010142570100315808004050cdc0400c4202408004057010030241300405075c0402441004050742570100902001014292edc030ac0919401014257
  | 7, 5, 2 => 0x10ea02408004050b9c0400c09004058cc2570100302408004057b1e3200c09020010143370100302408004058c5c0400c098c00118025700c4a0200101421095c0400c5602057014257178044540945001015c0400c098bc010142570100302408004057a1c0400c0902c0101433700c2b0240800419095c5b00c09020050bc25701003024088b801015c03024010141d084327
  | 7, 5, 3 => 0x23c030240801477095c5b00c0800405140257011520240805005095c0400e38020010142570107800c0902001015c0400c09090050bc257010030240137805075cce0240805005084257010030240800637095c040e409104080040570100904c08004050a5c0400e36020010142570100302408004058d5c0400c080142f1402e70100910408004052dde340100302408004057
  | 7, 5, 4 => 0x1003024053982f075c0302482020050bc25702408004050a4210c9dcc00c09020050bc2570123c00c094c801015c0400c0910c0800405701003025c900405095c0400c090200f1440570100302408004057c5c2800c090200106425701003024010141d391c0400c09020010163b70123a0240805005095e3900c09020011102570102a00c0931801015c043a809020010149b7
  | 7, 5, 5 => 0x1003024080142f4f5c0402514004058fc25701003020050bc500cdc0400c098f801014257010ea02408004050cdc4602408004051102570100302408184050c9c0400c0800405140db701046024080142f095c0400c09020010163d7010030240800419791c04038090200701425701003024082c801065c030240800405084d37010030e40900419075c04024010641d0a4257
  | 7, 5, 6 => 0x103902408004190a5c0402408014e60bc29701003024010141d0d5c0400c090200190c257010460200101450095c0e024080040590825701003024081003f095c0400c0902001130b97010090200101429391c0400c099040101425700c820200101450095c0400c09004050749b7010030240800640015c040a803024083500570100902001378050a5c0400c098c040014257
  | 7, 5, 7 => 0x1003024010141d299c03024d200460084257010039180800405095d0200c09020010142170100302408284050bdc0400c0902001016457010030240800405399c0400e4402408004057010030f00902001065c0400c08004051413d716c09020010144c095c040a80318808004057
  | 8, 0, 0 => 0x1003920090200101433801003024082ac010153d801003024080064701425801003024d20040507425801003024c5020400142580100302408114010142581c40302408004050842580100302408004054c02580100302408014aa0bc25823c0400c090200106425801003024087d40101425801003025b0020010142580100302408004052d025801003024010141907425801003038090200106425801003020010141d140258
  | 8, 0, 1 => 0x1ac5b00c0902001014258010030240892c010142580100302413020010142580106b00c09020010642580100302408004057d02580100392809020050bc258010030240807c010142580100302408004cc0142580000400c080142f140257000043a80902001014257010030e409020010141980100902001014190a42580100302001014aa14025801003024084c8010142580100302408004059242580000402408004050a4337
  | 8, 0, 2 => 0x100302408004050a43281780400c09020010144c80100393809020010142581e803024080040f0142580000400c090040507425701003024080064d0142580100902001014299302580000302408004052d0217010030e409348080040581e80302408004050842580100934808004050a42580005e01003024080041970100302408004190bc258010030240865c010142583040400c0902001014328010030240864c01014258
  | 8, 0, 3 => 0x1003024080040539025801003024080040508432800c9602408004050842589480400c09020010142580100302408004055e42580100302408004fd0642580100902001014299442580100302408450010142e8011a60a803024080040580000416803024080040570109e0a8030240800405830403024081240101425801003024082ac050bc25801003024080065001425801003024080058e014258010030240893c01014258
  | 8, 0, 4 => 0xc09020490040508425801003024080044001432801003024080040595425800c0e024080040511025801003025a3020010142581780400c09020010500580100395009004050742580100334862020010142580100303809020050bc2580102a00c0902101004058010030e409020010642580000402408004050a42570125300c09020010142580100302408014e60bc25801003024080040f01432801003020ab00405140258
  | 8, 0, 5 => 0x4540302408004050842581c4040a803024080040581e80400c0902001014bb801003024080040576025823c0400c08004051402580125402408004050a42580100302408006560142580109e00c09020010142e80100303808004051402580100302408004057782581780400c09020010141d800c09020490040f01425801003024084500101433823c0400c09020050bc2580100302408004056942580002a00c0902001014217
  | 8, 0, 6 => 0x100302408005b30142580106b00c08004051402580100302408004057e42587e80400c09004050742580109e00c09020010143380000302408004050842e70100302408004059602580005e01003024080142f71780400c0902001014aa80100302630020010142580106b00c09020050bc258010034880902001014258010030240895c010142580000400c9102001014257010ce00c0902001064258010031f80902001014258
  | 8, 0, 7 => 0x10030e409020050bc2580100302408004059682580000400c09004050743270d80400c09004050742580100380439024080040580100302401014440742580000302408004050843371c40400c09020010142e80115800c09020050bc25801003024089640101425801003024083f4050bc2581e8040a803024080040580100302408004055f82580102a00c09020011440580005e010030200101450701003020010142f140258
  | 8, 0, 8 => 0x121300c09020010142580100902001014440a42580100302408734010142581c40400c090200101433801003024080040597025801115024084500101425800c0934808004050842580102a00c09020010145580106b02408004051302580000433809020140142571780400c09020ab0040580102a00c9602408004058010030240803c1401425801003020013f40514025801003024080065b01425800c090200101419084258
  | 8, 0, 9 => 0x10030260002001064258010ce00c09020050bc2581780400c0e024080040580125e00c090200101425801003024080040585c2580102a00c0902049004058011a600c090200101425800c0902001014216c82581e80400c09020010142e80d80400c39024080040580000402408004050a43270100302408974010142580100392009020010143280d80402408004050a4258010030e409020010144480100302408004602a8258
  | 8, 0, 10 => 0x10030240800405634258010030240875001014258010ce00c08004051402580100302408100052a8258011150a803024080040580003603809020010142571e80400c09020010143380000302408004050842570100325809020010142e80106b00c0916001014258010030240803c052a82580106b02408004140142583040400c09020010642581788f010030240800405801003024c50040507425801003024080041929c258
  | 8, 0, 11 => 0x400c09020010149d70100302408004055842580008a00c09020010142570100302408004050fc258178041ac03024080040580100302408004190842583040400c0912401014258010030e409314080040580100931408004050a42580100302408124010142e801003024c502001014b783382800c09020010142580000400c09348011802570000440803024080040570100302408004190a42580100325809020010149b8
  | 8, 0, 12 => 0x100302408450010143280100302401014600742580100302408006610142580100302408124010143380111500c09020010142e800c0902001014214a02580100302408004400642580100302408004055c82580000400c09020011b005700e5402408004050842580100302408004052e425801003024080040598025801003024080040f0642581780400c09020010142f8010032580902001014338010030265f02001014258
  | 8, 0, 13 => 0x9940400c0902001014258010030e409020010146080111500c09020010143380100902001014600a425801003024080142f55c2580102a00c09348080040580100302408990010142580000400c0902001014b471e80400c09020010142581e80400c09114010142580100302408194010142580100302408004510142580100302408006630142580000400c09020ab2a82570102a00c0902001014198010039880902001014258
  | 8, 0, 14 => 0x100302408090010142583040400c08004051402580100302408004059a02580100302408004050642e801003024080040515425801003024080142f0a4258010033e409020010142580109e00c090200101432899c0400c090200101425823c0400c090200f0142583040400c09020050bc258010030240800405998258010ce024080041401425801003024080040532c25801003024e1004050742580100302408004052c4258
  | 8, 0, 15 => 0x1003024d2020010142e80d80302408004050842580100302001014500a425800c090200101444084258010034fc39024080040580102a00c090200106425801003024080142f084258000040a8030240800405701003024081240101425801003024080040590825817804338030240800405801003024010141d38025801003024080066a0142580100302669020010142580000400c0904c08004057000040244102001014257
  | 8, 1, 0 => 0x111500c0902001014258010030200103c051402580100902001014299b42580000400c0902001378057010030266c0200101425801003025330200106425801003258093140801425801003024010144c0742580100302001014500842580100302408100050bc258010030240800405064338010039ac090200101425801003024082a0010142580000400c0900419074257010030240803c050bc258000030240800405084327
  | 8, 1, 1 => 0x59c0400c090040507425800c093140800405084258010030240105005074258010030e409020010144c89b80400c09020010142580000400c390240800419701003020011000514025801003024d2020010143380000402408004190a42570100392009020010642581c40400c09020010143285800400c09020010142580000400c09020053982f70100302408004053d02580102a00e54024080040580000400c0902001014e47
  | 8, 1, 2 => 0x100302401014aa074258010032580902001014328178c10100302408004058010030e409020010141d801009020010141d0a42580000400c09020570142570102a00c09020050bc258010030e40902001014f6859c0400c390240800405859c0402408004050a4258010030e409020010500580100302408004050642580100395009020010142e80100302408330050bc2581e80400c090200101432801003024082ac012a8258
  | 8, 1, 3 => 0x1003024cf020010142580102a00c090200101444800c0902001014600842589c00400c09020010142580100302533020050bc258010039500902001014a681780400c09020010142980102a00c08004051402580100302408004054602580100395009020010143380100302408004056c82580100302408004059bc2580100302408004059302580123900c090200101425801003024d2020010142580000400c090142f074257
  | 8, 1, 4 => 0x1780400c090200103c05801003024080040579c258010034cc08004051402580000400c39024080142f700004024080142f0a42570100392009020050bc25801003024089c801014258010030e40902001014aa81780400c09020010142180100902001014aa0a42580100302408004059442589c40400c09020010142580000400c010141d1402570100302408450010642580100302408124010143280d8040a80302408004058
  | 8, 1, 5 => 0x100302408004051102e80100302408160010142580100931441020010142580109e00c09020010642580100302408004059d42581c40400c090200101507801003024ab004050742580100302408004058742580111500c09020010143280000402001014500a42571780400c09020011000580127400c09020010142580000400c0931440014257010039cc09020010142580106b00c56020010142580000400c0911401014257
  | 8, 1, 6 => 0xc100c09124010142570100302408004059e02580d80400c0902001014358010030e409020ab00405801003026770200101425801009020ab004050a42580100302408404010642580109e00c09090010142580100303809004050742580127600c09020010142580118b0a803024080040580102a00c09314080040580105b00c09020010142580d80400c09020010142e8011c700c09004050742580100302408004053982f8
  | 8, 1, 7 => 0x100302408004052c41980100302408450050bc258010030383902408004058000041ac090200113025701003024080040506432801003024080142f5f8258010036d00902001014258010039ec090200101425800c09020010144c08425801003024089e8010142580100302408004059e42580d80400c090200101433801003024820200101425801003024080040511033800003024080041908425723c0400c0900405074258
  | 8, 1, 8 => 0x100380409020010142587e80400c090200101425801003024010142f0742580100302408004051dc258010ff00c090200101425801003024d2020010143280000400c0902001014b970106b00c09004050742580100302408004570142581c40400c090200106425800004044090200101425723c0400c390240800405801003024010141d71825823c0402408004050a42580100302408004a101425801003024c5020010142e8
  | 8, 1, 9 => 0x400c09020011440570106b00c39024080040580106b02408004050a42589f80400c090200101425800c09020010141d084258010032d8390240800405801003024c5020010143380100325809020052a825801003024080067d01425859c0302408004050842589f00400c090200101425800c09020010500508425801003024080043b0142580100302114004051402580102a00c09020010146080005e01003024010141d7
  | 8, 1, 10 => 0x1003024c5004400142580100325809194010142580000400c0902007014257010030ac09020010142580000400c0902001014f270d80400c09020010142580100302408004059fc258010030240800405110258010030e409020010142f80005e01009020010142971780400e480240800405801009020010142f0a42581e80400c090200106425801003024013f4050742580008f00c090200f0142570109e00c09020050bc258
  | 8, 1, 11 => 0x3024080142f0842570102800c09020010142580100325809020010642580000400cf902408004057010033144e0200101425800c0902001014aa08425800e8102408004050842584400400c09020010142580100302408404050bc2580100302408004051802e801003026800200101425801003024082c8010142580100302408004b10642580000400c09020010fc2570000400c0902001014b17010030e40900405074258
  | 8, 1, 12 => 0x100302408124010642580100302684020010142580100302408004052a4258000030200101450084257010030240800405a0c2580109e00c96020010142580103902408004050a42580000440003024080040571e804118090200101425801003950090200101432801003021010040514025823c0400c09020010149480000400c0902001014557010090200101429a08258010030e409020013f405801009020013f4050a4258
  | 8, 1, 13 => 0x10ce00c3902408004058010ce02408004050a42581780400c090211400405800c09020ab004050842580111500c09020010642580128600c0902001014258000044540945001014257a140400c090200101425801003024082a0010642580118b00c09020010142581c40400c09020050bc258010ce00c090040507425801003024c5020010142585240400c0902001014258010030240800405180338000040a80302408004197
  | 8, 1, 14 => 0x1009348810200101425801003024080142f32c2580102a00c09020010141d8010030240800405a2425800c0e02408004050842580100302408004051302e80100302408004054442580d87a00c09020010142581e803024080040511025859c040a803024080040580000400c09020010642e71e80400c09020050bc2580105f00c09020010142580100302484020010142580128800c0902001014258010030240800405a1c258
  | 8, 1, 15 => 0x102a00c42024080040580d80400c09020070142580d80400c090200101432800c960ac09020010142583040400c09020010144880000400c090200106433717804278030240800405823c03024080040f014258010030240800405110328010030240800405a2c2580100325809020050bc2580128a00c090200101425823c03024080040508425801003024080040518025800c0e024080040f0142581e80400c0800405140258
  | 8, 2, 0 => 0x100302408004057fc25801003024d2020010642580100302408004050742e80000402481020010142571ac0302408004050842580100302408384010142580d803024081240101425800c090204900405110258000040a803024080142f7a340400c09020010142580100302408124050bc2580100302408004140142e80102a00c0902001014aa8010030240800405130338010030240800405a30258010030240800407014258
  | 8, 2, 1 => 0x5fc0400c090200101425800c09020010142185425801003024010141d0a42580111500c09020050bc2580000400c091940101425701003024080041401433801003024080068f0142580123c0a80302408004058000040a80302001014507010030204900405140258a380400c09020010142583040400c09004050742580005e00c0902001014217010034fc090200101425800c09020010142f0842580100302408004052a8f18
  | 8, 2, 2 => 0x1003244090200101425801003024010141d0842580000400c09020050bc2e71787101003024080040583040400c390240800405800c09348820200101425801003024c5020010fc2583040402408004050a42580100302408004050743380100302408004052a82e800c09020013f405084258010030240802c010142580100302408004053802580100302408004059b42581e80400c090200111025801003024c502001014328
  | 8, 2, 3 => 0x100902001014290842580100302408004052a8338010030240800405a442580000400c09090010142570110200c39024080040580100302401100050742580000400c08004051402e7010030250f02001014258010030e409020010142980129000c090200101425800c390240800405084258010030240103c050742580005b00c09020010142570102a00c09020ab0040580111500c08004051402580000400c0902001064257
  | 8, 2, 4 => 0x4118090200101425723c040a80302408004058010030e409020011b0058654040a803024080040580122000c09020010142580100302408014190bc258010030e4090200103c058010039500902001064258010090200103c050a425800003024820200101425701003024010169207425800c0985808004050842581787a01003024080040581e80400c09020590142580000400c09020050bc337010030e40902001014218
  | 8, 2, 5 => 0x10039ec09020010642580100302408004050742581780400c96024080040580100325809020012a425801003024d2020050bc2580123a00c09020010142580100302001014191402580100302408004053d8258010030240800405a4c2580115200c090200101425833803024080040508425801003024082ac010142e80000400c0800405140337010030240800405180328010030e409020011000580100902001100050a4258
  | 8, 2, 6 => 0x1003a04090200101425823c0400c09020010142e8010ff00c090200106425801003108090200101425801003024082ac010143381780400c09020490040580102a00c09020010142f801003025140040518025801003024080040f0149280000400c09020012840570100334808004051402580100302408004054142580100303809020010142e80106b0a803024080040580100302408a5001014258010030240800405438258
  | 8, 2, 7 => 0x1003025330040507425817804454030240800405801003024080040552025801003a5c0902001014258010030e4090201f0040580102a00c09020013f4058010030240163805074258010030380902001014338000030ac09020010142574a40302408004050842580000400c09020050bc2573040400c4a020010142580129600c09020010142580100302408004052a82580102a00c090040507425801003a540902001014258
  | 8, 2, 8 => 0x4024010141d0a42570100392009004050742580100395009020050bc2580100302408004050bc2e80000400c09020010643270002800c09020010142570d80400c09020010642580102a00c39024080040580100302408004440642580102a02408004050a425801003928090200101425801003024080040585025823c0400c09020010143380106b00c09020010142e80123c00c0902001014258010030e40904c08004058
  | 8, 2, 9 => 0x124802408004050a4258011c700c09020010142580100302408004050bc3380100302408a60010142580106b00c09020010143380100302408004058fc25830403024080040508425801003024084640101425801003024082ac01014258010030240800405110db8010030e4094cc08004058010094cc08004050a42580100302408004051303280000400c09020b20040570000400c09020012c41970000400c39024010141d7
  | 8, 2, 10 => 0x100302408004050743286540400c09020010142580000400c66024080040570100348809004050742580129a00c090200101425801003024c5020010642580100302408006990142585240400c09020010642580106b00c09020570142580100302408004140143280100302408004053982581780400c090200101419800c0902001014290842580000400c3c02408004057010ce0a80302408004058000040e40902001014297
  | 8, 2, 11 => 0x10030251400405074258010032d80902001014258010ce00c09020010142e80100302408a74010142581e80400c8d0200101425800c0902001100050842580000400c091600101425701003024080069c01425801003024010141d7e425801003024d202001014a280123200c0902001014258010030240800405a6c25800c090200103c050842580000302484020010142571780400c093480800405823c0400c0902001014258
  | 8, 2, 12 => 0x100302408004058542580000400c08004051403270d80400c080040514025801003024080046006425801003020010144414025800c09021f50040508425800c0902001014b40842580000400c09020012a42570000400c09020590142570100302408004050bc258010030240800405a782580000400c09020050bc3270106b00c09020010142580d80400c09020050bc2580100302408014440bc2580100302408004052a8328
  | 8, 2, 13 => 0x1003024082ac0101432801003024c5020050bc25823c04044090200101425800c0902001014217d0258010030244900405180258304040a80302408004058010030253b020010142581780400e54024080040580115800c090200101425801003024d2020011802580109e00c0900405074258010030240800405a082580100302408004052d02181c40400c0902c01014258010030e40902114004058010ce00c0902001014338
  | 8, 2, 14 => 0x1003a8009020010142586900400c090200101425801003026160200101425801003024010141d63425801003024d202061014258000040b003024080040570100331408004051402580000402408004050a4d37011020a8030240800405800003024010141d0842570109e02408004050a42580100302501004050742580a8030240800405084258a7c0400c09020010142580007a00c09020011102570100302408004197fc258
  | 8, 2, 15 => 0x102a00c09020011000581c40400c0900405074258000030e4090200101421700009020010142908425700e4802408004050842583040400c09020010142e8010030240800405a84258010ce00c090200101425823c0400c0902001014328010030e409021010040580100902101004050a42580102a00c090200103c05800c094cc08004050842580102a00c09020010142180000400cda02408004057010030380902001014328
  | 8, 3, 0 => 0x12a300c0902001014258010030e40902001014b980100302001014601402581783601003024080040580100302408004050bc3281780400c09020010144481c40402408004050a42583040400c09020010143380100302408004050842e80106b00c09020010143280100302408014600bc2580100302408004050a42e80000400c0902061014257010030240800405a8825801003024080044c0642580100302408050052a8258
  | 8, 3, 1 => 0x1003a9409020010142580102a00c090213200405801003a9009020010142580106b00c0902001014df80000400c0902001014f6700c0931484020010142580100302408004400142e83340400c09020010142580100302408004050a433859c0400c09020010642580100302408004140642580112900c09020010142580100302408004590142581e80400c0900405074258010963a8090200101425801003024080040f0142e8
  | 8, 3, 2 => 0x10030e4090f808004058a9c0400c090200101425800c0902114004050842581780400c093140800405801003024080044001433801003a9809020010142580000400c42024080040575fc0400c09020050bc25801003024080040f01433800c09020016cc050842581e80400c39024080040581e80402408004050a425801003258090040507425801003024080040508433801003024d200405180258010030240800419074258
  | 8, 3, 3 => 0xaa80400c090200101425801003024080144c0bc2580100302408004193f82580102a00c094cc080040583040400c0902001014258010ce00c090200101430801003aa409020010142580109602408004050a425801003024080040529c258010030240800405aa025801003025f7020010142580000400c09020190bc2570100302600020010142580100302408004aa064258000040a803024010141d7010030244900405074258
  | 8, 3, 4 => 0x27803024080040508425801003020010144c140258010ce00c09020010143280111500c09004050742580110200c0902001014258010030e40902049004058000040a809020010142970100902049004050a42580102a00e480240800405801003024080040518c2580000400c08004191402570102a00c0902001014e4801003024080040561425801003024080041952025801003024082ac052a8258010030250f020050bc258
  | 8, 3, 5 => 0xc0902101004050842580111502408004050a42580100302408004400142581780400c090200101460801003024082ac0106425801003024080046101425801003024080046c01425859c0400c09020050bc2580100302408050050bc2580000444c030240800405701003024080040f0142580110227803024080040580000400c09004050742e70100302408004052742580d8040380902001014258010030240800405084258
  | 8, 3, 6 => 0x400c09004050743370000400c0902001014e670000400c0902c01014257010030240800405a482580000402408004050a42e70100392009020010142e859c0400c080040514025801003024080142f4382580100302001050051402585800400c3902408004058aac0400c09020010142582280400c090200101425801003024080142f0742580111500c3902408004058
  | 9, 0, 0 => 0x111500c0902001014258000040a803024080040570100302408124010142580100325809020010142581e80400c09020010142581c40400c09020010142580000302408004050842570100302408404010142580109e00c09020010142580100302408450010142580000400c39024080040570000402408004050a42570100392009020010142580100302533020010142580000400c09004050742570102a00c0902001014258
  | 9, 0, 1 => 0x1003024080040507425859c0400c09020010142580100302408004140142580100302408004051302580000400c090200106425701003024080040518025801003024c5020010142580000400c09020010143270d80400c09020010142580100302408004051102580100395009020010142580000400c090200101425701003024d2020010142580100302408004050642580000400c09020010143370000400c09020010142e7
  | 9, 0, 2 => 0x1003024080040f0142580100302408004050842580100302408004050a42583040400c0902001014258010ce00c0902001014258010030e409020010142580100302408004fd0142580005e01003024080040570100302408004050bc2580106b00c090200101425823c0400c090200101425801003038090200101425801003024082ac010142580000400c08004051402570000400c09020050bc2570100302408004052a8258
  | 9, 0, 3 => 0x10030240800440014258
  | 10, 0, 0 => 0x400c0902001014257
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xd2fcbbe5dcccf4bf2fbe5dcc9d2fcbbe5deeef4bf2fbe5deed7635efaf7fffdd8d7f7af7fffffffffd08088bffffffd08080fffa107ffc447ffe8297ffc49afcf547af3372bf3d3c7af33ed2fcbbe5deeef4bf2fbe5deed7635efaf7fffdd8d7f7af7fff
  | 0, 1 => 0xd2fcbbc08088b4bf2fbc08080fffa105080003ffe829508000ffffffffffffff43fd6ff23f6ffffffd08088bf43fd6d00080afcf5e7aa33b2bf3d7c7aa336ffffffd08088bffe86b508000fd0fe47f23f33f43f94ff23f6afcf5e7af33f2bf3d7c7af33e
  | 0, 2 => 0xd2fcbbe5dcccf4bf2fbe5dcc9fffffffffffffffe86b508000fffebbd08088bfffafbd08080d2f81065dc4474be02965dc49ffffffd08088bf43fd6d00080afcf5e7aa33b2bf3d7c7aa336fffa1075dc447ffe82975dc49ffffffffa3fbbf43fd6ff23f6
  | 0, 3 => 0xafcf5e7af33f2b43d547a2336ffffffd08088bffffffd080805030a1850cc0d40c283850cc1d2fcbbe5deeef4bf2fbe5deedffffffd08088bffffffd08080ffffffd08088bf73fded0808089ca105080002272808508000ffffffd08088bffffffd08080
  | 0, 4 => 0xfffebbd0808880000420000002d0344355e664b40d04355e6dffffffffffffc000042000000afcf547af3372bf3d3c7af33e7635efaf7fffdd8d7f7af7ffffffffffffcccfffe86b7ffc490000002f7f7740000002f7f7fffffffd08088bff3ffed08080
  | 0, 5 => 0x2d03441a21110b40d041a21127635efaf7fffc0000420000002d03441a23330b40d041a2336fffffffffffffffe86b7ffc49ffffffd08088bffffffd08080fffffffffffffffe86b7ffc490005ef8003bb80017d68003b6fffebbd08088bfffafbd08080
  | 0, 6 => 0x5ef8a23bb80017d68a23b6fffffffffcccffffffffffcc9fffffffffcccc000042000000d2fcbbe5dcccc000042000000ffffffd080888000042000000d2fcbbe5deeec000042000000fffebbfffeeeffffafbfffeedfffebbfffeeec000042000000
  | 0, 7 => 0x7635efaf7fffdd8d7f7af7ffffffa107ffc447f428007f20405030a1aa73b7940c283aa73beffffffffffffff43fd6ff23f6d2fcb065dee674bf2b9e5deed26054e2a733f09815742a733effffffffffffff43fd6ff23f6fffffffffcccffffffffffcc9
  | 0, 8 => 0xafcf5e7af33f2bf3d7c7af33efffa107ffc447ffe8297ffc49afcf5e7af33f2bf3d7c7af33e7635ef8000889d8d7f7800080fffebbfffeeeff43ad2ff22e4ffffffd08088bffe86b508000fffa107ffc447ffe8297ffc4982cc1a60d22e20b307860d22c
  | 0, 9 => 0xffffffd08088bffffffd08080fd0fe47f23f33f43f94ff23f6fffffffffffffffffffffffff7630002f7c445d8c0212f7c49afcf5e558c486bf3d7c558c41fd0fe47a23b33f43f94fa23b6afcf5e5080082bf3d7c508000fffffffaf3bf8000042000000
  | 0, 10 => 0xd2fcbbe5deeef4bf2fbe5deedfd0fe47f23f33f43f94ff23f67635efaf7fffdd8c0632f7c49ffffffffffffffffffffffffffffffffffffffffffffffffff7635ef8000889d8d7f7800080d2fcbbe5deeef4be06b65dc4902f01b80dc0cc0bc06b00dc09
  | 0, 11 => 0xfffffffffcccffffffffffcc90000000000003ffffbdffffff7635efaf7fffdd8d7f7af7fffffffffd08088bffffffd08080ffffffd08088bffffffd08080fffffffffcccfffe86b7ffc49d2fcbbe5deeef4bf2fbe5deedafcf5e7af33f2bf3d7c7af33e
  | 0, 12 => 0xd2f95465dd5574be52d65dd5bffffffffa3fbbf43fd6ff23f6afcf5e7af33f2bf3d7c7af33e2d03441a21110b40d041a21127635efaf7cccdd8d7f7af7cc9fd0fe47f23f33f43f94ff23f6d2fcbbe5deeef4bf2fbe5deed26054e2a733f09815742a733e
  | 0, 13 => 0xafcab1faf084abf2aaafaf088fffa105083333ffe829508336fffa107ffc447ffe8297ffc49d2fcbbe5deeef4032d2e502e4fffffffffffffffffffffffff7635efaf7cccdd8c0632f7c49ffffffffa3fbbffffffffa3f6fffebbd08088bfffafbd08080
  | 0, 14 => 0x2d03443f7f774b40d043f7f7ffffffffffffffffe86b75dc490000002f7f7740000002f7f7f89ca107fff7762728087fff7fafcf5e7af33f2bf3d7c7aa336ffffffd08088bffffffd08080ffffffffa3fbbffffffffa3f67d33e59f2dd1df4cf879f2dd3
  | 0, 15 => 0xd2fcbbe5deeef4bf2fbe5deedffffffffa3fbbffffffffa3f6d2fcbbe5deeef4bf2fbe5dcc982cc1a60d22e20b307860d22cfffa1075dc447ffe82975dc49fffffffffffffffffffffffff7635efaf7fffdd8d7f7af7ffffffffffffcccffffffffffcc9
  | 1, 0 => 0x5b36abb55eeed6cdaf3b55eedffffffd08088bff3ffed08080a4c9544aa111293250c4aa112ffffffd08088bffffffd08080ffffffd08088bfffafbd08080ffffffd08088bffffffd08080fffa107ffc447ffe8297ffc49d9fab1d58cc0f67ea8bd58cc1
  | 1, 1 => 0xfffffff5deeeffffffff5deed89ca105080002272808508000fd0fe47f23f33f43f94ff23f6d2fcbbe5deeef4bf2fbe5deedfffffff5deeefffe86b75dc49fffffffffcccffffffffffcc9fffa1075dc447ffe82975dc49d2fcbbcaa199b4bf2fbcaa192
  | 1, 2 => 0xfffffffaf3bfbf43fd6fa23b6fffffffffffffffffffffffffd2fcbbe582eab4032d2e502e4fffffff5deeec0000420000000001442f7f7740005042f7f7fd2fcbbc080888000042000000fffff47ffff77ffffbdfffffffd0fe47f23f33f43f94ff23f6
  | 1, 3 => 0xd2fcbbe5deeef4bf2fbe5deedfffff47ffff77ffffbdffffffffffffffffffdd8c0632f7c497f37efbf7fffcb40d461a2112ffffffffffffc0000420000007630002f7c445d8c0212f7c497635efaf7fffdd8d7f7af7fffd2fcbbe5dcccf4bf2fbe5dcc9
  | 1, 4 => 0x80c8104080002032008408000ff3fefff7fffc000042000000d2fcbbe5deeef4bf2fbe5deedfffffffaf3bfbffe86b7af008fffb547ffd557ffed2d7ffd5bffffffffffffc000042000000fffffffffffff4be06b65dc49fffffffffffffffe86b7fff7f
  | 1, 5 => 0x2d03441a20000b40d041a2000ffffffd08088bffffffd08080afcf5e7af33f2bf3d7c7af33efdcff47fa3f33f73f9cffa3f6f6fdffeffffffdbf7ffefffff5234aba55eeed48d2f3a55eed7635efaf7fffdd8d7f7af7fffdbfebbf5deeef6ffafbf5deed
  | 1, 6 => 0xffffffffffffc000042000000fffffffffffffff3ffefff3fe0005ef8002aa80017d68002a4ffffffffffffc0000422f7f7fffffffffffffd40c043050c41ffffffffffffebf286a7af008ffffffffffffe27284a508000d2fcbbc08088b4be06b408000
  | 1, 7 => 0xffffffffffffff43fd6ff23f60000002f7f7740000002f7f7f0000000000000000000000000afcf5e7af33f2bf3d7c7af33effffffffffffc0000420000000000002f7f7740000002f7f7f7635efaf7fffdd017d6af23f6fffffffffffffffffffffffff
  | 1, 8 => 0x7635efaf7fffdd8d7f7af7fffafcf5e7af33f2bf3d7c7af33efffffffffffffffffffffffff7635efaf7fffc000042000000ffffffffffffc000042000336000000005c0440bc02900dc09fffffffaf3bfbfffffffaf3bef6fdffeffffffd037d6ef23f6
  | 1, 9 => 0xfffffff5deeeffffffff5deedfffebbfffeeeffffafbfffeedfffffffaf3bfbfffffffaf3be7f37efbf7fffdfcdff7bf7fff2401440a211109005040a2112afcf547aa3332bf3d3c7aa3360000002f7f7740000002f7f7fffffffd08088bffffffd08080
  | 1, 10 => 0x7f37efbf7fffc000042000000ffffffd08088bffffffd0808089ca1050800022fe82950dc09d2fcbbe5deeef4bf2fbe5deed0005ef8003bb8000042000000fffffffffffffffffffffffff7635efaf7fffc0000422f7f7ffffffffffffffffffffd08080
  | 1, 11 => 0xffffffffffffc00004200000000000000000034bf2b9e5deedfffa107ffc447fffab9fffeed7635efaf7fffc9005460a21127635ef8000888000042000000ff3fefff7fffff43fd6ff23f6fffffffffcccff43fd6ff20c0ffffffd08088bffffffd08080
  | 1, 12 => 0xffffffffffffcb40d461a2112ffffffffffffcb40d461a2112ffffffffa3fbbffffffffa3f600000000000000017948003b65234aba55eeed48c063255c49fffa107ffc447ffe8297ffc49d2fcbbe5deeef4bf2fbe5deed5030a1850cc0d40c283850cc1
  | 1, 13 => 0x7d07e43f23f31f41f94bf23f60000000000003ffffbdffffff7635efaf7fffdd8d7f7af7ffffffffffffffffffed6f7ffd5bd23cabe55eeef4032d2e502e4fffa107ffc447ffe8297ffc49dbfebbf5deeee27284a5080000000000000003ffffbdfaf3be
  | 1, 14 => 0xffffffffffffebf286a7af00800000000000000bc02900dc090000002f7f7740000002f7f7f0000000000000000000000000fffffffaf3bfbfffffffaf3be0000000000001d8d7b5af7fff5234aba55eeec000042000000fffebbd08088bfffafbd08080
  | 1, 15 => 0xfffa107ffc447ffe8297ffc4989ca105080002272808508000ffffffffffffdd8d7f7af7fffd2fcbbe5deeef4bf2fbe5deedffffffffa3fbbffe86b7fa040afcf5e7af33f2bf3d7c7af33efffffffffffffffe86b508000fffffffffffffffe86b7ffc49
  | 2, 0 => 0xffffffffa3fb80000420000005030a1850cc0d40c283850cc10902001000000240800100000ff3fefd00088bf43fd6d000807635efaf7fffc000042000000ffffffffffffffffffffffffffffffffffffff4bf2fbe5deedfffebbfffeeefffe86b7ffc49
  | 2, 1 => 0xafcf5e7af33f2bf3d7c7af33e2d03441a21110b40d041a2112afcf5e7af33f2bf3d7c7af33effffffffffffc240842100000ffffffffffffcb40d46100000d2fcbbe5deeec0000420000000000000000003ffffbdffffffffffffd080888000042000000
  | 2, 2 => 0xffffffffffffff43fd6ff7fff0000002f7f774001794af7fffffff5e7fff7f7fffd7d7fff7fafca107af0042bf28287af0080000000000003ffffbdd08080fffffffffffffffe86b7ffc490000000000000000000000000fffffff5deeeffffffff5deed
  | 2, 3 => 0xffffffffffffc000042000000fd0fe47f23f33ffffbdffa3f6d2fcbbe5deeef4bf2fbe5deedffffffd08088bffffffd08080ffffffd08088bffffffd080800005ef8003bb80017d68003b6f6fdffeffffffdbf7ffefffff0000000000000000000000000
  | 2, 4 => 0x5ef8003bb80017d68003b67635efaf7fffdd8d7f7af7fffd2fcbbe5deeef4bf2fbe5deedd2fcbbefffffc0000422f7f7fffffffd080888000042000000fd3fe5ff2ff3ff4ff97ff2ff7d2fcbbe5deeef4bf2fbe5deedf6fcbbeffeeedd8c0632f7c49
  | 2, 5 => 0xf6fdffeffffffdbe06b6ffc49afcf5e7af33f2bf3d7c7af33effffffffffffcb408421a20000000000000000001794800080fffffffaf08cabf286a7af008d2fcbbe5deeee03204a408000fffa107fff777ffe8297fff7f0000002f7c4440000002f7c49
  | 2, 6 => 0xdbfebbf5deeec0000420000000005ef8003bb80017d68003b6ffffffffffffff43fd6ff23f6ffffffffffffdd8d7f7af7fffffffffffffffebf3d7e7af33eafcf5e7af33f2bf28687af008ffffffffffffc0000422f7f7f0001440001110000504000112
  | 2, 7 => 0xfffffffffffffffffffffffffffffffffffffe03204a408000f6fdffefffffc000042000000d2fcbbe5deeef4bf2fbe5deedfffffffaf3bfbfffffffaf3befffebbd08088bffe86b508000fffffff5deeeff43fd6f502e4fffffff5dcccf4be06b65dc49
  | 2, 8 => 0x5030a1850cc0d40c283850cc1ffffffd08088bffffffd080800000000000000b41f949a23b6ff3fefff7fffffcfff7ff7fff00014400011100017948003b6d2fcbbe5deeed48c063255c490000002f7e6640000002f7e6d02f01b80dc0cc0bc06b00dc09
  | 2, 9 => 0x7635efaf7fffdd8c0630000000000000000003ffffbdffffff2d03441a21110bfcd2d1afd1bffffffd08088bffffffd080807635ef8000889d8c063000000d2fcbbe5deeef4be06b408000ffffffd08088bffffffd0808089ca105080002272808508000
  | 2, 10 => 0x2d02001a20000b408001a2000ffffffd08088bffffffd08080ffffffffffffe27284a50800089ca1050800022728085080007635ef8000889d017d6800080fffebbfffcccffffafbfffcc9fffffffffffff4bf2fbe5deedd2fcbbe5deeef4bf2fbe5deed
  | 2, 11 => 0xd2fcbbe5dcccf4bf2fbe5dcc9d2fcbbe5deeef4bf2fbe5deedffffffffffffc0000422f7c49fd0fe47f23f33ffffbdffffff7635efaf7fffdd8d7f7af7fffafcf5e7af33f2bf3d7c7af33e00000000000000012908002a4fffb547ffd557ffed2d7ffd5b
  | 2, 12 => 0xfffffffffffffffffffd080800000000000003ffffbdffffff00000000000000017948003b6afcf5e7af33f2bf3d7c7af33efd0fe47f23f33f43f94ff23f600000000033300017948003b67635e42f7ff75d8d7b5af7ffffffffffffffffffffffffa3f6
  | 2, 13 => 0xd2fcbbe5deeec000042000000ffffffd080888000042000000ffffffffffffff43fd6ff23f65030a0050cc0540c281850cc102f01b80dc0cc0bc06b00dc09ffffffd080888b40d4610000002f01b80dc0cc0bc06b00dc09ffffffd08088bffffffd08080
  | 2, 14 => 0xdbfa1075dc4476fe82975dc490000000000003fffab9fffeedfffffffffffffffe86b7ffc495030ab850cc8d40c2c3850cc1ffffffd08088a27284a5080000000a180008080002828000802d03441a21110b41f949a23b60000000000003fcffb5ff7fff
  | 2, 15 => 0xffffffdaa199bffffffdaa1922d03441000000b40d041000005234aba55eeed4012d2a502e4afcf5e7aff3f6bf3d7c7aff3fffffffffffffc0000420000002d03441a21110b40d041a21127d33e59f2dd1df4cf879f2dd3ffffffffffffc000042005c09
  | 3, 0 => 0x5ef8003bb80017d68003b6ffffffd58cc8fffffffd58cc1adcb545aa1112b72d0c5aa112fffa107ffc447ffe8297ffc49fffa107ffd557ffe8297ffd5bfd0fe47f23f33f43f94ff23f6000000000000148d2b1a55eedfffffffffffffffe86b7ffc49
  | 3, 1 => 0x7635efaf7fffdd8d7f7af7fff7635efaf7fffdd8d7f7af7fff5030a1850cc0d40c283850cc1d2fcbbe5deeef4bf2fbe5deedffffffffffffffffafbfffeedadcf547aa3332b73d1c7aa33689ca105080002273f9cd083b600000000000000bc02900dc09
  | 3, 2 => 0xf6fdffeffffffdbf7ffefffffffffffffffffff43fd6ff23f6ffffffffffffffffffffffcc90000000000000001794af7fffa6cd5e6af33f29b357c6af33eafcf5ffaf33fabf3d7e7af33e0000000000001d8d7b5800080fd0fe47f23f33f43f94ff23f6
  | 3, 3 => 0x5030a18500c0940c2838500c000000b800008800004200000002f01b80dc0cc0bc06b00dc09ffffffffffffc9005460a2112ffffffdaa1998b40d461a2112fffffffffffffffffffffffff2d03441a21110b40d041a211200c01000800000bc02900dc09
  | 3, 4 => 0xffffffffffffe27284a508000fffffffffffffffffffffffff000000050c404000000050c41fffffff5dcccffffffff5dcc9fffffffaf3bfbfffffffaf3be7634abaf7eeedd8c0632f7c49afcf5e7af33f2bf3d7c7af33eafcf5e7af33f2bf3d7c7af33e
  | 3, 5 => 0xd2fcbbc08088b4032d2c000802d03441a21110b40d041a2112ffffffd0808880000420000007635efaf7fffdd8d7f7af7fffffffffdaa19980000420000000000000000003ffffbdf5deedffffffffffffc000042050c41ffffffffffffc0000420a2112
  | 3, 6 => 0x7630002f7f775d8c0212f7f7f5030a1850cc0d40c283850cc1ffffffd080888000042000000ffcffe5080883ff3ffcd080807635efaf7fffdd8d7f7af7fff0000002f7f7740000002f7f7fdbfebbd08088b6ffafbd08080fffffffffffffffffffffffff
  | 3, 7 => 0xfffffffffffffffffffffa3f6fffebbfffeeeebf286a7af00802f01b80d00c80bc06b00d008000000000000008c021005c090000002f7f7740000002f7f7fffffffffffffff73fdeffa3f6ffffffd08088bffffffd08080ffffffd58cc8c000042000000
  | 3, 8 => 0xfffab1fffcc4fffeaabfffcc9503000050c40540c001050c417635efaf7fffdd017d6af23f6fffa107ffc447ffe8297ffc49ffffffffffffeb72d4e5aa1122d03441a21110b40d041a21122d03441a21110b40d041a2112d2fcbbe5deeef4bf2fbe5deed
  | 3, 9 => 0xffffffffffffebf3d7e7af33efffa107ffc447ffe8297ffc49f6fdffeffffffdbf7ffefffffffffffdaa199bffffffdaa192ffffffd08088bffffffd08080d2fcbbe5deeee0b206a60d008afcf5e7af33f2bf3d7c7af33e5030a1850cc0d40c283850cc1
  | 3, 10 => 0x7635efaf23fb9d017d6af23f67635efaf7fffc000042000000ffffffd08088bffffffd08080f6fdffeffffffdbf7ffefffff89ca105080002272808508000d2fcbbe5deeef4bf2fbe5deedd2fcbbe5deeec000042000000d2fcbbe5deeef4bf2fbe5deed
  | 3, 11 => 0xbc02900dc09d9fab1d58cc0f67ea8bd58cc1d2fcbbe5deeec000042000000d2fcbbe5deeef4bf2fbe5deed0000000003330000000000336d2fcbbefffffc0000420000007635efaf7fffc0000420000000000000000000000000000000
  | 3, 12 => 0x89ca107fff7762728087fff7fffffffffffffff43fd6ff23f6fd0fe47f23f33fcffb5ff7fffffffffd08088a27284a508000ffffffd08088bffffffd08080d2fcbbe5deeef4be06b65dc49fffffffffffffffffffffffff7635efaf7fffc0000422f7f7f
  | 3, 13 => 0xffffffd08088bffffffd08080fffffffffcccdd8c0632f7c49ffffffd08088bffffffd08080ffffffffffffc000042255e6dffffffffffffc03004a008000ffffffd08088bffffffd08080fffffffffffffffe86b7ffc49ffffffffffffc0000422a733e
  | 3, 14 => 0xfffffffffffffffffffffffff0000000000003ffffbdffffffd2fcbbeffffff4bf2fbefffff000000255e664000000255e6d0005ef8003bb80017d68003b6ffffffd08088bffffffd08080d2fcbbe5deeec000042255e6d0000002f7f7740000002f7f7f
  | 3, 15 => 0x89ca105080002272808508000ffffffffffffc000042000000d2fcbbe5deeef4bf2fbe5deedafcf5e7af33f2bf3d7c7af33efffa107ffc447ffffbdfffcc9ffffffd58cc8fffffffd58cc15030a1800080940c28380008000000000000000017948003b6
  | 4, 0 => 0xffffffffffffe27284a508000d2fcbbe5dcccf4be06b65dc49d2fcbbe5dffff4bf2fbe5dfffffffffd080889d8c0630000007635efaf7fffdd8d7f7af7fff00000000000000bc029008000ffffffffffffffcfff7ff7fffafcf5e7af33f2bf3d7c7af33e
  | 4, 1 => 0xffffffffffffc0000420000000000002f7f7740000002f7f7ffffffffffffffff3ffefff3fefd0fefff23fbbf43fd6ff23f6d2fcbbe5deeef4bf2fbe5deed00000000000034bf2b9c080800000000000002273f9cd083b62d03441a21110b40d041a2112
  | 4, 2 => 0xa211100000000a2112afcf5e7fff7f6bf3d7c7fff7f0000002a733700000002a733e5030a1af7ff7d40c283af7ffffffebbf5deeeffffafbf5deedffffffd08088abf286a50800089ca105080002272808508000ff3fefff7fffffce8637f7c49
  | 4, 3 => 0x5030a1855cc4d40c283855cc9afcf5e7af33f2bf3d7c7af33e7635efaa73bf9d8d7f7aa73beffffffffffffe27284a7fff7fffffffd08199bffffffd08192fffa107ffc447ffe8297ffc49fffffffffffffffffffffffffffffffffffffffcfff7ff7fff
  | 4, 4 => 0x7635efaf7fffdd8d7f7af7fff0000000000003ffffbdffa3f6f6fdffeffffff4be06b65dc49fd3fe47f2ff37f4ff95ff2ff75030a1850cc0d40c283850cc17635efaf7fffdd8d7f7af7fff0000002f7f7740000002f7f7fffff5e7fff7f7fffd7d7fff7f
  | 4, 5 => 0xafcf5e7af33f2bf3d7c7af33e0000000000003dbf7bdeffffffffa107ffc447ffffbdffffff7635efaf7fffdd8d7f7af7fffffffffd08088bffffffd08080000000000000140d795850ff7fffffffffcccc000042000000ffffffffffffc000042000000
  | 4, 6 => 0x89ca105080002272808508000fd0fe47f23f33f43f94ff23f67635efaf7fffc9800622a70080000000000003ffffbdfffcc95030a1850cc0d40c283850cc1fffff45080803ffffbdd08080ffffffffffffc000546000112fffffffffffffffffffffffff
  | 4, 7 => 0x76354e2f7f7f5d8d5752f7f7fafcf5e7af33f2bf3d7c7af33e0000002f7f7740bc0292fff7fffffffffffffffffd7f7fff7fffffffffffffcb40d463f7f7ffffebbfffeeeffffafbfffeedffffffffffffffffffffffffffd0fe47f2ff37f43f94ff2ff7
  | 4, 8 => 0xd2fc1a65de6e74bf07965de6dfd0fe47f23f33f43f94ff23f67635efaf7fffd48c063255c49fffebbf5deeefffe86b5080007635efaf7fffdd8d7f7af7fff0000000003330000000000336afcf5e7af33f2bf3d7c7af33effffffd08088b4be06b408000
  | 4, 9 => 0xf6fcbbeffeeefdbf2fbeffeedfffffffffffffffffffffffffd2fcbbe582eab4bf2fbe582e40005ef80008880017d6800080f6fdffc08088bdbf7ffc08080fd0fe47f23f33f43f94ff23f67635efaf7fffd48d2f3a55eedffcffe7ff3ff3ff3ffcfff3fe
  | 4, 10 => 0xafcf5e70d22e2bf3d7c70d22cd2fcbbe0d2aeb4bf2fbe0d2ac0000000000002272808508000ff3fefff7fffffcfff7ff7fffffffffffffffffffffffffffffffffffffffffffffffffffff0005ef8003bb80017d68003b6fffffffffffff4bf2fbc08080
  | 4, 11 => 0xffff5e7fff7f7fffd7d7fff7fffffffffffffffffffffffffffffffffffffffdbf7ffefffff7605ee2f73ff1d817f4af73feffffffffffffe0b307a60d22c7635efa55eeedd8d7f7a55eedafce1a7af22e2bf38787af22c003001800c00c00c003000c01
  | 4, 12 => 0xfffffffffffffffffffffffff00000000000000000002f7f7ffffffffff3ffbfffffffff3feafcf5e7af33f2bf3d7c508000d2ccba65d2ee34b32f8e5d2ecfffffffffffffffffffffffffafcf5e7af33f20b307860d22c000000000000140c281850cc1
  | 4, 13 => 0xb40d041a2112ffffffffffffffffffffaf3be00054e00033b0001554000336fffffffffffffffffffffffffffcffe7ff3ff3ff3ffcfff3fed23cabe55eeef48f2f3e55eedfffffffffffffffffffffffffafcf5e7af33f09815742a733e
  | 4, 14 => 0xfffebbfffeeeffffafbfffeedfffffffffffffffffffffffff00000b8000088000042000000ffff5e7ffc4c7fffd7d7ffc49ff3fefff7fffffcfff7ff7fffffffffd08088abf3d7e508000fffffffffeeeffffffffffeedfffffffffffffffffffffffff
  | 4, 15 => 0xc0100080000030008008000fffffffffffffffffffffffffffffffd08088b4bf2fbc08080ffffffffffffffffffffffffffdcff47fa3f33f73f9cffa3f6afcf5e7af00c2bf3d7c7af00826054e00000809815740000000000000000000000000000000
  | 5, 0 => 0x7634abaf7eeedd8d2f3af7eedffffffffffffffffffffffffffffffffffffffffffffffffffffff5e7fff7f7fffd7d7fff7f7635efaf7fffdd8d7f78000800004ab8002aa80012d28002a4fd0fe47f7ff77f43f94ff7ffffffffffffffffffffffffffff
  | 5, 1 => 0xd2fcbbe5deeee0b307a60d22cfffffffaf08cbfffffffaf088fffffffffffffffffffffffff5234ab800088948d2f380008002040a20522e008107020522cfffe1a7ffe6e7fff8797ffe6d000000005c044000000005c09ffff5e5080083fffd7d508000
  | 5, 2 => 0xffcffe7fa3fb3ff3ffcffa3f6fffff47fa3f33ffffbdffa3f6ff3fefff23fbbfcfff7ff23f6f6fdffe5deeefdbf7ffe5deedffffffffffffd48d2f3a55eedffffffffffffd40c2c3850cc1ffffffffffffdd8d7f7800080fffffe7fffff7fffffdffffff
  | 5, 3 => 0xfffffffffffffffffffffffffd2fcbbe5deeed48d2f3a55eedffffffffffffebf3d7e508000d2fcbbe5deeef4bf2fbc080807635efaf7fffc9815762a733efffffffffffffffffffffffff82cc1a40800820b3078408000af0f4e7a733f2bc3d747a733e
  | 5, 4 => 0xfffffff0d2aebfffffff0d2acffcff47ff3f73ff3fbcfff3feff0fee7f73ff3fc3ff4ff73fefffffffffffffffffffffffffffff5e7af33f3fffd7d7af33effffffffffffc9815762a733effffffd080889d8d7f7800080ff3fe47f7ff77fcffb5ff7fff
  | 5, 5 => 0xffffffffffffffffffff5deedfffffffffffffffffffffffffff3fefd00088bfcfff7d000807635efaf23fb9d8d7f7af23f6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc06c9964c800301b27be4c800c06c9964caeef01b20064cae03610668334ffcd841f78334ffffffff8000003ffffff800000fff0007ffc003ffc0007ffc00000f0078c3000003c0078c300c06c9964caeef01b27be4caed3610668334ffcc001800300f0
  | 0, 1 => 0xc06c99000000301b27b800000fff0000000003ffc000000000f86ff97fcbf03e03f807f03f0f86ff90000003e03f80000000078f1e78030001e3c7c780300fff0668000003ffc000000000f80fe07f03f03e03f807f03f0078f1e78f30f01e3c7c78f30e
  | 0, 2 => 0xc06c9964c800301b20064c800fff0668334fffffc000000000fffc990000003fff200000000c0600064c800301800064c800ffffff8000003e03f80000000000f187803000003c78780300fff00064c8003ffc00064c800f86ff97f03f03e03f807f03f0
  | 0, 3 => 0x78f1e78f30f0003c00780300ffffff8000003ffff80000000f870e1870cf0fe1c383870cf1c0600064c8eef01800064c8e0fffff90000003ffff80000000ffffff8000003e7bf88000000c9ef997ccb00327be087ccb00ffffff8000003e1bf80000000
  | 0, 4 => 0xfffc9900000000000000000003f9366e4caeecfe4d8464caedffffffffffffc000000000000078f0078f30001e3c0078f3003610668334ffcd841800334f0fff066fffc003ffc0007ffc000000007fffffc0000007fffffffffff8000003fe3ffc000000
  | 0, 5 => 0x3f93669b35110fe4d841b35123610668334ffc0000000000003f93669b37ffcfe4d841b37fffff066fffcfffffc0007ffc00f86ff90000003e1bffb800000fffffffffffffffc0007ffc00000fff8003ffc003fff8003fffffc990000003fff27b800000
  | 0, 6 => 0xfff9b37ffc003fff9b37fffffffffffc003fffffffffc00fffffffffc000000000000000c06c9964c8000000000000000ffffff8000000000000000000c06c9964caeec000000000000fffc997ffeeeffff2007ffee0fffc997ffeeec000000000000
  | 0, 7 => 0x600060030efc1800778030effff0007ffc003e000007f0000f870e1f8f30f3e1c383f8f30ef86ff97fcbfefe03f807f03f0c06c8064cae0301b20064cae0ce608704380f339827404380efffffffffffffe03f807f03f0fff066fffc003ffc1807ffc00
  | 0, 8 => 0x78f1e78f30f01e3c0078f300fff0000334003ffc000033400078f1e00300f01e3c7c00300e3610668000000d841f7800000fffc997ffeeefe032007f02e0ffffff8000003ffc000000000c7e0007cf80031f80007cf800000c1860c20e000307860c20c
  | 0, 9 => 0xfff0668000003ffc180000000c00f807c03e03003e007c03e0fff066fffcfffffc1807ffcf03610000334000d84000033400078f1e070cf0c1e3c7c070cf1f80fe07803003e03f80780300078f1e00000001e3c7c000000fffffff8f30f0000000000000
  | 0, 10 => 0xc0600064c8eef018073e4c8edf800607f00f03e001807f00f03610668334ffcd84000033400fffffffffffffe1bf807fcbf0f86ff97fcbf03e1bf807fcbf0361066fccb000d841f7fccb00c06c9964caeef01800064c80007f01f80fc0fc1fc07f80fc0f
  | 0, 11 => 0xfff066fffc003ffc1f7fffc000000000000003ffffffffffff3610668334f00d841800334f0f86ff90000003e1bf80000000fff0668000003ffc1f7800000fffffffffc003ffc0007ffc00c06c990000eef01b27b8000ed07800678f00f01e007478f00e
  | 0, 12 => 0xc06366e4c9113018d8464c912ffffffff03f03e03f807f03f0000f1878c30e0003c7878c30c3f93669b35110fe4dff9b351f3610668334000d841f7833400300f607b03f00c03d807b03f0000c1860c2eec00307be0c2ed06000600300f018007400300e
  | 0, 13 => 0x780e1f8f0f0c1e0383f8f0f1fff0000003fffffc0000003fffff0007ffc003e180007fc800c06c9964caeef0032006402e0fff066fffcfffffc1f7fffcff3610668334000d84000033400f86ff97f03f03e1bf807f03f0fff0000000003ffc073800000
  | 0, 14 => 0x3f9366ffffffcfe4d847ffffffffffffffffffffc00064c8000000007fffffc00007fffffffc9ef990334fff27be080334ff078f1e78f30f01e3c7c780300ffffe68000003ffff80000000ffffffff03f03ffffffff03f0c7e3871c39e1f1f8e079c39e3
  | 0, 15 => 0xc06c8064caeef01b20064cae0f86ff97f03f03e1bffbff03f0c06c9964caeef01b27be4c800381c78e3c61e0e071f863c61cfff0000000003ffc000000000ffffff8334fffffffff8334ff3000600300fecc001800300f0fffffffffc003ffff807ffc00
  | 1, 0 => 0x983001801eec260c739801edffffff8000003fe3f80000000f67cffe7fe113d9f38c67fe12c7ef9f00000031fbe7f800000ffffff8000003fff27b800000379f7e8000000de7dff8000003790007bf4000de40007bf400319f78fbc7f0cc67d8bfbc7f1
  | 1, 1 => 0xffffffe4caeefffffffe4caedc9ef997ccb00327be7ffccb0ff80fe00300f03e03f800300f0c06c9964cae0301b20064cae0ffffffe4caeefffc00064c800ffffff8334003ffffff833400c7e00064c80031f800064c800c06c991b3511301b27b9b3512
  | 1, 2 => 0xfffffff8f30f3e03f80780300f86ff97fcbfefe1bffbffcbfdc06c996402e030032006402e0ffffffe4caeec000000000000000366ffffffc000d847fffffc06c990000000000000000000f86fe07fcbf03e1bf807fcbf0f80fe07f03f03e001807f00f0
  | 1, 3 => 0xc06c9964c8eef01b27be4c8edffffe07ffff03ffff807ffff0ffffffffffffcd840000334003f93669b35ffcfe4d841b3512f86ff97fcbfec000000000000361f990337000d87e080337003610600334fecd841800334f0c0600064c8003018073e4c800
  | 1, 4 => 0xc06c9964ca00301b20864ca00fe1fe6ff37ffc000000000000c00c9864c2eef00327be4c2edfffffff8f30f3ffc00078f000fff066fffc113ffc1847ffc12379f7efbf7ffc000000000000fffffffffffff01800064c800fffffffffffffffc0007fffff
  | 1, 5 => 0x3f93669b34000fe4d841b3400ffffff8034013ffffff803402078f1e78f30001e3c7c78f300f86ff97fcbf03e1bf887fcbf0f67cffe7fefffd9f3ffe7feff0000000000eec0000738000ed3000600300fecc001f38300fdc9ef997ccbeef27be7bfccbed
  | 1, 6 => 0xc7ef9f7cfbefc000000000000ffffffffffffffe3ffc7ff3fe000fff8002eec003fff8002edffffffffffffc0000007ffffffffffffffffffe1c000070c00ffffffffffffc1e000078f000fffffffffffff27be087ccb00c06c990000003018000000000
  | 1, 7 => 0xffffffffffffffe7f847f37f2c860817ffffff2182007fffff000000000000000007f80000f078f9f78f30f01e3e7c78f30effffff8334ffc0000000000000000007fcbfec0000007fcbfd3610668334ffcc001800300f0ffffe6fffffffffff807ffff0
  | 1, 8 => 0x3610668334f00d841f78334f0078f1e78f30f01e007478f00ec7ef9f7cfbeff1fbe7ffcfbef0600060030efc000000000000ffffffffffffc0000000003ff00000000fc0fc1fc07f80fc0ffffffff8f30f3fffffff8f30ef67cffe7fefffc033806702f0
  | 1, 9 => 0xc7ef9f64caeef1fbe7fe4caedfffc997ffeeeffff27bfffeedffffff80300f3ffffff80300e3f93669b35ffcfe4df79b35ff3610668334110d84184033412078f0078030001e3c00780300381060ffffffce041807fffffffffff8000003e1bffb800000
  | 1, 10 => 0x3f93669b35ffc000000000000f7ffff8000003dfffff800000c9ef997ccb0033ffe7ffcff0fc06c9964caeef018073e4c8ed000fff8003ffc000000000000379f7efbf7ffcde7dfffbf7ff3610668334ffc0000000334fffffffffffffffffff80000000
  | 1, 11 => 0xfff066fffcffc000000000000000000000000301b27be4caedfff0007ffc003fff27bfffeed3610668334ffcd841840334123610668000000000000000000fe1fe6ff37fffe03f807f03f0fffffffffc003e03f807f0000fffff90000003fffffb800000
  | 1, 12 => 0xffffffffffffc1e0c04183102ffffffffffffcfe4d841b3512ffffffff03f03ffff807f03f00000000000000003fff8003ff0000000000eec000000000000fff0817ffc003ffc2007ffc00f87cf9e7cefefe1f3fbe7cefdc060810408e0f0182038408e1
  | 1, 13 => 0x3803601b01f00e00d801b01f00000000000003e1bffbffcbfd3610668300fecd841f78300fdfffffffffffffffcd847ffd12c00c806402eef0032006402e0f860007fc8003e180007fc800c9ef997ccbeef27be087ccb000000000000003fffffff8f30e
  | 1, 14 => 0x379066fbf4ffc1e000078f00000000000000001fc07f80fc0f0000007cfbefc0000007cfbefc860810408003218200040800078f1e78f30f01e3c7ff8f30e0000000000000d841f78334ff0000000000eec000000000000c7ec9900000031fb27b800000
  | 1, 15 => 0xffff997fff003fffe087fff00c9e0007cc80032780007cc800ffffffffffffcd841f78334ffc06c997ccbeef01b27bfccbedffffffff03f03ffc0007f0000078f1e60f20f01e3c7c60f20efffffffffffffffc000000000ffffffffffffffffe087fff00
  | 2, 0 => 0xffffffff03f00000000000000fff0e7873cf1fffc387873cf30983001801000260c00180100fe1fe68000003e03f800000003000600300fec000000000000fffffffffffffffff807ffff0fffffffffffff01b27be4caedfffc997ffeeefffc0007ffc00
  | 2, 1 => 0x3f9f7efbf71f0fe7dfc7bf71e07830618310101e0c04183102078f0678f30f01e3c7478f30effffffffffffc260c00180100ffffffffffffcfe4d84000000000c1860c2eec00000000000000000000000031fbe7ffcfbef379f7e8000000000000000000
  | 2, 2 => 0xfffffffffffffe03f807fffff0000007fffffc003fffffffffffff1e7fff0f3fffc7c7fff0e07800078f00001e000078f0000000000000003ffffff800000379f7efbf7ffcde40007bf400000f990003000003e08000300ffffff8000eefffffff8000ed
  | 2, 3 => 0xffffffffffffc1e4004003402f80fe07f03f03ffffffff03f0c06c9964caeec00307be0c2edffff7e8000003fffdff800000ffff9f0000003fffe7f800000000fff8003ffc003f800003f0c66c9f64faeff19b27fe4faef3810608304100e04180030410
  | 2, 4 => 0xf9f0003efc003e7f8003ef3610600334fecd841f38334fd000c180000eec00307b8000edc06c997fffffc0000007ffffffffffffccb000000000000000f87fe1ff0ff0fe1ff83ff0ff1c06c9964ca0e301b27be4ca0cf67c9967feeecd84000033400
  | 2, 5 => 0xf67cffe7fefffd9c00067fc00079f1ef8f70f01e7c7c78f70effffffffffffcfe40001b34000000000000000003fff800000fffffff8f00001e000078f000c06c9964caeef01b20864ca00fff0007ffffffffc0007fffff0000007ffc0000000007ffc00
  | 2, 6 => 0xc9ef997ccbeec000000000000000f7e8003ffc003dff8003ff379f7efbf7ffcc03d807b03f0ffffffffffffcd841800334f0ffffffffffffc1e3c7c78f30e078f1e78f30f01e000078f000ffffffffffffc0000000334ff0003668001110000d84000112
  | 2, 7 => 0xfffffffffffffe1bffbffcbfdfffffffffffff01b20864ca00f67cffe7feffc000000000000c06c9964caeef01b27b8000edc7ef9f78f30f31fbe7ff8f30efffc990000003ffc000000000ffffffe4caeefe03f806402e0ffffffe4c800301800064c800
  | 2, 8 => 0xf87ff9870ff0fe1ff8b870ff1ffffff8000003ffc1f78000000000000000000fe7fff9b37fffe1fe6ff37ffff87f807f37f00003668001110003fff8003ffc06c9964caeec0000000000000000007ffeeec0000007ffeed07e01f00f80fc1f807f80f80f
  | 2, 9 => 0x3610668334ffcd840000000000000000000003ffc1f7fffcff3f93669b35110ffcdff9bfd1ffe7fff8000003f9ffff8000003610668000000d84000000000c06c9964caeef018000000000fffffffccb003fffffffccb00c9ef99000000327be08000000
  | 2, 10 => 0x3f90001b34000fe40001b3400ffffff8304103ffffff830410fffffffffffff27be08000000cfff9ffcff0133ffe0c7cff023610668000000c00180000000fffc997ffc003fff27bfffc00fffffffffffff01b20064cae0c86c9964caeef21b27be4caed
  | 2, 11 => 0xc06c99000000301b27b800000c06c9964cae0301b27be4cae0ffffffffffffc0000007ffc00f80fe07f03f03e1bffbffcbfd3610668334ffcc001f38300fd060f1e78f30f0183c7c78f30e000000000000000327b8002edfff366fffd113ffcd847ffd12
  | 2, 12 => 0xfffffffffffffffffff8000000000000000003ffffff8334ff00000000000000001f78000ff078f1e78330f01e3c7c78330ef80ff97f03f03e03f887f03f00000000003ffc003fff8003ff3610600334f00d841800334f0fffffffffffffffffffff03f0
  | 2, 13 => 0xf87cf9e7cefec000000000000c7ef9f0000000000000000000ffffff8334fffe03f800300f0f870e0070cf03e1c380070cf007901e80f40fc1e407f80f40fffffff8000000fe4d8400000007f00680fc0fc1fc07780fc0fff9ffe8000003fe7fff800000
  | 2, 14 => 0xc9e0007cc80032780007cc8000000000000003fff27bfffeedf86ff97fcbfefe180007fc800f870ff870cfffe1c3ff870cfffffffffccb00327be087ccb000000e18000f0c0003838000f13f93669b35110fe7fff9b37ff0000000000003f87ff7ff37ff
  | 2, 15 => 0xffffff9b35113ffffff9b35123f93668000000fe4d840000000000000000eec0000000000e0078f1e78ff0fc1e3c7c78ff0ffffffffffffff2182000408003f90669b34110fe41841b3412fff3e79f3df1fffcf879f3df3ffffffffffffc00000000fc0f
  | 3, 0 => 0xfff8000ffc003fff8000ffffffff870c003ffffff870c00ffffffffff113ffff8c7fff12fff060fffc103ffc1807ffc10fff0007ffd113ffc0007ffd12f80fe07f03f03e03fffff03ff00000000000000000738000edc7ef9f7cfbeff1f80007cf800
  | 3, 1 => 0x3600660330ffcd801f78330fffe70e7873cffff9c3f7873cff3010608304f0cc041838304f1c06c1864caeef01b07be4caedffffffffffffffff27bfffeed018f1878c3000063c0878c300c9ef997ccb00327bffffccbff07900680340101fc07f80fc0f
  | 3, 2 => 0xf67cff8334fffd9f3ff8334fffff066fffcfffe001807f00f0ffffffffffffffffffffffc000000000000000003fffffffff060c1e60f20f018307c60f20e078f1ff8f30fc1e3c7ff8f30f0000000000000d841f7800000f80fe07fcbf03e03f807fcbf0
  | 3, 3 => 0xf870e18700f03e1c3838700f007901f80340fc1e407f80340f07f01f80340fc1fc07f80340fffffffffffffcd84184033412ffffff9b35110fe4d841b3512fffffffffff03ffff807ffff0fff3e79f3d113ffcf841f3d1201e01900c80001fc07f80fc0f
  | 3, 4 => 0xffffffffffffc063c0878c300fffffffffffffffc1f7fffcff000000070cf0c000000070cf1ffffffe4c8003ffffffe4c800379f7ef8f30f0de7dfff8f30e3610000334eecd84000033400078c1e78f20f01e307c78f20e078f1878f30e01e3c7878f30c
  | 3, 5 => 0xc06c9900000030032000000003f9fff9b37110fe7f8c1b3712fff06680000000000000000003610060334efcd840778334efffffff9b351100000000000000000000000003ffffffe4caedffffffffffffc000000070cf1ffffffffffffc0000001b3512
  | 3, 6 => 0x3610007fffffcd840007ffffff860e10708f0fe183838708f1f86ff90000000000000000000ff8ffe0000003fe3ffc000000361066ffffffcd841f7ffffff0000000334ffc0000000334ffc9ef99000000327be7b800000379f7e8334ffcde7dff8334ff
  | 3, 7 => 0xfffffffffffffffff807f03f0c7ec997cfaeec1e000078f00007f01f80f00f01fc07f80f00e000000000000018407780340f0000007bf7ffc0000007bf7fffffffffffffffe7bf887fcbf0fffcff8000003fff3ff800000ffffff870cf0c000000000000
  | 3, 8 => 0xfff0e1fffcf0fffc383fffcf1f87000070c003e1c000070c003000600300fecc001800300f0fff006fffc013ffc0047ffc02fffffffffffffffff8c7fff123f9366ffff110fe4d847fff123793669b35110de4d841b3512c06c8064caeef01b273e4caed
  | 3, 9 => 0xffffffffffffc1e3c0078f300fff0007ffc003ffc07ffffc0f361c7ee3f6ffcd871ffe3f6ffffffff8334113ffffff833412ffefff0000003ffbfff800000c06c9964caeec00000060c000078f1e78f30f0003c7878c30cf870e18304f0fe1c3838304f1
  | 3, 10 => 0x3610668300f00c001800300f0fe70e7873cffc000000000000ffffff8003003ffffff800300f67066e7fcfffd9c1f7e7fcffc86f997ccb00321be087ccb00c06f9964cbeef01be7be4cbedc0600064c8eec000000000000c06c9960c2eef01b27be0c2ed
  | 3, 11 => 0x1807b80c80df9fff9ffcff0fe7ff8bffcff1c06c990000eec000000000000c06c996402eef01b27be402ed0000007ccbffc0000007ccbffc06c997fffffc000000000000361066ffffffc0000000000000000007ccb0000000007ccb00
  | 3, 12 => 0xc9ef997ffffff27be087fffffc7ef9f7cfbeff003e007c03e0f80fe07f03f03f87ff7ff37ffffffff800000327be08000000ffffff8408003ffffff840800c0600064c8eef01800064c800f86ff97fcbfefe1bf807fcbf0361066ffffffc0000007fffff
  | 3, 13 => 0xffffe68000003fffff7800000ffffff8334000d840000334003790668000000de41f7800000ffffffffffffc00000064caedffffffffffffc07800800c800ffffff8000000de7dff800000ffffff8334fffffc000033400ffffffffffffc00000078f30e
  | 3, 14 => 0x379066fbf4ffcde41f7fbf4ff0000000000000de7dfffbf7ffc06c997ffffff01b27bffffff00000064caeec00000064caed000ff90003fec003ffb8003fdffffff80000031fbe7f800000c06c9964caeec00000064caed079006ffffffc1e40047fffff
  | 3, 15 => 0x18f1878c3000063c0878c300ffffffffffffc003e0800030000000060c0eec000073e0c0ed07800600300f01e007400300efff0007ffc003fffffffffc00ffffff870cf0fffffff870cf1f870e18000003e1c383800000000f990003000003fff8003ff
  | 4, 0 => 0xfffffffffffff2780007cc800c06c9964c800301800064c800c06c9964cbfff01b27be4cbffffffff8000000d840000000003790668334ffcde41f78334ff00000000000001fc07f800000ffffffffffffff87ff7ff37ffcfef9f7cfb0f33fbe7c7cfb0e
  | 4, 1 => 0xffffffffffffc0000007ccb000000007ffcffc0000007ffcffffffffffffffffe3f807ff3f0f80fffff03fffe03f807f03f0c060000000eef0180738000ed000000000000301b27b800000000000000000327bffffccbff3f93668334110fe4d84033412
  | 4, 2 => 0x1b351100000001b3512078f1e7fffffc1e3c7c7fffff00000078f30f000000078f30ef870e1fffffffe1c383fffffffffc9964caeeffff27be4caedffffff80000001e0000000000c1ef997ccb00307be087ccb00fe1fe6ff37ffff840007f3400
  | 4, 3 => 0xf870e187fcfffe1c38387fcff078f1e78c30e01e3c7c78c30c36106680300f0d841f780300efffffffffffff27be087fffffffffff8001113ffffff800112fff0007fff003ffc0007fff00fffff97ffffefffff807ffff0ffffffffffffff87f807f37f0
  | 4, 4 => 0x36106683340f0d841f783340e0000000000003ffffffff03f0f67066e7fcfff01800064c800f87fe07f0ff03e1ff807f0ff0f870e1ffcff0fe1c383ffcff13e10668334ffcf841f78334ff000f997fffffc003e087ffffffff0067ffc0f3ffc0747ffc0e
  | 4, 5 => 0x78f1e7cfb0f01e3c7c7cfb0e0000000000003d9f3ffe7fefffff0007ffc003ffc1f7fffcff3610668030efcd841f78030ef078f1e00000001e3c7f8000000000000000003e1ffff870fffffffff8334000000000000000ffffffffffffce04180030410
  | 4, 6 => 0xf9fff9ffcf103e7ff887fcf10f81fe0ff07f03e07f807f07f03610668334ffc1800000030000000000000003fffffffffc00f87060870cf0fe1c183870cf1ffffe00000003ffff80000000ffffffffffffc000d84000112078f1e78f3efc1e3c7ff8f3ef
  | 4, 7 => 0x36100603340f0d8407403340e078f1e78f00f01e3c7c78f00e0000007fffffc1fc07fffffffffffffffffffffffc7c7fff0effffffffffffcfe4d847ffffffff0007ffceefffc073fffcedfff0668334fffffc1f78334fff80fe07f0ff0fe03f807f0ff1
  | 4, 8 => 0xc06c1864ca0e301b07864ca0cf86fe17f0bf03e1bf807f0bf03610668334ffc000000000000fffc9964caeefffc0000000003610668334ffc1800778030ef0000000003ffc0000000003ff078f1e78f30f01e3c7c00300effffff8000003018000000000
  | 4, 9 => 0xf67c9967feeefd9f27be7feedffefff7ffbfffffbffffffbffc06c996402e0301b27be402e0000fff8000000003fff800000f67cff8000003d9f3ff800000ff9fe6ff37f13fe7f847f37f23610668334ffc0000738000edff8ffe7ff3ff3fe3ffc7ff3fe
  | 4, 10 => 0x78f1e60c20e01e3c7c60c20cc06c9960c20e301b27be0c20c000000000000327be087ccb00fe1fe6ff37ffff87ff7ff37fffffff97ffffeffffffbfffffdffffffe7fefffffffffe7feff0000668000ffc0001f78000fffffffffffffff01b27b800000
  | 4, 11 => 0xc7ef1e7cfb0f31fbc7c7cfb0effffe6ffffffffffff7fffffffffffffffffffd9f3ffe7feff3600660330ff0d801f40330feffffffffffffc00307860c20c3610668000eecd841f78000ed078c1878f20e01e307878f20c007001800c00c01c003800c01
  | 4, 12 => 0xffffffffcbfefffffffffcbfd00000000000000000007ffffffffffffff3ff3fffffffff3fe078f1e78f30f01e3c7c000000c00c9864c2ee300327864c2ecfe7fffffffffff9ffffffffff078f1e78f30f000307860c20c0000000000003e1c383870cf1
  | 4, 13 => 0xfe4d841b3512ffffffffffffffffffff8f30e000f1e00030f0003c7c00030ef7fffffffffffdffffffffffff80ff87fc3fe3e03ff87fc3fcc00c806402eef003273e402edffffffffffffcde7dfffbf7ff078f1e78f30f018007400300e
  | 4, 14 => 0xc7ec997cfaeef1fb27bfcfaedffff9f7fffefffffe7fffffef00001f80000fc00007f80000fffff1e7ffc003fffc7c7ffc00f80fe07f03fefe03ff3ff03fdffffff80000001e3c7c000000fffffffffeeeffffffffffeedfffffffffcffffffffffffcff
  | 4, 15 => 0x1e01900c800007800800c800ffffffff37fffffffffff37ffffffff800000301b27b800000fffffffbf7ffffffffffbf7fff9eff97fcbf03e7bf887fcbf0078f1e78f00001e3c7c78f000060006000000018007400000007900680340101e4004003402
  | 5, 0 => 0x3610000334eecd840738334edffff7effffffffffdfffffffffffffffffffffffffff8334ff379f1e7bf70f0de7c7c7bf70e3610668334ffcd841f7800000000c990002eec00327b8002edf80fe07ffffffe03f807ffffffffffffffffff1fbe7ffcfbef
  | 5, 1 => 0xc06c9964caeec00307860c20cfffffff8f0003fffffff8f000fffffffffff03fffffffffff0000000000000000007380000000000000000e000007000000cfffc187ffe0e3fff0787ffe0c00000000fc0fc00000000fc0fffff1e0000003fffc7c000000
  | 5, 2 => 0xff8ffe7f03f03fe3ffc7f03f0ffffe07f03f03ffff807f03f0fe1fe6ff03f03f87ff7ff03f0f67cffe4caeefd9f3ffe4caedffffffffffffc0000738000edfffffffffffffe1c383870cf1ffffffffffffcd841f7800000fffffe7fffff3fffffc7ffffe
  | 5, 3 => 0xfffffffcfbefffffffffcfbefc06c9964caeec0000738000edffffffffffffc1e3c7c000000c06c9964caeef01b27b8000003610668334ffc18007400300efffcfffffeffffff3fffffeff000c180000000003078000000060f0678330f0183c7478330e
  | 5, 4 => 0xffffffe0c20e3ffffffe0c20cff8fe07ff3f03fe3f807ff3f0fe0fe67f33ff3f83ff47f33feff9ffefff7ffffe7ffffff7ffffff1e78f30f3fffc7c78f30effffffffffffc18007400300effffff8000000d841f7800000fe1fe07f37f03f87f807f37f0
  | 5, 5 => 0xfffffffffffffffffffe4caedffffffffff0f3ffffffffff0efe1fe68000003f87ff78000003610668300f00d841f78300f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 684 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 684 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 684 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 684 then wireAt i else 0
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
  | 6 => 42
  | 7 => 543
  | 8 => 444
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xface1ba3ebeeeb63e9ff3cfde6b7a908e6afc35ad35020cecc5070a9bc198747ba40aeafb14520c3b093e0bba200d4b7a1373b5793159132904fbd328482852e836b2d9e6f768ac76cfaf8fa69ac239f67c2c1545f3e7bea50b45aea4f30967e4f2678e64d70d67c4c6338094c2dd416478e39464688503940896301393404b2378053da3493fdb831478d4f28fc4ff81a37ddea1569278914d95fd70ba4d1e60717d95b031df0d2
  | 7, 0 => 0x1cf51ab41cbc460c1caf01861c885ade1c39af881bbc7f2a1b0398801abfa9ea1a8af6b41a7c3e521a64ce491a47400519011df918fed03b17ca406a17ab9634173e0bcc171fe5ec165ad6cc1534b36114c0bcb2148a79f01424bc5814094de5137d159a132dedb512f0a6e212462f1e120d0f3e118dea881155d4ae0ee38e400e4e2f900e2d3f570c4eb3f30c3741000c2ff5d70bf902b20b48effc0b30cb8d0afc95d40ae567ad0a6e173a09d1cbb00983d093093734660891d3ec088f503b0863fbfc084799070760e25d072f7f9a06fe7dbd06d3b6a906a1a75d06702c4b0630f1ee0587632c057641e104fe4a4c04c274a202d6b597019b0ddb00e34541
  | 7, 1 => 0x4128b85840f555e2406ff8b6402ec0493f7a90213d6d90453c3901413c2ee0bc3bf3138e3bdd40a639818752395d73d2383f350d3783c7cf368252be357fa902356cfdb333a2557d3382461d3315346132fe15b232cb631132baa1dc312bd04430f8a76830c1874830be6335305d900f2f3605002f2ce4cc2ecd6d802e36586b2dc727c82da5f53d2ce8e3042c9c7e462c5edd722b3cd3fb2a4594b82a11350a29e3487529aa2f7d297ddec9289256b127b71d742763fe5f274327e3267858ab2604191425b8ea7e248a7663242795d823af9e4323aa150623981680231151c22277646120e0c95520b904b8203a617c2014f6c61ed5b76d1ebb6f221d4ba48b
  | 7, 2 => 0x5a56fd0e59f28e5757dd024e577f56e1577cac465777f756574a0d4656d215b156b5173b5497707f549072755455dc545421da3b53e2c52953793974537871ea52bede435295139752339a14520a41805205269551b6c6ba506e1bf94f76e66f4edb45964eb5e4364deb8f024de5d95d4d2550e94d21f0954d0f6d064cdd8def4c3883bc4bd606374bad496e4b9d95564b8223a74b23d08b4ace0da249f3578a49dd75b7498cba5f49432ed84935f30748f6e8af48eba98648d1af4748a6f855485aadf047bb4e754772ad2b47544eb14754165347495d32474052eb46516fa545fe17f945ec0c414568b236427382b74262d82b42502cdc421dfd19420c42fc
  | 7, 3 => 0x79a807f8786f453977cf413977be808d77b1e1af778f12e8771bb92a75f9ddf475ae762f75a4214e748a805b74558c9373ed845973bfa58873b93c3b71e38252715367b170ff8aad70f82e5c70c409cc6f2fc79b6ec311bf6d80e6b96cf2dada6cf2899a6c9a43636bc0c0fd6af397156a793ed269fefad069d52482694e8615683bdcb16810395f673c6ad46676947a666eae5865a3f96a64e4a61b64db244e64b2fce36494b5b063e0daa3638142c16332664b632d2c4361fde9e961f39bf961c56d4a613ae8b160d8711c601628c45fe8db155f57bf115e1597525dd1ec855d1d49095bcfa0de5bc1c96e5b72c7095b5bdba75aa9b1995a7504915a6aa0d5
  | 7, 4 => 0x9a4a44089a1ae87b9a08781e99a96ef69995022598c4220c98053683979656a297332a1495fee26795f34f35947ac4979402cd0293b6f3a193646bf09250f5f5913362cd9021a2cd8eaf71d78e44e05a8e112fb38da15e9c8d9ed34a8cb2c2948c83b5408c5bedf68b1ab1fb8b01f621890870db88db1f0e88c88d2d87ef607b87e6404786624d3d85ad787d85561182847892e484554d61840328a08395fa128376031f834c6f42815d8ac98159c9f0800a23d07eed86c67eea365f7ee850bf7ebd748f7e227a457e0913087d91a5347d4a313d7cfd474b7c87a5f77c55f4947c4f2cbd7c19601d7bf0e1537b92d5907b876f077b6994847afae88b7aad131c
  | 7, 5 => 0xbb8f9513bb22517abb0557aabab74564b9596abbb94a176eb84a5fdfb777c4cfb678c9cab6595b28b6038571b5f12616b594d415b57f72bdb5390b24b50fd65fb4cd11d0b437547eb2d13a93b2998481b1c24a7fb1a7239cb17be717b0f7444bb0b58761b03607c1afe962b7af7a1665ae7c3ac0adc0bf04ad8d4892ad87244fad2a5e06ac9d4b7eac65e7a8ac5bd2c7ac52b293aaaa1b96aa446650aa1d5a1ca9a9ac8ea920f00ca7fb8958a76f3fb1a701c811a689d07ca5797caba574c317a5131d6fa369c4b1a345b2d6a30dd09ba20951b7a025d6c49ee3386b9e64f7ce9dede79d9da1da419d1ccf2c9cf79bf09c284df49bfb85349b0997579a88853f
  | 7, 6 => 0xd9c529f5d9c165f0d9690896d8c49050d8bcdf0bd633f60ad59032fad5669d3bd50dcc4dd4a27a0dd43ee6d4d41e3ef9d317b4a8d2c583e7d2863bcad266650fd233209dd1e0950bd1d9204fd130158dcfd514a5cf1ff9efcef0f6face860bb7cdd53e1bcd88a925cd886acdcd3d5fe9cd221a8ccc591d3acc4c2a12cc026b57cbdbb1fdcbd11ae8c94815a8c9472e35c92fcd1bc91bed65c90f67b6c8ca22c4c8b5b2c8c861f688c81bdad2c7ec76bfc6745f39c653f241c53766f3c4e86bb0c4529e39c433563ec3bf7ce8c353f05dc306fc89c2b9eebec2b8564bc286c8d3c1ef4465c19dc935c10650aac07263b9c047c27ec000232dbf2e94b3bdf67486
  | 7, 7 => 0xf48dc47df44186f1f3e928d1f33f23e8f2801299f27a2297f0b3b958f0af8180f08e861cf06e3af4ef3c85c6ef03871eeef8994eee9f484bee9af336ee5c41c7edc8283eedbd5e8ced9a551becb0f16cecaf56bbeca80c8bebcdba36eac088c8ea658931ea37daa7ea1f4829e8cfe071e7c71a9ae7aefbcee75f86afe724c897e6cb2dc4e69c1567e689154ce668c321e5fb1fdbe5d3c32de53031e4e485ba91e3abdd9de399324ee362e40fe2a57a68e290784ce1b23c2ee16fcc64e0f770d9e049e7b2dfcb0c11df23b7b0ded9db51dda7b50cdd8c6fafdcd3cf97dc13efbcdbf4f892dbef145fdb608901db368354db245402dae8fa02da285341d9ec8cf9
  | 7, 8 => 0xffbb238cff432bf7ff27f417fefe296bfe9a5094fe956b08fe3e28e3fd903369fd5bf050fd3aee6dfc7a2c85fbdf11d5fbac7233faa06856f9fe96e8f9a04af3f982b92ff905cab7f8fa423df8df323ff8aa079bf893c2a6f85763bff8458c3cf7adaf7bf7335d8ef72cb833f59ee1c6f52c7de2f4bd585bf4a87c20
  | 8, 0 => 0x227957f721eb7d3521a04d4e20e0c95520d3f0cc20caa2101f54e0291d7b6f651d6cc1251cca14431bfa5e071b87837d1b3c53961aea0a4d1a8a871e1a64ce491a512f1a1a47400519d9378519cec221191da051190b69dc17f80b7217cf334217beeb92179e925317876dcb165c071915d5932115c9f8f4155c76d313e03d4013d5d67113753dcd136516ba12859ef012462f1e1240e4c81203cd3d11f2fca4118dea881133706110fb98ac0ebf39420ebc67fb0dd52f760bfe0a830a944c7d0a7c280e0a79ceff0a1fa6d608c6ce2f07c4f17b0630f1ee060b2a7f0576d9fe0542e9eb0335e21d0262d47702364b0c01dbcf0801b07450011ae94c00e490f2
  | 8, 1 => 0x4c75e6344ace0da2492793734732c7a146e797ba451890474464ac9d4328eb014273a13c426ce24241bedf3841579f7d402ec0493ff68f7c3f3c68383f2081f13ea9d6383e70b6583d421e443c82caf53c1a0eb13bef7fd43b7a38d33ab903833958a0f338b59803380d8429378e462f36c21e233674907336703f89360b2631343d60ba340a2dc33380ffa7326090e231e4c1ee31caa44b31579351303359522efa42272eaf12402e8161812e0e189b2dc2dfc42b61d0852b3cd3fb2abe246a2a92cbe429dfd53629cf5f9a299e18fb28e43b1e28c93b4a2763fe5f272e9bc826f7bebc2651bd6226404a90260db4f02603f20d25b8ea7e2301d1c922b25479
  | 8, 2 => 0x6c7230226be59fe46bdfc9916ba28d866aa6156169a020e96992b6f76990f250698745fb687be4eb670c27f96633c4bb65dd194a65a9e554658d4dec6589e6d0653f837664fe0ced63e0daa3632cf898623d59bb621093cc615fcb71613a55565eb5aa6d5e9808fb5dd1ec855d220a4f5ccd19515c746d025b6d1ff95ab1743c5a659f515843cc145783654a574a0d465709eed656f6dacc56d215b156cab36256bc14ea55eec6f4557aa3be5509264154faa4b65497707f547a381d53af9a6d53a138d5536d36bc53064a7252eff8d252d9dbb352c2d7205259d3f651e8ca485169f3c25146eedb50a5f51e506e1bf94fb656414d654bd94d24897f4d092648
  | 8, 3 => 0x8ed83cbc8dbb17a38da96a018d2efb318cf9d90f8cf5db518bfe1f158b313f378acae67e8a80765f8a59084f8a31c0758955c91a887fc317873abcfc86df1b5f86ac8cc885d2e5c48556118283f51b8581a96b4a81825f16815d8ac97f3218677ed6088b7e66cd0b7e29b6107c5139427c19601d7be224367ba151157b71e4607a915ed17a73dcc57a72d5957a2bb3207a22dfb979bacece789c2ad678684b4e781bbe8877b1e1af775fe21d7656ba3b75df2cbd7546e97a7506df3b74b9889f74a6dd50744b2fc67432ac4a73d6544571ed8a39716e180b712eded371246430709007b36f96aa0c6f534a0a6efb5b9c6e9f6f316db13d6a6d7021b16ce1db26
  | 8, 4 => 0xbc493651bc46379fbbe65413bb73ec4ebaf6b536bac7e909b94a71c2b91526ddb8d96746b777c4cfb6b87180b54ee1f2b5416367b3a83e66b36f1e86b359fd8cb1b9b89cb12b8a76af3a715faec60e88adb40031ad8c860face824dbaba72f48ab8343f3aaaa1b96aa8f5ebaaa83b7faaa179779a9167427a854886da6c36e48a69ea38aa68a021da574c317a54897d8a3bc95ada31aba40a2856c09a02f27be9ee3386b9e7fde839d99e6009d8099c89d74f3089cf79bf09cdd70839c702a6a9a6fb15599563c299953801d9856c76d980b9786973ed5bb9710f95096ebd01496d0746a96bfd52d95beaa3693b4f31692b76c1d92271bc392251e76904481bd
  | 8, 5 => 0xdf2178c2dec9a6b6dd4e61d9dd1466bbdcdb46dbdcae7700dbed6b78db22e5a3da3bba91d9ce1a0cd8f8205fd8a178c2d8a058a1d87c10cfd85ec19bd7cba5ecd7202886d6f86189d64c5e49d54d50f2d4950c5cd3c19d67d2ef6187d2cda202d292fa8ed220727dd170931fd12c9509d0a58c92d03f9ce7cf1ff9efcf1dfca2cd75390ecd3d5fe9cb56f0a8cad798a1cacc134fc93813c2c83e8c00c8056c20c749d4ecc65b5b62c584359cc4fea445c43ae79cc4259c39c401c7bcc397ce49c2f82f95c2bc3d74c25b793ec24a4dcbc1da9248c1a17268c1162fb5c0eaf36bc0b1d38bc058511fbf203be4be46a967be3cff8dbdfd2fe0bd29a123bc61b383
  | 8, 6 => 0xff4ee851ff12e046fefe296bfea82cddfd6b0a0dfbdf11d5fb8c9ad2fb4c7a98faea3f8cfa6270ccfa15893bf96765a9f9305a69f83424f9f7071055f6ba45b7f65a6128f6201f8df6177178f586e753f50052a3f4ea3e47f1d02b41f18e3f7cf0cb414af0ca0198f0974715f09436ceef3c85c6ee43f5cfed85d66ced4cb68ceba772bfeb6e52dfeacb8008e9b0e5b2e98d012ee90c618ae8d4bc73e7919837e6b6c017e5b3348ae548998ee527729ee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2a2b535e2699555e1b418c1e052c65fe02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782
  | 9, 0 => 0xdec9a6b6904481bd6992b6f73f2081f13d421e44343d60ba31caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8c1aa403183548048062100e10d5201c01aa40384354806108a100c60d52010020820118354804008208010104201c01aa4024041080400820800010410000208201843548048024100c21142018a210402000000089020100e10812010020820000410403006a900801041000020820180354806108a10080104100
  | 6, 1 => 0x23040900b6081201c21aa402004104000082080600d5201c01aa402000000080082080100c4201
  | 7, 0 => 0x1420200000008000108080000001000a820384204804000000000000000000000040000000400010810000000200000000004504040007080800000020020820200000008000a080800061010000000400310404002a0808000610100000004000000080007080800121020001c20400028404000000000006102
  | 7, 1 => 0xc20400028404000108100000002000000040000000000000000010810100000004000000040000000800000020001420200000000008a080800161020018820200000008000000000054101002102020000000000820800000e10100004204000000000000001000000010001c20200000008000000100000002
  | 7, 2 => 0x1420400058404000b0810000000100000002000000080009081000000020001c2040012040400000000000000200000000000000080009080801081010000c204000000040005081000121010002c204000000040000000000000000001c202000000080020080800141010002c20200018404000000000016102
  | 7, 3 => 0x2420200000008000000000000002001aa20200048404000b08080002102000000040000000400000000000e1010000000400150404000000080000000000000000002840400090810000e10200188202003544040009080e10d52010000000000058404000b081000000020000c20400018404000a08080000000
  | 7, 4 => 0x400000000000000080000002000902020004840800000010000000000000000000000080000001000000020002c20400008408000b080800000020000000000000000006a8808000a1020001c2040005040400000010000000100228202000000000005081000000000000000000000000000108100000000
  | 7, 5 => 0x400000004006a880800000000000c204000084080000000800000020000000000000008000000000000000001aa202000000040000000000c81010021020200038408000b081000000020000000000450404000000100002101001082020001840800000008000a1020000000400000000000908100000002
  | 7, 6 => 0xa820200000000008a080800121020000000400038404000708080000002000042020000840800000008011410100208202001504040003080800000010000000400000008000a08080000002000142020004840800000000000000100028202000000000003081001081010001c204000184040000001000c4101
  | 7, 7 => 0x200000008006a88080014101000000040002840400030810000210200014204003204040000001000141010000000000000000000000000000000000000000000000000000010000000000208202003544040000001000000010002c20400000000000b081000021020000000400018408000b08100000000
  | 7, 8 => 0x14202003544040000001000161010002420400048404000000100012101000000040000000400000010000e10200000000000000040000001000000000001420400450404000b081000000000001c2020000000800a208080000000c01aa402000000080000001000000010008020200048408000708100000000
  | 7, 9 => 0x1aa2020005840800000010000000200228202000000000000001000021010000000000000000000908100002101000042040000000800640808000000100000000000000000000000800000010000000200038404000108100000000000a82020000000000a2080801141010000000000000004002a0808000a102
  | 7, 10 => 0x2420400038404000b081000161020002420200000008000000080006101002282020000000000000010000a1020000c202000184080000001000000020019020200150404000a08080002101000000000001840800000010000e1020000c202000000040042080800000020022820200048404006a88080108101
  | 7, 11 => 0x400000000008a0808000a101002802020000840800000010000000100000000000000000000000000121020000c202000000080062080800000020020820200000008000000100000002001902020000000000010808000000100000004000284080000000000811010000000400008404008408080048101
  | 7, 12 => 0x2c2040001840800000010004810100000000000000000009081000000018c1aa402000084040000001001401010000000400000008008208080000001000000040045040400a0080b6081201001aa20200000008000508100002102000142020051040400030810000e1010000c20200000000000000000000000
  | 7, 13 => 0x142040000000800090810000000100080202000284080009081000000020000c2040005840800000010000000100028202000000040000001001141018c102402000000080000000000000020001420400000008002a0808000000000000002000284040000001000000020008020200000000000000100014101
  | 7, 14 => 0x1882020000000400000010000000000208200000484080000000800121010000000000000000000000080002102000000020021040400000010010410100000000004504040009080800000000002c2020010040400000010000210200000002000484080082080001401010000000400018404000108100016101
  | 7, 15 => 0x2c2020005840800010808000a10200000000000384080024080800021010001c204000000040000000800841010000000400000004000308100002102000a8202000000080020080800000020000c2040000000800000000000000000000000000000040009081000d51010000000400120404000000100016102
  | 7, 16 => 0x28404000508100108101000000040004840800000000000000200000004005104040000001000d51010000000200000008000b081000000000000000400000008000508100012102000142040032040400000000001210100000002001504040000001000061020000000000018408000000100002101
  | 8, 0 => 0x8000000100000001000000020035440400050810000000100000004000000040000000800000020000000000000008000b08100000000000000000000000800090808011410100000004000000080000000001141010000000200000008000a080800000000000000000000008000908080000001
  | 8, 1 => 0x8008a08080000002001aa2020005040400000000005410100000002000084080001081000000020002820200000004000000100000001000000020000000800000010000000000000000000000040000001000d510100024204000000080000001000000000000000200000008006a88080000002
  | 8, 2 => 0x20000000800000010000e1020000000000000004000000080114101000000040000000400030810005410100000004000000080000001000541010000000200000008000a08080000000000000020000000000000010011410100000004000000000042080800000020000000400000004000000100000002
  | 8, 3 => 0xa820200000008000000100000002000a820200000000000000100000001000042020000000000000000000000000000004000000040000000000000020000000400048408000000080000001000000020000000800000000000000200000002000284080000001000000010000000200000008000b08100000002
  | 8, 4 => 0x20000000000000010000000100004204000000040000001000000000000000400000000002a080800000020000c2020000000800000008000000000000000000000040001080800000020000000200000008000000080000000000000040000000000010810000000200004202000000040000001000c8101
  | 8, 5 => 0x10808000000000000002000384040000001000061020001420400000008000708100016102000000020000000400030808000000100000002000000000000000800061020000c2020005040400000008000000000000004000000080000000800161020000000200000008000000100000001
  | 8, 6 => 0x4000000040001080800000020000000400000000000000100000000000000040000000800000008000000200188202000000080000000800000000000000000000004000000100000002002102020000840400000000000000000000002000000040000000800021010002c20200000008000708100000001
  | 8, 7 => 0xc204000000040000000000000020000c20200048408000000000000001000000040000000000000008000000200000004000584040005081000811010000000000000000000000100006101000000020001840400000010001610100000000000184040000000800021020000000400058404000000000000000
  | 8, 8 => 0x2c2020000000000000010000000100000000000000000000001000000010000000400000008000b08080000002000000040000000800000010001210200000002000000080000001000000020002c202000000080000001000d510100000002000000040000000800000020001c20400000008000000080000002
  | 8, 9 => 0x4000000000005081000000010001420200000004000308100000001000000020000000400000008000000000000000000000040007080800000010000000400000008000000100000000000142020010040400000010001610200000002000000080000001000000020000000000000000000000100002102
  | 8, 10 => 0x420400000008000000000000001000000040000000800000010001210200000000000000080000001000061020000000200000008000708080012101000000000000000800000010000a10200000004000484080000001000000010001c2020000000400000010000a1010000000200000008000708100000001
  | 8, 11 => 0x80000001000000010001c20200028404000000100000001000142020000000800000008000000100000002000000000000001000541010001420200000008000000100000001000000040041040400010808011410100000004000484040000000000000000000000000000008000000100000001
  | 8, 12 => 0x20000000800000010001210200000002000384040000001000000000000000200000004006a8808000a1020002c20400028404000000100000001000142020000000800070810000000100024202000000040007080800000010002c2040000000400030810000e1010000000400000008000000080012101
  | 8, 13 => 0x400050404000000100012101000000040000000400090808000000200000000000000080000000800d510100000002004504040000001000000010000000200000000006a880800000020000c20200000000000a080800000010000000400000008000000100000000
  | 9, 0 => 0x2000000040000000800000010000000100000002000000040000000800000020000000200000008000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 178 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 178 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1404 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1392 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1404 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688)))))) (range_split (range_split (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864)))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split z7_1008 (range_split z7_1024 z7_1040))))) (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216)))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 (range_split z7_1280 z7_1296))) (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split z7_1360 (range_split z7_1376 z7_1392)))))))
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
private theorem z8_864 : ∀ i, 864 ≤ i → i < 878 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 864 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 878 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 z8_528))) (range_split (range_split z8_544 (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)))) (range_split (range_split (range_split z8_656 (range_split z8_672 z8_688)) (range_split (range_split z8_704 z8_720) (range_split z8_736 z8_752))) (range_split (range_split z8_768 (range_split z8_784 z8_800)) (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864))))))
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

def target (x : Fin 7 → Bool) : Bool := (9591946322570194878925638061918740479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [15, 14]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96235__k11_aux

theorem PEqualNP.Outside.V_meta_96235__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946322570194878925638061918740479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946322570194878925638061918740479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96235__k11_aux.upper, PEqualNP.Outside.V_meta_96235__k11_aux.lower⟩
