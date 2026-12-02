import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128727__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xfa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50fa50
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfa10fa10fa10fa10fa10fa10fa10fa10fa10fa10fa10fa10fa10fa10fa10fa10
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa00fa500a00fa500a00fa500a00fa500a00fa500a00fa500a00fa500a00fa50
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0300000f0300000f0300000f0300000f0300000f0300000f0300000f030
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xd8d8d8d810101010d8d8d8d810101010d8d8d8d810101010d8d8d8d810101010
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a5050000050500a0a5050000050500a0a5050000050500a0a505000005050
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0000030300000f0f0000030300000f0f0000030300000f0f000003030
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xa00fa100a00fa100a00fa100a00fa100a00fa100a00fa100a00fa100a00fa10
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfad8fad8fa10fa10fad8fad8fa10fa10fad8fad8fa10fa10fad8fad8fa10fa10
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa0ad8d8000010100a0ad8d8000010100a0ad8d8000010100a0ad8d800001010
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0afa500a00fa500a0afa500a00fa500a0afa500a00fa500a0afa500a00fa50
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0f00000f0300000f0f00000f0300000f0f00000f0300000f0f00000f030
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa0afad80a00fa100a0afad80a00fa100a0afad80a00fa100a0afad80a00fa10
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 4), (1, 9), (5, 4), (5, 13), (8, 9), (8, 12)]
def r1sG : List Nat := [0, 1, 5, 5, 8, 8]
def r2sG : List Nat := [4, 9, 4, 13, 9, 12]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519117124612]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3030e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_13

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 4), (1, 9), (5, 4), (20, 4), (5, 13), (8, 9), (8, 12), (28, 12), (29, 13), (17, 25), (24, 25), (29, 25)]
def r1sG : List Nat := [0, 1, 5, 20, 5, 8, 8, 28, 29, 17, 24, 29]
def r2sG : List Nat := [4, 9, 4, 4, 13, 9, 12, 12, 13, 25, 25, 25]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 34
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffd2784afee28888fdb62c9ff3c15aefe8a74740e69b917ce0a0c8cedc9a0b92da8a0e89d7564fbbd33d0093bcdc72bab25d3a2cade290bda89ed4e6a577411ca4e6fa87a2c3109a9fa33eb09b89ef888cd79fbf8793e3e8804a92d67a4535ac740b95c57184a9af6b0fff8f618f55705478f6c75300a4c74ea4f45b2d9855e71fed798607a7b254
  | 5, 0 => 0xdc9a0b92d7564fbba2c3109aa05e836f9d29867a9655067c95e373678ff037468c6034cc872b0d7a865805667f3a6b5974bc402668219fae57a08a914ea4f45b369599932e4aa4b60a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444444403300330c0c0c0c0003333cc00cc032323232c0c000022222222
  | 0, 1 => 0xc888c88b3002200cc88cc8a2202220cc44cc462002200cccc00030303030
  | 0, 2 => 0xccc0ccc30003000cccc88891331133c800c8000220022808080833330303
  | 0, 3 => 0x33333300ccccc0c00003030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48ce5480c0544040641a027448de844b90044014444b50a448145448d0c44ad0044040a448c0544a0e64180a44188204
  | 4, 0, 1 => 0x4a15144a14744dec04aa50a44a01444a00644cd00448d07480d0044a012448c514400c441a0e444ad074480a644a00a4
  | 4, 0, 2 => 0x1a0184184054
  | 5, 0, 0 => 0xd246802a468b015234022a9b8d00548c4802a46801d523400aa048d004aa46802e523401523400ca01a0044024602a00680811234014a968d005
  | 5, 0, 1 => 0x1280190091a0e804a00a4
  | 6, 0, 0 => 0x48d004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4e921f663077de0b9e988b16
  | 0, 1 => 0xb96d80ff6914de9900f8899c
  | 0, 2 => 0xdfc980f9e6ff980216914feb
  | 0, 3 => 0xfe8f9c014
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd00de221ffff2fff000f32
  | 0, 1 => 0xff2f32ff2f32ffff32e001dd
  | 0, 2 => 0xfff1d0f320cdff2000110e22
  | 0, 3 => 0xff2fdd1dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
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
  | 4 => 11
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xecbbbbbeec73bb34dfd80930de9ba60eb6fa207d90aabb658ca667118658056657a08a9136959993159ce3aa
  | 5, 0 => 0xdf04d5e26b7d44eb64e0fdab43d60cad
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 4), (6, 4), (20, 4), (6, 14), (8, 12), (10, 14), (28, 12), (30, 14)]
def r1sG : List Nat := [0, 6, 20, 6, 8, 10, 28, 30]
def r2sG : List Nat := [4, 4, 4, 14, 12, 14, 12, 14]
def mpG : Nat := 0xff
def pool6G : List Nat := [33114701431812]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc4f0ceaa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8ffa8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 4), (3, 35), (5, 4), (6, 4), (6, 38), (7, 39), (32, 36), (33, 35), (34, 35), (34, 38), (37, 36), (37, 39)]
def r1sG : List Nat := [0, 3, 5, 6, 6, 7, 32, 33, 34, 34, 37, 37]
def r2sG : List Nat := [4, 35, 4, 4, 38, 39, 36, 35, 35, 38, 36, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763869188]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb6f5a4a5b418ce34a71197399b5b931976e5fe7b4bb5933c3e9727f5
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33000000335500000055ff00000000cc00000000f0000000f0cc000000ccaa000000aa00000000ff
  | 0, 1 => 0xf0000000ffa000000fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x52194582145317453264532143241432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc5359fc0300c3c33aca603f
  | 0, 1 => 0x3c3cbe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44d65dff2bb2e7dbb29a200d
  | 0, 1 => 0x182fff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 4), (5, 4), (20, 4), (17, 49), (32, 36), (33, 49), (37, 36), (52, 36), (48, 49), (53, 49)]
def r1sG : List Nat := [0, 5, 20, 17, 32, 33, 37, 52, 48, 53]
def r2sG : List Nat := [4, 4, 4, 49, 36, 49, 36, 36, 49, 49]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [58502638994436]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 12
  | 4 => 40
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8bdcbbc67bf07e3f670e630d6010e49e47475e7841a51bed3ebf3df43b428be525ce345112edfe1005662efe0236fca3
  | 4, 0 => 0xe88d8ddce7ce3358d6ebbf24cf1e7bb9c3d1acaec0632a3bb4259e4a9f9ae12e9c7b160e898dd90f828c9c257a4bc2d077ec0a57701ec6ec6e3fb4f3670e630d65d2767564bf805662470f78614fedcf600260f0531db19e50a540c04c2c49974b506e3348d15fec40f5afb83fdbe76039fd013c305790c42f79f1962b92d55b296782a022d1617b16a4cebd11b997b0103d08380617c05902f8fc7802503902
  | 5, 0 => 0xd6ebbf24c718bdfca9f456be9c09c6a78c308bbb77ec0a5764bf8056531db19e4e565e094b506e3343ca2f9142547b2634e74be6327f83aa218c661015d5e5000617c059
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c22000000000000cc000000cc00032003200300030800080008000833000000300000880088008800883000300030003
  | 0, 1 => 0xcc000000cf2000000300000440044004c004f00030003300308800880000008b3000000000000c8008800c8008b3002200330022
  | 0, 2 => 0x88008b3003300000000cc00cc004400451001100110011000000000c000e2002200000000cc00cc00c000022002200200020
  | 0, 3 => 0xcc00cc00c000c3000300000000000000000cc00ce2000000220000c800c800c800cb30030003000300c000c000000033003300330000
  | 0, 4 => 0xcc00cc0088008b3003000330030cc00880000000220020002200200000cc00cc00cf0003000330033cc00cc000000cf3003000000000
  | 0, 5 => 0x30000000300000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1d03cc21d0314740c72cf338704c51cd314c04c51cb32891cc81c631440cc20403
  | 4, 0, 0 => 0x14705d41421c145881dc45856c346851c14147059460a1c14147057414a1d44585500414748345451d44147053414705244451c1428704f4
  | 4, 0, 1 => 0x14706347c704f41621c148451c1458704f41c13dd48051c140051d0358524747c51c147c51d0414a04047c578145851c145851d0420a1c14
  | 4, 0, 2 => 0x7c504041470464585040414101d458750f49451c1414101945851e44
  | 5, 0, 0 => 0x585287055614778155851e805562051c150161c13d007c51c14016147051f5851c150051c175275851c155851c13d5614705d55851c101569851c155851c171401470524
  | 5, 0, 1 => 0x5850404
  | 6, 0, 0 => 0x5851c14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb1a00e32e690b849a939
  | 0, 1 => 0x1ce84676ce98b80bbbee
  | 0, 2 => 0x2bf0fd59502660fd262
  | 0, 3 => 0xfdac003e08bbbc64c3fc
  | 0, 4 => 0xfebcef824a1fecffcfc0
  | 0, 5 => 0x284
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35f28ca3ff00328ca328
  | 0, 1 => 0x35f2835cd7ca328ca328
  | 0, 2 => 0x3f8ffcd700328fe328
  | 0, 3 => 0xffcd001f28fffffca3f8
  | 0, 4 => 0xfe3ffca32835cd7ffff8
  | 0, 5 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 4, 6)] (by decide +kernel) (by decide +kernel) low_29

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_39

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 4), (3, 35), (5, 4), (6, 4), (20, 4), (6, 38), (7, 39), (17, 49), (19, 51), (32, 36), (33, 35), (33, 49), (34, 35), (34, 38), (37, 36), (52, 36), (37, 39), (54, 38), (55, 39), (48, 49), (53, 49), (50, 51), (55, 51)]
def r1sG : List Nat := [0, 3, 5, 6, 20, 6, 7, 17, 19, 32, 33, 33, 34, 34, 37, 52, 37, 54, 55, 48, 53, 50, 55]
def r2sG : List Nat := [4, 35, 4, 4, 4, 38, 39, 49, 51, 36, 35, 49, 35, 38, 36, 36, 39, 38, 39, 49, 49, 51, 51]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [60710285739012]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 5
  | 5 => 97
  | 6 => 133
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcfbbcf90955e8d4092c7526c817f48536f9e9b02
  | 5, 0 => 0xb511d02cb0d41b38b0956fc7af580819aeeb12feaeb8e09caad4a094aac7ec70aab49acdaa6e0a29a757ac58a5cc2e5fa52d31589deb677198bfa3c6985f1fcf961debb894cf060b9474cd53945a99ae86c1752e83626563804c07928048eb9c7f8be3bb7de3d0bc7c01311f7a29bd646f0791946d6cc1456ccf904f6ae7457c693ad1dd6607c1e75ee665c65a9dac6c5878d24c50c3f7684f2fb34e4eae918e4dd573c34af737b14ac4c32d452ca5b14065cc1b3bae95d233dede7b2fc3c6682f18bbbe2b722a3e26cc887026c9cefd25593020250e8fe224a0641a2400a81122b257691fb5d19e18ffee9d17b9423b15bdd65d1468a5b205502403015eb384
  | 5, 1 => 0xff4e66f4fbc0e648fba6b2a3fb039081f8aa2cd8f75bdc30f4e43a9beec746bdec20ba37ea623ca5e17ca09de1626cf8df9a2d33d827f0fcd4a533ced3f7ebbbd104ce51cfe84ad8ccc3d867cc38d61ecc274cf7cc1ea279c92a959fc5babed7c55144efc50cfc40c4491746c1a046dbc0912a16c039702bbc713771bbc0772cb76a69dd
  | 6, 0 => 0x7cb261947c89c1b179ebcb4579d197a0792c266a78d1490b783eeb3e7824b79974e14ff774c71c52742a57f4737c8a9572c2b7ec6fbbb0286cf22bba6c5436476b70d9b56b56a61063f25c0d63cc237f60769a71602887c15c4907235a3bd4ed59a155e657d137ce57adc6a056baafed4eae918e4dd5ab314bbf496a477f15a440ea8d6a40c6c3393f1df3553f020b743e5066413c7becc63c111c8639f23b4436a95e292d117dc029cd67c828232861258291551e286fb2183709d6180b7bd416ea88c316bc180e1570480013d1ffbe13c0a56113a671bc0fe011240d1976be0a5e13fe066ea6de05381bf604e9a55003de4571024a52df00d1709f00804d26
  | 6, 1 => 0xfcca0c88f96c7141f8c743faf23c6a10f0ed9ce9f0447a19effbfaffecf79b0dece08e9decb5009beaa6bd03e9a5e9c5e55b1352e2ec55e1dfe6ef12de1e2226d891550bd887ca38d3461684d32be2dfd2bf3f61d04b2f33cf4fe8d5ce7d3e72c5095a34c1bbf05bc0aa4293be98f3a0be4f6e8cbde63789bc67f6b4bc5f6c20bc45387bb9c2216cb4d44326b437223bb1452999aff00714ac3a71bea542467ea52812d9a2103d09a0dd3c66a04dfaec9adb30cf990c6155987754ad984bc6ab972f164d970ccded94009318927f06f491f62c138a2394ca87e8588e856379f184f7d11f841e904882112b2680acfaac8092c7077e36a1b87dc654b37d794bf1
  | 6, 2 => 0xff936efeff793b59ff67e0fcfe76ec8ffe4eff39
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525bef1a836a7f84cc59661eed3963660d182092a6e67d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d60322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0ff00ff00000000a500a500a500a50f000f00f000f0ff000000ff0000f000f0000f000fcc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0xa000a000a000a0dd00dd00cc00ccff00fc00000000ff00cc00ff00ccff000000ff000faa00aa00550055ff00cc00000000fa00ea00fa00ea
  | 0, 2 => 0xff00fffa000000fa00000f000f000f000faa00aa00a000a0af00af00af00af0a000a000a000afa00fa00fa00fafa00fa00000000
  | 0, 3 => 0xfa00fa00f000f0f000f00000000000000000fa00fa55005500550055ff00ff00ff00ccf000f000fa00fa00000000ff00cc0000ff000000ff
  | 0, 4 => 0xff00ee00000000f000f000a000a0aa00aa00000000ff00ee00ff00eeff00ff00050005ff00ff00f000f00f000f00ff00ffcd00cd00cd00cd
  | 0, 5 => 0xfa00c800fa00c8ff00ff00aa00aaf000f000ff00ff00000000f000f0ff000f00ff000fff00ff000f000f0f000f00000000ff000000ff00ff
  | 0, 6 => 0xaa00a800aa00a8ff000000f00000ff00ff0000003300003300000033f000a000f000a055005500500050aa008800aa008800000000550055
  | 0, 7 => 0xaa00aaff00fc00ff00fcaa00aa00af00afff000500ff00050000ff000000f0f000c000f000c0ff00ff00ff0000ff00aa00ff00aa
  | 0, 8 => 0xf000f000f00000ff00fa0000000000003300ff00fffa00fa00aa00aa05000500ff00ff000000000f000fcc00cc00cf00cfaa00aa00ff00ff
  | 0, 9 => 0xff00f000ff0000ff00ff00a000a005000500050005ff00cc00f000c0ff000000ff00aacc00cc00ee00ee0000fa000000faff00ff00ff00aa
  | 0, 10 => 0x5500000055ff00ff00fa00fa55005500000000ff00aa00000000000000000000ffff00f000000000ff00f000ff00f050005000500050
  | 0, 11 => 0xff00fa00ff00faff00a000ff00a0ff00aa00ff000000000f0000000fff00ff00ff00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x61c08a4120c40740c0c08540604004406080804
  | 5, 0, 0 => 0xc0c3a000a0cf9e020141870200ea8c120c39c5362418700a0cd01005d46030e00ca960e0401750200a982ea18b010055430c061ca2860604992506448011ea181871c01468c061c0286161c0805
  | 5, 0, 1 => 0xc44b011eab86030e9541ad0201628618ac3805540c08052a301900e01430c501c0283201c080518241802aa40b070201538c061c02830e980a55443019e00a904830e0151830e0402a206040215
  | 5, 0, 2 => 0xc301876ea8819e027143030250aa860e04a1850c301880ea19b07027146030e70bab5061c03450c0c8b302a1818702c9430c0670aa86480c3b150c301911ea0c3814ac143035e1c0286061c71c5
  | 5, 0, 3 => 0xc0c3817aa19e07020143070201daa206780945120c3ba00ad8381005d5c830e04a2b5180c3805700c80702a19b01005546030054ba89061c0345064038138a19b07025141870250ba83201c08f5
  | 5, 0, 4 => 0xc1c08092b20187029541900200aaa2071c0805201c08030b18187020146030e022aa26c780805061cf0128a0e2070295418702021a833c0404250c0c3c100a0c38180fd511e0200c2867c0dd005
  | 5, 0, 5 => 0x604e152ea1c09c305d43030055a2862c1c09c50c04e1530a181811f354191023cba86980c38050c4408f30ab81814a5557070294c2cb0e0401750c315802aa0c3ca005d43030e71a28c501c0175
  | 5, 0, 6 => 0x30e01a175
  | 6, 0, 0 => 0x1818702514d86180c38060d44187027183070200a9860c0c881005583110e0401860c0c3c70201830c061c03160c0c381260183030e04e50644186030e01834f061c0806061cf01005da706061c08060c0c38100c183030ecc0806
  | 6, 0, 1 => 0xc301870095a8830e0401760d4818702018191201c0806008819e02014351060401560ca01870201950606040156061c0802eb18324180c38060030187005d4351067808060018603005543030e0404d6061c0802a5d81910e040176
  | 6, 0, 2 => 0xc0c0801e5583070200798600b818702954354061c08060c0c0802aa5a406061c08060c0c381800183030e04053644181870271830c061c01760c0e20702018338061c09c6000c80702015706061c09c60cf86030e01832b061c0806
  | 6, 0, 3 => 0xc0c807020181870200e1760018181385540060e04e1855c0c381005d83030e0405560c0c080385583070200e1865c18181005597060e0401864418187025183030e04021606b4381005d8187020079760018191023d510606780806
  | 6, 0, 4 => 0xc3018700d19ca2061c08060d44181003d83112c1c08065c18187029591066c1c08060c0c093005583030e040426440c381005d830c061cf006700c381005d9106060401564418381006180030e04e1750ce018100558006061c0345
  | 6, 0, 5 => 0xc1c0804a6183030e0405760c0c38100b181870200bbf6440c39e020183030e0405060c0c381385d80030200a975001c080305d43030200a92600180802a61430c061dd0060ce01870295ab06061c08060c301870055830c06443806
  | 6, 0, 6 => 0xc0c3a6020183030e7809c60c0c0802a5d83070200c176720c3810095800c120c38050c0c3813955835a061c08060cac181005583030e040596061c0804a5dac06061c08067218187027194030e04017654181870201830302012956
  | 6, 0, 7 => 0xc3018700719706180c38060d7018702018338064438160c0d687020183033e1c08060c30187003d81873c0402560c0c38138558303221c09c60d6c18702019c830e0401767218181005583030e0402960c0c887023d818703000176
  | 6, 0, 8 => 0x3033c0401560c1cf01006183032278080600186030e71430c120c3806
  | 7, 0, 0 => 0xc0c38100719706061c08060c0c381003d8351061c080600186030e0143030e0401560c0c887020183030e7808067218187020183030e0401760c0c381009580030e0401750018181005540060e040185441818702018338061c0806
  | 7, 0, 1 => 0x6061c09c5
  | 8, 0, 0 => 0x6061c0805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaf80f9fff803eb922a83e7cfd03215f060f318b5554dc6
  | 0, 1 => 0xaa8089bacdabff8007eb1fafd03275530e7f580057cdfe
  | 0, 2 => 0x3ff5a064141fc1d54c44faff8e00360abe6ff57cc00
  | 0, 3 => 0xaf98f95f0000000ff2ab239fffff55f07f8000fd017e6f
  | 0, 4 => 0xfff8015f0112aa6007ffdfefffc03fff9f141fffee336b
  | 0, 5 => 0xad03f5ffff1abe0ff80007cfd7f27fffe0d41f007e81ff
  | 0, 6 => 0xaa838dfa0043fff02814e05af80a8aac8e2a00e1000039
  | 0, 7 => 0x38dffc7faaa6e3feb39102fcd95a01e3fffc87fcdd6
  | 0, 8 => 0xaf8021ff30000a7ffd7cdc65067fe00060f318f5d54dff
  | 0, 9 => 0xff8321fff91141900feb078fd03ad98c7b80a6377fffd6
  | 0, 10 => 0x6453fffff9559007fcc000000dfff0003fe0fe028038
  | 0, 11 => 0x7fcdfeff83a9ff364001f01fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc4fbffff8828020781d9ff013001f898339ab17d1dc2
  | 0, 1 => 0xa00819fdd8bffff17f3de2f01301f4777ff9ef17f3de2
  | 0, 2 => 0x3be02603c0ec17d1dc2fa3b85e0760bfffffffffe2
  | 0, 3 => 0xfffffe1f89800000e82e23dffffc41f89f40000007f67f
  | 0, 4 => 0xfe7bc41f8983e8ee17f3de2ffffc5ffffffc0ecfe73562
  | 0, 5 => 0xfe7bc5ffff883f13e80001df03b05ffff8bc0ec178099d
  | 0, 6 => 0xfa3b85e02603fffff80c21d0a00800b88f7e8ee100001d
  | 0, 7 => 0x1ffffffe8ee17809800fecfe1c8183ffff17d1dc2
  | 0, 8 => 0xfc4c1ffff880610effffe200003a00000339ab17d1ddf
  | 0, 9 => 0xffd7c1ffff88000007f3de2f013019cd5883fb3fffffe2
  | 0, 10 => 0x5c47bfffffc171107d1dc200003bffaf83ff5fe82e23d
  | 0, 11 => 0x7ffffffa1381f4770800a017fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
  | 5 => 94
  | 6 => 172
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa9fff9b7a7f84cc5a73d78b3a5e2e6eba440f2e8a2f2a240a2cd9a489f7c22c79d87924f993cbbdc99112dda9765a7cd876461b4833f9bf3829a1c397be6fd7a7885932778257242743abcb47420890f723117166ee5a3856a4114a3610071f1518c533e4f21b61f4e7101904dbb401e4d2f17ee4c92df214ad6dfac49a574a3484808ae440559ba41afd013418c2a6840cbe546356a32e532d7b03e30d2d2b92ef92b732c1f76d027b801ee2697b06525b22e8923cb3ae6236d2b7b2352f7d6213c63e81d18d2041bb2774c1ab2d62819a9975a16ea88c31635af2f1587127d113c3c0a1122086510f1d9f410d7a64f0c8ccfdc068dd81704b9995201956e55
  | 5, 1 => 0xfe31964dfdb93c9ffc6186b5fb901ab8fae95cdcf96e662cf59f7d8af2f91e47f299d130f259d6baf1337678eda75cbcea309744e9e6352ee91e897be59b5ebbe5812b16e2d58cf4dcab91a3db9230abd8a1bf30cfa1ef83cd4c9b1cc7004502c281578ac0cddd6abdbfbcf3ba5e2504b59fecddb0261a32
  | 6, 0 => 0x5996289b57227ddb568436f9566a035455bbd1f454cfd6d553a251f453083dc55246f9234f577b814f3d47dc4e181c2549a9e39047cf14f8479e5ac5446534ef416dcc4a3e9797923d22f5d73c61b9213c031f573afeb71c37b848e432abd2bd326207382f7892332e91394b2d0dfcc72ce3c5992b02e9f02afc17e62aa13bac284bd6bb26f831bc25cd91e925905e7a25685db02485f87921ce839f2182bb76216887d11bda94ab1bb2774c1b3fc8261760dd5a16175111153da8bc14a6b234145f2cc212c3ee3b12bc9db91249c6e810ea4d4910aca41e1085cab810710c500ffabc5e0e50dca60aa9465e03f2196302faf5b5025175fd0211824901e5f447
  | 6, 1 => 0xa5e2e6eba3e41fb8a3c9ec13a22b8d0ea13b89999adf2fac997e9dea996aad23970843d39661eed395f8d0d39553c75a941ee1eb93b1f77a9367956491225c2090aa02728ffb421a8fd40b788f1cbef18f028b4c8dfb50e08d251d198c5f2bff8a68fb878a3b60988885b5d1869f6fdc863cd907861e251485f2971284d010b88289d7c08202ddc9811e803b8118f013802b286e7fb17ead7dac210e7cd87af27be4219c7a37419573a32292739c8f0d732590316f149ea96edab9be6ed249926ebff4bb6ddf7d246beba3996b454bb36adaf0ae69e6349c68c866b268111a2b66643a24663d22966553873963069edd62457c065f214d135f12804e5acf0d6c
  | 6, 2 => 0xff1c5b1cfab4a6aefa7716b0f6b07824f0f1c6abeff69d78edb8bde4ec090fb3ebabc705eb919360e703f20ae5da9ff9e540dfade25e28a0e114841ce0ba0062dd1e0fa6d3806238d071de20cd4c9b1ccabdc41eca21c25cca141635c635aae5c5933e73c53e9485c4a0223fc1ead472c1d0a0cdc1975700c16b656ac1070e10bfb70f65bc436a2eaf4f0081aeadde77ab525bfcab07f9e6aa84bb06a96ded2ca912d827a82ef62ba6bd2373a6a2efce
  | 7, 0 => 0xf150752ed8f9f269d1cd36f1bf98b147ba2e0454a5e2e6eba3f876e66e21827544608fe22932dee32659db281249c6e811927a610ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x628044040203880804031010440e2026098040400320408822010100006100001022004103880882031011040a20268082404410088080005080000c41000001c200c5310808040510100000002001082050831480800010803140e2026280c404c50288080c071010280e2020301440400000002006290100000001
  | 1 => 0x20081000c010200188204002044080042881000c1102000042040032440800628810000e1020000c2040010440920209010000a102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd008f30908008e10200914434c2ca0802481c61440c2040
  | 5, 1 => 0x38c3cc0916133d15c204c04958055424008c3cf4d048444f
  | 5, 2 => 0x8f7808116a180c60c7de45d35c44c65b680442653240
  | 6, 0 => 0x9d1902080a238020a40270260820a008994c08c08c9028e2
  | 6, 1 => 0xb428e09009003e3802a678c092c8c23eb4420270ab08caa9
  | 6, 2 => 0x2c8ad3270a70829e59028e5000a800822679c0268002264
  | 6, 3 => 0x32380232708c0a38803cc9023c24638230913c000c3115e4
  | 6, 4 => 0xa08009e60828278e42409e380c902082b02324b023248e0
  | 6, 5 => 0xa79cc964ac28e0880
  | 7, 0 => 0xc30c30230c30c30c08c082
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 2 => checkCutEntry dom_53 roots_53 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 97 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 97 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 133 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 133 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (1, 9), (5, 4), (20, 4), (5, 13), (8, 9), (8, 12), (28, 12), (29, 13), (17, 25), (17, 49), (24, 25), (29, 25), (32, 36), (33, 41), (33, 49), (37, 36), (52, 36), (37, 45), (40, 41), (40, 44), (60, 44), (61, 45), (48, 49), (53, 49), (56, 57), (61, 57)]
def r1sG : List Nat := [0, 1, 5, 20, 5, 8, 8, 28, 29, 17, 17, 24, 29, 32, 33, 33, 37, 52, 37, 40, 40, 60, 61, 48, 53, 56, 61]
def r2sG : List Nat := [4, 9, 4, 4, 13, 9, 12, 12, 13, 25, 49, 25, 25, 36, 41, 49, 36, 36, 45, 41, 44, 44, 45, 49, 49, 57, 57]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [67333225972740]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 23
  | 5 => 125
  | 6 => 100
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf7a2b905f1cfc0eaf0027267ef765f08e98767a4e9036595e8775236d688f1f2d1bef356bfeece3db3e75d669e2da6569961b66f4e3e8127363cd5942db2c78123f11cc022be7bea1cb915b01ad6471512a406f31217f394001ce75e
  | 5, 0 => 0x80c9cade80145ab97f81ee867ef74ad87e6b37797bd9710d7517cdda73d064ef734451907177030d70633c7f6cbdc00c6a77f63b6465085563d8f4f65f27abb05d9b48db5bc8a37955ef3770550fc169550700464c9894ee47ddb5b647a73aa54646a1be45816c3d426b12b73fc20c153fb019483c83c5a33909422d35f0e9543505db5034509ff833325f93324fbdff2f3ffb042c102ce22904bfaf2837567924b558852398b73e2395a6c323678f5e22db7bff21f6cec42175b346216abb6520a9b4a01b9ad06b1b5d4cf81a84195e16e0379315ae2502133433a812ded36c1130afbf110118ca10a49c600b6022120aa9e3ee0864209d04daac7100f65b76
  | 5, 1 => 0xfdb7f518fb80b330fb6b020efa6c9fa0f617fda9ec9530f8ec30d88be727872de61dbf77e481e238de9107b9db463241db388086daac6d27d8df1ea4d2b01556d245433ad1e011d2d01159c6cf854667ce0d2594cba47410cb3a6d0cc9db64dfc91d8b4ec65c9f9ac6570cbec4d21118c17fbc9abdf85649bcbabf19bc2eabbab702e70eb6c1fa17b561f6a9b5254638b3128a63b2f91978b2867704b0b48baaa6c2c5d3a4ea823fa4353d8fa00122a09fc9821d9d7c73a79cf060489ca300749ba60e379a6147f399e8bc52974745c89745018f94a8c44e9453641294189799930680638c1e749489d8b1438917413788694569
  | 6, 0 => 0xb447dafcada26761a6e0c42ea4dc2004a36b5f6a9d5df0fd9ad404d69a0f4b3798e0db9892a540658caa87f38af957958339e3cb80e049558021adcc7f6599de7dffc10e7d1812c87d0dd7437aa3c063704f405f70235e056c688153674d25b661c1332d5ee01e1c5e540abd5cad112c5c2c0a365b9ff6d75842d63c53273b715185ea6c5060bce14d41b4924c65983e4c0c8297499f19ae438ca30643008fa741b065993e2f4fbf3bfb070634871b093191ecb125a9ce352329fa6321232dd11ef1044d1be96057195f743018b992351886e8891320f15a121598db0e1f18990ad37b0108f8b3900599323205304ddc0182928b0112603d006bdb7e00006513
  | 6, 1 => 0xff18b6cdfdf10938fdda1512fd4e01b3fc3f9204fa6ceca2f7b8d8bcf71871dff68c5e80f544f595f4cb49d7f3ab496ff2500e80f204cb47ee343dd0eaf3f0ade7ad1545e72101e6e702f0b4e5d998fbe5bee527e5537acfe4c76770e1c2782edf19718cdb4b5afbdab5d8dfd857ce59d5fe33e3c0e48d2fbffa9977bd3c0fb6b79a6cebb70e598cb67a6c83b4d3ee5b
  | 7, 0 => 0xe3c1d732e335c3d3e054aec2dda09adcc50133aca323d1d6938a29817f4ea5b8788d02856921a5eb66c80b75390efd9136487f01
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444444444444447333330033303300cccc0000cccc0000303030303030303cccc0000c0c000030303030303030308888888888888888000003300030033
  | 0, 1 => 0x484848484848484b333333300000000c0c00c0cc0c00c0f333330033113300cccc0000c4c40003300330033003300cccc0000cc440003311331133113311
  | 0, 2 => 0xcccc0000cccc0c0e1212121212121218888444488884444000333303033333c8c8c8c8c8c8c8ca0202020202020208888888888008802222220022202200
  | 0, 3 => 0xcccccccc40404043030101030301010cccccccc80808080000333300003333c4c44444c4c44447333333333113311cccc8888c8c8888b333333330303030
  | 0, 4 => 0x8888888880808083333333330302020cccc8888cccc888a222000022220000cccccccc44444447330330033303300c8c88888c8c8888a222222200002222
  | 0, 5 => 0x444444444c4c4c4f333333300003030c4c4c4c4c4c4c4c5010101010101010000000000c0c0c0f333333332323232cccccccc44440003333333330300000
  | 0, 6 => 0xcc40cc40cc40cc4000011110000111100000c0c00000c0f333303033333030c0c00000c0c00003311330033113300ccccccccc4c4c4c7232000032320000
  | 0, 7 => 0xcccc8888c0c08083301330133013301cccc000044440003131303031313030ccccccccccccc0c0101111101011111c0c0c8c8c0c0c8c8101010101010101
  | 0, 8 => 0xc8c80000c8cb333333300003333000c00cc000c00cc0003333000030308c8c8c8c8c8c8c8c202020202020202cccccccc04040404000000013131313
  | 0, 9 => 0x8880880088808803333333300001111cccc4444cccc4445111000011110000ccccccccccc0cc03333333300000303cccccccc0000888b333000032320000
  | 0, 10 => 0xc0c00000c0c3030202030302020cccc0404cccc0407300331133003311cccc0c0ccccc0c0c3030000030300000000000008080809313131313131313
  | 0, 11 => 0x2222202022222020ccccc8c8ccccc8c8000222200002222cccc8080cccc8083232303032323030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa080904062899240a2011140608090406201014122010741c1450f41c28681418141074162810740a08080406201074122010140c1410740c14084406080804
  | 4, 0, 1 => 0x1c145164062838440c0c10740c0c08441c2811541408394414042144
  | 5, 0, 0 => 0x4c1450202a6128a04915185140422980a8810151c1452108a1450202814f8514083a8e0a28f075302810738a7428a26494c0a0210e28e0a28d8251c1440708a68288041d4c8314080a982e281015
  | 5, 0, 1 => 0xa281015eab828a0405418a04043a8e0a296ac5462810738a2810138ad45020280e2980a20101554145024ea0c5020211548514083aa80a281075501450108a145024e1d47080404e28514053845
  | 5, 0, 2 => 0x1c1451270a6028a2649470510b412b4062810151c2899238a382b7041d4e8a0404e2ae140809c5461440202a3850248d9470a6605aa98682998151c159020eac428a041d4c0a60080aaa06281015
  | 5, 0, 3 => 0x6281014ea38539027147251490228e0a8810751c1510108a6028a0e11470a0e10e28006281074000c501088003030405018a26080a8e0a29c81500281012881418a041d428314042285144c1275
  | 5, 0, 4 => 0x1c298020ea3853002115f8514080a8e0af810152e2810156a8c28a0e1142bd14083a8514083ab53e1450202a3828a3c0540060a080a0e0a29e0751c1440108a6828804055d8314080a8e0a2813a5
  | 5, 0, 5 => 0x621450202b1828a041d63051404228e0a080c5514080a738a6050203114705150e129d0a281075301452104a7428a0211518a0404e2980a201075821450202a39a0a661d4708041ce28514080c05
  | 5, 0, 6 => 0x300c50108a603030405474d140a62cb0a881015302810128b185020e71630a0210e28e0adc1015941450202b2428a04054705104c12a506281015312050202a0c5020249518510083a8e14080c75
  | 5, 0, 7 => 0xe0a289d65301828202a385136049475514080a8314080ab51c16a0202a3a98a0349428a04068a8e0a289d051c141019eb245020271670514080a9806281075
  | 6, 0, 0 => 0x38530040540230a2810751c145020eb1800514080ab51c28101395d9d980a2810161c145020e11800e0a2010153014502029d8705140424263a145020249870514080d76003928a04914705144c092600382a2040547530a281016
  | 6, 0, 1 => 0x11850202714c0514080926301418a04058725140809c61c14402021d870a040491c61cd028a041d87340a280846003828a264940460a2810151d6428a0405801d0a2810151c145136605800e682998151c145580405870514043846
  | 6, 0, 2 => 0x1d4c28a02118705150c08461c1450202d9870a0404e5a61c145010949875b0a2810161c1452d0405870514080da6003828a0e114705144c10761c1451302118018062810151c14502481d8705140520461c1452104058c250a281016
  | 6, 0, 3 => 0x1c1450124118c05140808461c28101087180280a2810150014502029d40230a2810151c1450202b1870a26c01016003828a42094018140809c50038288041d470514080c26301450202718c0514099816301450202ad874d0a281016
  | 6, 0, 4 => 0x1cd028a02498705140998761c145330211870514080b5630d028a04059185140808761c1450203418734140809c61cd05026605872514080a46546028a04058c05140808761c9428a041d87250a2808461c281010e71870514089076
  | 6, 0, 5 => 0x1c1450202e18c05144c101630145020291800e140839c5003850108714000062810141c9428a2609870a260809c61c14502ac058705144c11261c145020371870514b410761c145020e718705140421c61c145020f31800506281015
  | 6, 0, 6 => 0x1c145028605874d0a281076006028a041d40180a280845
  | 7, 0, 0 => 0xe0a281075003828a02114705144c10161c14502029187340a2810161c14502021d870514080846006028a0405400e140809c51c1450202718705140998161c9428a0405870514080926
  | 8, 0, 0 => 0xe0a281015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x57451d3fe867a3f10fc4298ee63fc4231159c4672a2eb8b005e617
  | 0, 1 => 0x458d15fff8002bd78f5ffa19e8fc433119e06783f10cc46fa39e9
  | 0, 2 => 0xfc43fd7f74e5d6ac1bb081dee77acfaf3d5144452a2e8805401100
  | 0, 3 => 0xfffc1115884623fff88a01de077ff473d3fffe7a7f3ebcf7fff19c
  | 0, 4 => 0xa8ba229fffc673f3efcf5401700fffd1d3de867a2b3ebcf545c016
  | 0, 5 => 0x5745dd7fff8053ff9cfe82200880001cc7fffde7bfff4447fff188
  | 0, 6 => 0xcf433d006081840c7031fe71f9cac42311be867a3fffcfed621788
  | 0, 7 => 0xfcfa339be0e787f104447e7199cfffff38a60a186b3e8cf2982861
  | 0, 8 => 0xb802dfff81dc42f30b81de014fbbfeee003180bfff4308000eeb
  | 0, 9 => 0xa802201fff8187fd1ff4aa20888ffff3d1fff818ffff00b7e21788
  | 0, 10 => 0xa002959c4673fd1ff4e7839e1ff5ffd6a0038000003012baeeeb
  | 0, 11 => 0x5451714fcfbf3c017005bf38fce567179c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x66419bff37fcbc04f00788de22f0108001dc8777e66f99003200d
  | 0, 1 => 0xf77fddffff90000420117fcdff2f0108019f16fcbc04f0067f7bff
  | 0, 2 => 0xf013c441100443d9df6687f7bffffffffe1100443e66f997ccdf32
  | 0, 3 => 0xfffc99a0cc8337fff28807f61ff066419bfffffffe66f997ffe5dd
  | 0, 4 => 0xf998a21fff9443e66f997809e00fffc99b9f16fcbe66f997ccc532
  | 0, 5 => 0x6675dffff97743b90ee83320cd0003445ffffffffff2007ffe400
  | 0, 6 => 0xcfef7fe0cc83340420117f7bfdd00000019f16fcbfff2eef809e00
  | 0, 7 => 0xf998a219f16fcbc0420007721ddfffffba0cc83343fb0ff8000000
  | 0, 8 => 0xfec3fffff97fcc1d20687f61ddf99be65e23788bfff2000001aef
  | 0, 9 => 0xc98b665fff9337d9df668000000fffffe5fff908bfff2997809e00
  | 0, 10 => 0xee43ba1100443c04f0067f7bfff11bc45e027800000d117bbfeef
  | 0, 11 => 0x7c49f10ffffffe13104cbe24f887f7bfdd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
  | 4 => 35
  | 5 => 241
  | 6 => 222
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf544f595e6aa03b3b8de306cb8a21bbeb868ae43ae402388a76f3246a7668aefa565ad66a51597d0907a693b7847f44f73d064ef734451907177030d7009ba916a77f63b64f531f9573b56f03f84d67e3ef8c31f3837f0c2370f560c362c67ca2c8404c12ab089042a2475a528ef695525d4a93821581a502082e9201900176718e8e4d60d2c4e7307c48698
  | 5, 0 => 0x386b0515383510e2370fcf94361de61f35c7e0313416fd0b33679f6231e8ee422f0f16492d75a4bc2cfdb5162ba307122b755ee62999589a29128976286182bb27e501d42526fd3b22c74b722202ed85216aae512119b7322117028e20b66b362059eff11ef1044d1e3d2a951e239aaa1d64ec731d6304f51d3a5bfb1d0e2cc71c168bed1be9605719e4467b18bbd66e18a1574216a88b49147a7c8013c2762b138d35411363c57311defc6011a0a4871089ed7a0f6120080f21d0cc0e1f18990d64d7280c3e6a9d0bb2573e0a105bd409e3c14e0984487508e538ab08b46d5108660e81073683db06aa707c050d8bc20251a4720186dbfb003b8c980022abd6
  | 5, 1 => 0x7a17a9e079a7d13778f1195278be59c97894ed8d788d028576e72beb755479d474b91d2271df452970d14beb70c21748709091936fb0ef5f6f4395556f1fd0f96daf28996cbbb0a86c2f9d496912628c6651368a654f8661653667d864954d2763ed056e63c0a01362dc01df620ba6736148ca435f7b6fdc5e59b1f45bbc44195b0c99a15a4b837f595441f557f6541e56d65e575515221154a84f8e543e151252ccda2e529b780d52850f4451ce77955185ea6c4fc0ffad4d8eba3b4bb41e024b7bde8c4985647a477d02e94523687343880eea42fbfb8b42c62a9042abcbe142725e663e2f4fbf3bea28ae3bb0bb333b69e60c3acfc6f338a1b82a387d97e8
  | 5, 2 => 0xc0f96724c0df41dbbf9db6efbd38c873ba35b4e7b862b6a0b832bab1b654997bb4ba3927b42e25c8b2d69e03b2b1d796b225c437b18e0a8ab165b798ae06d456adf895f4ad6c8295ac7694acac377645ac2519aaabd8c58dab7def33a8feed94a71efd5ba6e58fe0a692e9fca6597c81a5542778a506f159a393fbdaa36b5f6aa309c78aa1ce8097a0243eaf9fa271e89ed7959b9d5df0fd9cc899ef9cb9bd109ae988db9aa1fb479900dff598e0db9896b8ee3091245880912274d18caa87f38a7c6c0187d0eee1878d70f08744db8285aa45488577546b84eb410c84abcfb183d294ec8369f977823a8b7881bd91ee7f4ea5b87e4549697e29d1ba7e2207d1
  | 5, 3 => 0xfe5a55e6f93033a8f8978499f89089aef7a72d32f6d69932f5eee4daf544f595f50f73d4f4bc1a41f499ce99f3dfe92ef279b02ff15e3fc4f1258005eec17343ecbf8b7ceb673f1eeaa575dce79dd1e6e5d998fbe5b26741e4dca5e4e46e03c4e4509285e3f32e76e3c1d732e3671b17e335c3d3e24e2a76e0f00082dc89f24ad5d12862d2c9846cd268e29bd1b5c64dcf99b64acd37041accf06f32c98e86a1c9027342c6359066c4a64b39c32b28cbc2cce36ec29f156cc240d00fc1a4a707c14fee51
  | 6, 0 => 0x4c06e7864b6e77bf4b29f2c94b0317474a9ddf6a4a6a4d9649a76712494068f6492d0f8d473ecbde466690fd4637ada745ab9a48449fb97144460e5c4441741444099ede43bc545e437d8b7f42e5c3df421a8dd24149bbcb412fc6e540bda86c40a3b386405e499e3d66d2943b801f05399ca66b3848117737bbfe18362ec9cd3537f89934d6177a3426683c33dc4ed833054d3b327c7d04327939dc31a0703c2f6d269a2e2278742d299f7e2c9b71eb28938e01285a2086256e45e72442a6832100ebab2001ca001da82f8a163e719b124c7d470f85a7b30d14f4620b8b0e640afefb0509457f87083381dd06ebe51104c36f20029e9db001fd7f1b01fcf090
  | 6, 1 => 0x99574d2198cb39c29816f00697d04698974433399734d2d794a4f8339480bef193f13410938a2981928b072691ef972890b5a53b8db2fb438b84ec7a8b7f2d768b14505d88ab148182a134bc81d6f8c0817645f37f346c797e479ea97c198fe07bee04337be157c17bdf91897a1ea62279bff56a7985f713793fb7e777e3282076e61d71761bee36747a5434744bcd4e7445d9ac73ee40d5710d2bc46ed843656e5917de6cb46a0c69393e0e6921a5eb6877815a67f910586711cf2a6685bbcb6651368a6567bf1c653667d8648c8d735f3e9b105a03f5eb595dcf5f56955d3e55b9b0ae54a275ab543bc2c8523d81b051b16e514e47719d4e34f64f4d74c1dd
  | 6, 2 => 0xed28a316ebdda1e5eb4b7578eaadceb4e7146636e708ad03e68852d7e4509285e02f146adff5a6efdff51e1cdcd68a51db02d8fada272c6ada226944d8d4ca31d7f91da1d614e71ed5faf238d51f45a8d0da2292cd133ccacccfdab3cc003137c9c77a93c7d0788ec700fc03c5ba9f02c4fc9f90c208d707c1ca31ebc13e1e8cbfbe005bb849ca94b80761e7b6ac893fb61bbbcbb4e69fc1b3a11441b341e3d2b061d295af7648c1af2a4383aeea3562ae1a988cad8e852dac092051abd57362a9550c6ba8b0223fa717dceaa6821376a66dc3a1a5e25b97a4d17b18a44567b9a3b1d4eba3a83b7da323d1d6a05639b79ed5c8239aa1fb479a727f359a15e7e8
  | 6, 3 => 0xff343c92fe6b3c8cfd3c3506fc32b63ffbdcfa7df9da22edf908b37af8e7cff0f85bbc91f7808877f6b9c127f64c7153f62dadc8f57aa780f3dfe92ef353d5cff34c98b7f2c6939af24fe464f22bfdbbf21735f1f0f73589f09884d1f072c0beefef21a6ee9d9b13ee3f4a8eee30414eedca5036edbeacd8
  | 7, 0 => 0xf5eee4dae8865fd0d3b21256cc9e836fc7ac3e4dc57e2f84c2be4c71c2a4578bb9bca21db479dde18cff9f0a7a5c6096782e51cd755479d46888f6dc653667d8433ec29130ead9672f8f293226460bbe1c168bed1acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x405100000060288000068814400000080e2020000c0710100041100800008018a400003040e202001a2201000000000000a906288260081420c5300a018a0518010500314c00008489840400244c42028420062980000c4008808006200c40400314c4202002106290050508314c002c8018a6014831402300a418a0318000101310808000000000216420c530080a1062980500c5018c02806881460101400c5300
  | 1 => 0x2203101000d0018808006080440400304062020000403101000410388080080908400003140a2000018a07101000c0008808006000c40400314412000018a4090000041028800004081440000000021020010a421000001001880800689084000024041200001a02090100000038408002088040400344022020012201101000d1008800000100c40000204802000000000000000c1300808006880c4040000002100
  | 2 => 0x4008000000214400000008220400000c510200000608810000030040800000142000000084100000000308000000204400000018a2000000040100000220310000000130408008010a40000104c4202000820110100041018808006280440000314062000018a01101000c501880800208044000020402200000820310000081018800002801c4040000040102002026290000000018408000018820400048c5200
  | 3 => 0x41100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2a5098524148901e3868b1814205101c58a08244070c142010608080
  | 4, 1 => 0x10285
  | 5, 0 => 0x4698b054a9110516411a220590a0347cf1c3a6cc963a70d9a3260b96
  | 5, 1 => 0xab968518b02ab5694b2a0a1858b2c5829746a538550153a12c9ce8b
  | 5, 2 => 0xa642ba34e54a61614ca93ae430b60e1b8c6cd45b4667593160bc62a
  | 5, 3 => 0x7c6cb38167929676ecb235a802990af5e262c151b90a2dd854499c2d
  | 5, 4 => 0x86590a74e9938b3280e858440b20447029b3a386960a5a08580145bf
  | 5, 5 => 0x16145a02c9028b9b315cb942c2b93e78585161828693223c68a582c4
  | 5, 6 => 0x2eb1341a2ee0429a7e61e58997ac4ca6840485a6cc0a9279f9c7a042
  | 5, 7 => 0x2b0a2cd1b825a09d0a3183b5e8e9d2
  | 6, 0 => 0x6164b304162bc2b2aabaa468ed424766c052c16ba0aeaaac1ad542d4
  | 6, 1 => 0xb751855855eac4b616220ae59059615a1590a818578556d16b2c2155
  | 6, 2 => 0x8259842470aea0b4158590aa90572d551a3ae802aab85a0a0ae8eb23
  | 6, 3 => 0x610af30858215fb95c296bd6552aaeaaac42c16caab17ac858361559
  | 6, 4 => 0xba82c166180b300a811d7415f05bbf5eac20b75057c10905954802d7
  | 6, 5 => 0xa9670304166bc2468d555b3791aab96555c0aaaaa0b7662202d6d842
  | 6, 6 => 0x2cd4bf5acaab882bc1610a160610aedf0b04285b576b052c5aada
  | 7, 0 => 0x591a32c8cb232c591a34658b2346591a3468cb16
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 125 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 125 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 100 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 100 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 6, 14)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 4), (1, 9), (3, 11), (3, 35), (5, 4), (6, 4), (20, 4), (5, 13), (6, 14), (6, 38), (7, 15), (7, 39), (8, 9), (8, 12), (10, 11), (10, 14), (28, 12), (29, 13), (30, 14), (31, 15), (17, 25), (17, 49), (19, 27), (19, 51), (24, 25), (29, 25), (26, 27), (31, 27), (32, 36), (33, 35), (33, 41), (33, 49), (34, 35), (34, 38), (37, 36), (52, 36), (37, 39), (37, 45), (54, 38), (55, 39), (40, 41), (40, 44), (42, 43), (42, 46), (60, 44), (61, 45), (62, 46), (63, 47), (48, 49), (53, 49), (50, 51), (55, 51), (56, 57), (61, 57), (58, 59), (63, 59)]
def r1sG : List Nat := [0, 1, 3, 3, 5, 6, 20, 5, 6, 6, 7, 7, 8, 8, 10, 10, 28, 29, 30, 31, 17, 17, 19, 19, 24, 29, 26, 31, 32, 33, 33, 33, 34, 34, 37, 52, 37, 37, 54, 55, 40, 40, 42, 42, 60, 61, 62, 63, 48, 53, 50, 55, 56, 61, 58, 63]
def r2sG : List Nat := [4, 9, 11, 35, 4, 4, 4, 13, 14, 38, 15, 39, 9, 12, 11, 14, 12, 13, 14, 15, 25, 49, 27, 51, 25, 25, 27, 27, 36, 35, 41, 49, 35, 38, 36, 36, 39, 45, 38, 39, 41, 44, 43, 46, 44, 45, 46, 47, 49, 49, 51, 51, 57, 57, 59, 59]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [69540872717316]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 12
  | 5 => 84
  | 6 => 453
  | 7 => 744
  | 8 => 208
  | 9 => 17
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe4cb6617cc041c37b52977529d71ec62995d638b7f9c3d7d78f63bdd721287e069f4e5c225aabb3e2465e88e012b302f
  | 5, 0 => 0xbe040037bbbf44a1b7473b72b3f7471ab21d5e52af145096abe45bf8a09ab7fda08a055ba055ea52a012fa7b9b75e9389a781d938b76c7788b14e6568ab1026c83e2e73f83ac7d787eb96e1c7d4dae2c7c65583a7b5365da7afc309277c0c6b5735c7a4572f2dc6c71c9cb57707d696d6e4c581167dd148361cbf6d960b2498859df37c558c5de7d54b155a652caa0be52aa8cb646932129446309c8440b2b6c424fc0754205ad64407fb0c43dcc8c993d68a8af3a3fd4eb35fb82df35bdb363344a2df830cbb16230bc812b27818dc720fd6eba20998ad0204b5eab15a5054613ee849911fc189f119834b50e4c040709416c4b08db64d0048f952f038a5073
  | 5, 1 => 0xfe77208ff9da0eb5f76b0a0ef4372a75ee83ca36ecfb365aebbc17cbe9632c8be76525c8e5a66868e1fe4cfadfb9daa9de61ae49d4c1ace4d4ab8b88d33a104ccfd0c6f3cbe36e75c34c8fc7c29dfd98
  | 6, 0 => 0x27b2abce255c6f8e24d363b3249b79c9237a0cbb236a3c0b23186c7022faef6f22ed29aa228932ab2204b35e1f8141441f232a691ed281c61de8e6291db3f7ea1d1fe8f41ce15ce41c0f641d1b8ba79e1b60e7e51afb64101a077bf219aab321197b7b61192f56ff191e4d7b17c3d77e176776c3160346691584ebcf15458b5f12a3765611f3b8e9118b35df10d2055910a53065104e48c51044a7ce0f86f3620eeff9c10ebdbf120e9d35570d20fe830cf0b81f0cef4d650bccdd8b0b0f7c040a532bb409efab1a09cf58990991fd5d08e8af630879463f073c0d490434fb0b0420223903e8417903e70cf503144566020c753601e713440188a93701606d71
  | 6, 1 => 0x45187c3644e971ed447eb346446a18c04459c9ea435428c14320676c42e6290c42dca33342d9c05342a5c75141bd46f6417a81cf400292d73fbf8a8c3f6f8efb3f4065903ed70c713c2882643ad916173acc60b438fe3ad038a1a047385f4f113832c5ba381ac1093800e58537b94a55375440eb3744e5e936cd2f02365022ad3645093a35c101a6359c1fc934f6604934ed624533b796cd338410813382f1cf32a3367d3284005e322dcd3531ad60fd30d6e84d2fcde5bd2f255d832ef458bf2ee471112e5295f42e46ce872d22774e2d0454122ca7cc942c6fe6122c57b6a92b2b37862aa5d5152a428f6529c88c422916cef028c277d0280d73e127cd2690
  | 6, 2 => 0x6d71506d6ce8a1bf6a6842b16a0153b26a010c0e696fb4f468b35b72680d675f680d09eb67aa371367536ca36653a89c66427f5765dd049764e9423c6493b3bf63711648623e274b61d3c4c661120e6a60e97cff60c0c6126076699e602bb2d35fca00f05fc62c505e8ea6865e4de1e55e0050ce5b3dd7375ad097475a3605d159df37c557c70ba957b0af525788842f57825c0f5703edd056c9db5355cc0fae55853e245506dcd054b154c553a2bb5b52378dbf51e4f58a4fbf16f84f3869254e1e050d4d97b7d34d65a43b4bca47d24b6cb8244acaefcf4a930f0f4a4d555949eef8634931c4c84896fefc47ec95a347a7018746c9f82c4668d871459a6438
  | 6, 3 => 0x90235712901b161f8f8e17c68f8bdc5a8f75925e8edb6feb8e8025c78e54373c8e1473e18dbcc5588d9486138d2fe40c8ce1a1a98cac943f8b7f85088b506d208b392fdd8b24b90e8b047cde8af19cfc8a2f624d88db22a288931dff886ab7fd87c6006687376090871a9ad5864ed45e8505e92a84d446c18485fe9883eb9e49831e5a5a8305193682d5423a823172d8802f23a57fda4eaa7faacd9e7f5d02fb7ea081e27e79ce057caf1f007a65c0617a6264637989803878ea91157705b361761ae3327469704074297a2b7407266f73a974f97397e2387352af7c734ae4ca729b2d8d72444b3971ad192070c44dfb6f70fd356e92794f6e4c72a76e43e681
  | 6, 4 => 0xb366e795b34136d2b33424e5b298642bb242d147b1497049b06e2521afdeb335afc5c62fae86a923ae7786aeadac5fe2ad05d2f0acfda0a8acf41acfacbd3eedac59af4caa377a4aa9d70228a8ee840da8b3ae99a84f2875a7dc414da776b124a683fe8fa557c3b6a4b71ea6a4b2004da447572ca31fed0da2ff1743a2b917e3a276c6ada2185d21a17b64dda0fa5a839f4573449f33bf719ee7c5879e312cfa9d9b881d9cdd57e49cbaae199b9687a79b83ef409a4f302199ecf77c998fee67986a0d90984889ee9806ef0497c16bca9739eeea96bffbbe95c5217f95ab193295a38033956941d3947f766c947b8c7a932561fa92ab72e790f66891907f395c
  | 6, 5 => 0xdc5160d5db7868cbda720627da52a124da468c3cd9bf04ecd9b8d1f2d8e1d1abd8a9f0ebd7a5cf5ad60e243cd575cad8d528edf4d44f51d8d41883aad35d9348d2e4d114d2d7a9c5d2585466d2412940d1af4a74d07f538ed077db46d0654d0acf352e64ced9b0dbcdd66c68cdb5173bcd708933cc84396acc2d919ecc1d8c30cb514b09cad5eaa9ca706426c9b1f6f1c99ff622c96b7a33c6408c63c5554ed3c52b2386c42f56ebc3a85e1ec3248b03c2acfe0dc19ffbcbc054f518bfe3874abfb9dd08bf955eabbf666da2beff5754bdb5b3e4bd4fe512bb6eab66ba64caafba19c079b9cb12aab8357ca9b65336e4b5ef52fab5cfef88b5082c58b406666e
  | 6, 6 => 0xfda3b290fd599f7ffca273dafbb62bd4fb3378dbfb0de02dfa328dbbf9973a58f98d09faf9207eb4f914bcf6f7f2af18f7d43cf4f7b8c6b5f7b5ea12f75a5d29f721bf03f6f91945f6cbfe8df5aeb4b4f593c706f5091498f4f0477ff2aa959bf28f4d92f1dd7802f0f66ff4f01685bbef294550ef012ca2eee02c1fee4caed1edac0d98ed283a7decec7634ecad774dec1fa37deb1ab12fea99dd29ea073ad1e9fc37f0e9bd8c82e7772d12e6fbbac5e5a87ac1e547724be51c8c33e4d97833e4b87e67e4ae2957e3a0f7d4e38a359fe24941ade23255e6e1d241a2e135a17fe034fb66e00e57a3dfb4cb4cdf530dcbde53accfde1e9e0bdcb9649cdc67067b
  | 6, 7 => 0xffd50802ff7b3ceffed99bbbfe96ee08fdaefc54
  | 7, 0 => 0x18b4e504185ae160181b6ec8170706f516ed244d1620269715ed37741586e4e0156abd5e1525de691357233a131968a61204e72a11bea5791168de381159d12b10f31c5810e6cb4f10bb35d610ab151e10200e990eeac9300ee047db0d1a20270cb7cb8a0c73f20d0c2d1daa0c24d1e40bbc79f50b56d81a0af31bda09fb999509bca5c50991fd5d097f4255095cee99095537f909313f1d091eb3770895d51908359101082a1dbb07e60fd707c6446507a1618d079a136306b6b9590683e8ed05ab6a770583d111052b654504e592ac04d064d10418f59203f53a5403e8417903a7a7ad039252a802a2564e0229742c019b811a015f401000eb43470039e2be
  | 7, 1 => 0x2d7eac952cd9d1a82cc6f9c52ca651be2c24e4eb2bf2514b2be0b6e52b411ce62ad2a9b42a4e745f2a19c0be29e3585e29d53e9629c950112994c5902961a883290de78028e4fcec28e07b2128827cdd287b2a24273178d02726dd4726e2372a2663c3e1264c30bb2613f5a225fd7cc625c5d193255eaa502554a61f24cb5a8824394cfe2431381523c4c63823aa1339233bab0922f43aa022efd3cc21e86b0521d283612195a69b215f5027215e08fa20d54d32204765261fb8b0581f0fd3db1ef8920b1e2c2e761de8e6291dbedfe91d0c61251cc648b21cab58431c8242da1c6ef0421b23c71b1a939d131a76b50e1a28899f19e6935f196c97d419132ffb
  | 7, 2 => 0x443b9bc6442c391943e3fd0e4302280c42bd3b9a42a5c7fd42a5c751426dd934423f8f0e4226eed841e6977c40f0d3c740e06b1a40d7019140a486c73fbcee743f96f1e83ee60e733e7f362e3e4480d63e118bac3e066e433dbc044b3d7b3eea3d4fed473c1c51473bcdabd33bc75aa43b9dcfd13b53bcc03a46f6ad3a39bf7f3a2919be3a1ee79f38f267cf3861526237f61c1837c41bdf37655348371a9bf536c90eb036727dff362670f8362303d435f43c8c35e7bfcb345c48993454e35b344dc7833426fff133f8b6f933e033d9339a4d6d338de44732dfb21b30e763cc30da716d302c87ea2f6289282f3f93992ee471112ea15e5e2e65c3952e1d6846
  | 7, 3 => 0x5a55be6c5a46de9b59e37c01599470e759851f1559166efa58acce975874c9ef5813abce56c321db56a1401856590b9555eaa36555a3223c550f9dbf54d6592e547d8254545e03ba535d66b752dfc42351ccfdab51c4dc1351a2922d50fc017750f7724e50f4e59f50cafb80503e3f225021bbfa5013ea854f0a1a614d7c1ea04ca53e9f4bf1bf454b6bf52e4a632e214a08d0f849ee266749c53bd349b921ee4904ab3748c04c384887d501483280b847c0936847a969a647a0981e479899714710109f46ba4825469f387346427c0b4623f11045e42abb45d1eda145b5059c459ded53458c1b08457ce1024534ccc34517335244e903af445b72e6443c3cc7
  | 7, 4 => 0x6fc2e2136fa8694e6f847fa16eb17b956eae97dc6e6dbd796dc8efdd6d72199c6d22410c6cf613a06cbc204a6c873f416c4819aa6c40ebc86bbb187e6b79b4256af2f3f26ad963c86a7eb61e69b46fdc6940c0986936857068fd3ef16897a6ed688e3dd56769aa1e6684cbfb667cc29c6660800b661766a5650c780064a3f107644d1520642cc93863b72ebb639d7a8163965c286376351f633e4e9d632d205c632c34926216a7f36205d88361e2833e6178d6cc6161546260d35735603482b5602bb2d35fd641765faa2c4f5f6459b65f3adfb35f1e84675f07bf1b5ec1425d5e8bce515dc250ec5d97f1e35b6f09f15b1a06355ad097475ab8a9c85a742b7f
  | 7, 5 => 0x8363c3f6833c7e9483079e2782c0ac9d82423e5e8232e6648201726981975c2381947e7e80e6ef0a80e36afa80d3e7548074ee737fefa5537fb5b07b7f5d02fb7f3d56057f2619507eb814087e7c2fb57e6041857e2e4f667e1e14b17d6e9ad67cb6e8067c68dd4f7b8055d47b6815b37b11ecbf7aa0aa587a5036637a464d2f7a451b0379b4919779893ff47920251f78ba6f2e77cfa30e77300fd3769bbd88768b69a9760329bf76010ff0758859847541b855750a937674fb6bb774f44fdf74f244e374f0902f74730a6573c0e22273722950725fc3a57200f1ea71f898b371f599e571ebea7c71c442e271a728ff717d774a710533a270f7e4036fd59d1b
  | 7, 6 => 0x9c26f80f9c029e899bea9eb89bda45ea9bc967059b6f9ad19b6c59759b27740c9a8cdd559a43ff86997e3ccf991212bb990ffb6b98a38a68980f33cf97b7e58a97b237599747c874971329b996ed6b4b96de716196b804b3969c8921964c72dd96305e1095dd264195c7433b95aabc2195a6933f9594c00d94feee7c94f0f1fb94c3f89493e8999893e29c4493d1e25692fc748892a481c99291bd319228b90e919ed0999180cfe5916216578e6b60fe8e50c49a8e1bf7958c7cbb378c127d8a8bc200e88ba351498b55b5f88b047cde8a17a3cf898b3e2989274b778820d24187d82b8587d4677187b698fb8626c9b885940efa8521cc8f84d2c175838cae8a
  | 7, 7 => 0xb05b9922afe9653dafa392a4af552038af427483af007b4baee9412baedbeef0aed670efae7415a5ae45eeb5ae170e0fadb6c9f7ad433354ad0806d3acbd3eedac8550d0ac2a5629ac203c81ac0521e3abfb2cebab7b52adab738d99ab6b6daeab4606c5aaf7e2b6aab5349caa4ba25eaa25f412a8ca0453a8255610a7ed6f8ea7070867a63e017fa5eabc38a5a410efa59a240ca4d35194a4c79082a45e75ada3fac521a39c9fa5a307e057a2f0f10ca2d4e431a2be1ea8a26ac316a219d787a18ed7a9a09e7462a050ed2f9f7bf9f09f7501c19f67cab99ee7c5879eab00239e58602e9e3bb3879daa7bcd9d1c0c8f9d00b6569cf4c6399cb659e29c639578
  | 7, 8 => 0xc758fffbc6901734c66f5291c6607e11c643fae9c6303997c62abf24c55fe387c53eb494c53b428bc5317dd1c4337fcdc405f0aac3a85e1ec39e5d8fc368bb42c3248b03c2daf057c22b236ac1fd94bec1c5ae3cc16eae9ec10593c9bfb9dd08bf653cc4bf52f044beedd0cabeab9042be63b288bcfe4169bcf80b4bbc9a9f23bc7ca571bc6f13e9bb61a7a0baecd58bbae2731cba2fc850ba1f35a0b9dd9279b9c6ad7bb9a5abf7b9947db6b8d85c30b798439ab77e2effb60a28a2b5ffd712b5b930d7b47aa5bdb3a7d289b3686ebfb35f22cfb345a3a5b275b11eb26acb3eb1b80fbab1a60c98b14516fdb129e2dcb0ff93c3b0954aceb08e6291b0772fee
  | 7, 9 => 0xd95bb36bd8d386a4d8c624d8d83bf136d8326b5dd823951fd7fb9027d7c3df84d7899138d75e8d0fd6d397e6d5fede1cd5a576d8d57fac65d57f7a4cd51552b6d4887a32d42cd49bd3cbe778d3a2fce4d39eec29d39a4900d2ffe58bd2f50777d2b09aded24558f5d1a93217d1566dadd10d190dd02ede41d01beef1cfb6afd6cf8f87a9cf65523ecef74cf6cee52cedcebb68a3cdf76871cdd100f8cdb5173bcd56adafcce560cacc70810acc5b0663cc4309eccb957383cb7d8f0bcb7c3922cafc3a61caefaad7caca598ccabe2c2bca546425ca3d6bbfc928a34fc91ed64fc8da031cc8ac3fffc7f8fea7c7ef4cbdc7d9c888c7c4d11cc76c6475c75c52b8
  | 7, 10 => 0xf187f824f121d3f0f0f73096f0799319f04df3e5efa703a7ef85ff8eef57b8faeeea3911ee35adf1ee1f42e4ecd82439ecc388c2ec6e369fec41d777ebaed3bfeb8e72e5eb7e1f2aeb5bbcf8eb21d7d8eb1f2649eaf82623ea5edef2e9a37503e95e0bc3e93d90ece8f88385e8cf8ba4e873565de818f2fae817d8d4e77177a8e6e489dbe62b425de626c786e5968180e56e18dee504fe09e502a835e4b821f4e4966ad9e37f5dabe364a704e341463fe2cbffe1e2b13be7e0e68156e0b33524e0addcd6df138139df0bc77bdee561b0de694b7fddebd2b7dde5ce07dc67067bdc496d0adc018a2adb94eee6db27b5cbdad5335fda2eb777da24c52bd9b89b17
  | 7, 11 => 0xffff0634ffbe0adbff945926ff56d438ff486099ff0a3806fee14d72fedd3cb7fe9be3d6fe745987fdf6a660fdaefc54fd3ce5b2fc021a49fbec75b6fb88fb78fb5f8379fb26bad0fb10699bfacfb439fa4e962dfa359d84f914bcf6f8ec2452f7c52febf7c43d1bf6f03851f67021e0f63f4529f629f526f51fc91af3b02e20f390d9c5f37209e4f2afb1f4f29802e9f23929bff1de31ecf1d06b38f1ce1097
  | 8, 0 => 0x47c0936845d1eda144aae862436cd6394307780a41e4c453417604ab412582f0409e34a43fd242ec3f643da43d7b1e3a3d4337b83ce83b323c8ae61d3c79d3023c5cd0913aefec363a2919be37a8b67b36fa74a835a8333934d1c21a34bd92e33354954530c2219f30452eee2ee5f83b2c9d909e2afc5b692ad2a9b42a339e2929e93d1726c74c0625956519216845b41d291e511d0c61251c1a73291ae554351a28899f18b98c20189246be181674c7180f157b1780280516ed244d147be17a140ddc3212b5374511c9fc59109989db0ff672820c5bdf350bf185b20bedd9ed0a5133e10a4a180909c8d28f0907828d06d33f7402c7e1c60211e87401dd076b
  | 8, 1 => 0x90dec3a290c13cd38f95124e8ed4acb68c27a78487abe5728726336286ac8c4884fccbd184d2c17584135e9583b31a7d820172698128f3f380b18522804dee4d7c3a52057b7c8fb07ac3e1087ac297f57a5ac63378ba6f2e76b73a47764d3db573be14ec73a4843a72675a3b71bccea5700149d46f7a8d556f0e63416cb455396bf5ec266afb3f026ad5427668f8c50e6855adb567af13ba679b211f670bfc6164bb1a68644d152063716914630363cc6013f4555f9333e95bf8a09c5b8a9b545a910ab558bcfd2356713ef953b97ab252652dd551646639509cfade50429db54f85907a4f1c75a54ed13bb34e2e245a4d26bb934cd3f7294a258bc548be36e9
  | 8, 2 => 0xeb406b8feacf38b1ea36d74aea2c2158e9f6ba3be7baf5ffe6c3db03e62388c3e620c3aae27df1c3e2182b15dfb8f64bdf1b03fddcf66048db27b5cbdae1e332da3ecbd9d7fb8f7bd7c3a15ed7a6873cd749a837d6494dafd6363344d5be2d13d4034cd6cedaf033c8357a45c6579413c5825014c2d474bfc21cc1efc18ac36bc11b76cfbe3ac516bd880469bb32f41dbab4727abaa031c9ba322c81b9a45e1db98f1528b96ac126b5f481dbb4659c05ae9fb3e9ad7136f2aa7ba693a8fc3611a8aceb64a6bea662a1c9ba37a0c6aa12a08ce91fa048e404a039bc459deb9d439b0132a198fd6fd797b3be83977f3c5695cb9afe94ea215093a06ffc92e1305c
  | 8, 3 => 0xff0a3806fee14d72fe3e3619fb6d2ecffaa3a2ccfa359d84f9f9b931f8ec2452f7a272fef75ba0adf3181916f06fce5ff029aa86eda087bded6973f8ece124dd
  | 9, 0 => 0xee12c54de5f2c308d43a869fc43bc065c02871debc1d1430b03b1c5f9437159c9393fe438ff96af68f8b65ae3e51fe3b3d084ce7358f846f242a74e0196926bf167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2200ff00eeffffffccff00ff00fafafafafafafafaf0f0e0e0f0f0e0e0ffffffddff00ff11ffff0000ffff0000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
  | 0, 1 => 0x505151505051515f0f00000f0f00000ffffeeeeffffeeeefafafac8fa00fa000f0f0f0f0f0f0f0ffafaeac8fa00ea00fafaeaeafafaeaea0000003300ff00ff
  | 0, 2 => 0x5555555555555555ffffffffff05ff05ffcdffcdffcdffcdaaaaaaaaaaffaaeeffffccccffffccccf0f00033f0ff00ffffff0f0fffff0f0ff0f0c0c0f0f0c0c0
  | 0, 3 => 0xf5f50505f5f50505ffffffeeffaaffaaaaaaaa88aa00aa000000ffff0000ffffffff0000ff000000ffcfffccff00ff00cfcfcccccfcfcccc0000333300003333
  | 0, 4 => 0xffffcfcfffffcfcff0f0c3c3f0f0c3c3f0f00f0ff0f00f0fcccccccccccccccc00000000ffffffffffffffeeffffffeeffffffff00000000ff00ff00ff00ff00
  | 0, 5 => 0xf0f00000f0f0ffeeffccff00ff00eeeecccceeeecccc5a5a5a5a5a5a5a5aff00ff11ff00ff110000303000003030ffffffddff00ff00ffffcccc00000000
  | 0, 6 => 0xfafafafa00000000a0a0a0a0a0a0a0a0ff05ff05ff05ff05aaaaaaa8aaa0aaa00a0a5a5a0a0a5a5affffdddd00001111a5a5a5a5a5a5a5a5aaaa9999aaaa9999
  | 0, 7 => 0xf5f5a5a5f5f5a5a5ffffffff050505050000111100001111fafa0000fafa00000000000000ff00ccfffffffcfff0fff0f0f0f0c0f000f000ffffffccfff0ffc0
  | 0, 8 => 0x5555444455554444a0a05050a0a05050cdcdcdcdcdcdcdcd0011003300ff00ffaaaa5555aaaa5555ffffececffffececfafafaeafaaafaaaffff0505ffff0505
  | 0, 9 => 0xfffffcfcfffffcfc0f0fafaf0f0fafaf0505050505050505ffffff00fff0ff000f0f05050f0f0505f0f0d0d0f0f0d0d0cccccccccfcfcfcfffffffff00002222
  | 0, 10 => 0xf0f0f2f2f0f0f2f2ffff5555ffff5555fafaaaaafafaaaaacccccdcdcccccdcdffffcccc555544440000323200003232afafafafafafafaf0a0a0a0a0a0a0a0a
  | 0, 11 => 0xf0f00000f0fffff0a0affff0a0affffffff55550000ffff0000fafa0000ffff0000ffff0f0fffff3030ffff3030ffffffff00003333ffffcdcdffffcdcd
  | 0, 12 => 0xaaaafafaaaaafafa0000aaaa0000aaaaf0f05050f0f05050ececccccececcccc0f0f5f5f0f0f5f5faaaa8888aaaa8888fafac8c8fafac8c8fffffffff0f00000
  | 0, 13 => 0x5f5f0f0f5f5f0f0ffefeccccfefeccccfff5ff00fff5ff00ffffaaaaffffaaaaaaaaa0a0aaaaa0a00000fafa0000fafafffffffff5f5000000000000fafafafa
  | 0, 14 => 0xffffccccf0f0c0c0ffff0000f0f000005f5f5f5f5f5f5f5f5f5f50505f5f50500505ffff0505fffff5f5f0f0f5f5f0f0aaaa0000aaaa0000ffffffff00003030
  | 0, 15 => 0xfffff0f0fffff0f0f5f50000f5f50000ff50ff00ff50ff000000ffff0000f0f0ffff2222ffff2222a0a0afafa0a0afafffffffccffffff00fffffcfc00000000
  | 1, 0 => 0xffff5050ffff50500000030300000303ff00ff05ff00ff05f5f5f5f5f5f5f5f55555505055555050000000000f0fffff3030333330303333ffffccccfcfccccc
  | 1, 1 => 0xff00ff00ff05ff05ffffffffffff0000eeeecccc00000000f0f0a0a0f0f0a0a00a0a0f0f0a0a0f0ff0f0f0f0f0f00000000000000f0f0f0fffffff00ff55ff00
  | 1, 2 => 0xffff0000ffff0505ddddddddddddccccffffffff00000303f5f55555f5f55555cfcfcccc0000000000000000aaaaffff0000ffff0f0ffffffffffafa00000000
  | 1, 3 => 0xffffeeee0000000003033333030333330000eeee0000eeee505050505050505000000000ffffeeee00000000ffffccccffffffff50500000fffffffff0f0f0f0
  | 1, 4 => 0xffffdddd00000000ffffcccccfcfcccc05055555050555550f0f00000f0f000022223333222233330f0f0c0c0f0f0c0cfdfdccccfdfdcccc0000555500005555
  | 1, 5 => 0xffffccccffffcfcfffa0ff00ffa0ff00fffffafafffffafa1111333311113333fcfcccccfcfcccccffff1111ffff1111fff0ff00fff0ff00ff55ff00ff55ff00
  | 1, 6 => 0xf0f0fafaf0f0fafacccccccccdcdcdcd0000ffff0000fafaffffffff555555555555555555550000cececccccececcccffff0303ffff0303cccccccccccccfcf
  | 1, 7 => 0xddddccccddddccccffffffff000005050000fcfc0000fcfcffff000055550000ff55ff55ff55ff00ffffccccddddcccc555500005555000000000000fffffafa
  | 1, 8 => 0xffffa0a0ffffa0a0ffffcfcf0000000000003333000030300a0a00000a0a0000dcdcccccdcdccccc0000222200002222ffffcccceeeecccc00000000fffffcfc
  | 1, 9 => 0xffffffff0f0f0f0fffffffffaaaaaaaaefefccccefefccccffffffff00001111f5f5d5d5f5f5d5d5ffffafafffffafafffffffffa0a00000ffffddddffffdddd
  | 1, 10 => 0x5050000050500000fffffffffafaaaaa000000000000fffffffffffffafafafafffffffffafaf0f0ffffffffffffccccfffffffffffffcfcfffffffffffff0f0
  | 1, 11 => 0x505000005050fefeeeeefefeeeee0000000055555555ffff00000f0f0000000000000000f0f0ffffffffffffeeeefefefcfcfefefcfcaaaaaaaaa0a0a0a0
  | 1, 12 => 0xffffffffffffaaaaafaf0f0fafaf0f0ff0f0f0f0f0f0a0a00000000005050505ffffaaaaf0f0a0a05555555550505050ffffffffafafafafafaf0000afaf0000
  | 1, 13 => 0xf0f0f0f0a0a0a0a00000000000055550000a0a00000a0a0ffffffffa0a0a0a0aaaaa8a8aaaaa8a8fafaf0f0fafaf0f0ffffffff505050500f0f0a0a0f0f0a0a
  | 1, 14 => 0xaaaaaaaaaaaa0000ffffffffffff0f0faaaaaaaa0a0a0a0a000000005050505000005f5f00005f5fffffffffaaaa0000ffffffff0000f0f0f0f0f0f050505050
  | 1, 15 => 0xafafaaaaafafaaaafffffffffffffafaffffaaaaffffa0a0fafaf8f8fafaf8f8aaaa0a0aaaaa0a0afffffefefffffefefffff0f0ffffa0a0f0f0f0f0a0a0a0a0
  | 2, 0 => 0xa0a00000a0a00000ffffffff0a0a0a0a05050f0f05050f0ffafafafafafaf0f0fafafafafafaaaaaffffffffffffa0a00000000000000f0ffffffffff0f0a0a0
  | 2, 1 => 0xffff0000aaaa0000aaaaaaaaafafafafaaaaafafaaaaafaf00000505000005050000ffff0000aaaaffffffff0f0f00000f0f0f0f0f0f0000f0f0f5f5f0f0f5f5
  | 2, 2 => 0xffffffff0000aaaaffffffff00005555ffffffff00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1004280840980424004030442000403008020f4030340a0e4068081801403008120b4010241401401024020840100400074030080a0440180802004
  | 5, 0, 0 => 0x14008400905a8184e0200801442021009800a2012890002350304c000b0e2818261b0002d444060100400a21098803e0050f04c04010ea84c02000e0214261b0080010a00030081201401068320005a81804000586140c13008382ea160105402005
  | 5, 0, 1 => 0x10808402418a8a004200083d41a28100141ca0d01004000851080840011828182601000bd4042e1680016a2109808402c50300802040028181a0202805450021580400a0606804001c50303436010028180401000a9426020002c10a290980802175
  | 5, 0, 2 => 0x1084c042018a8e00c0200801404201b89062a0601040000b50304c04051b28840435120c540c130880400a2110094481750304c04011a281804010b861442021009066a2808880200050100420000428c804200080140c0d0100016a2110090581c5
  | 5, 0, 3 => 0x10900402418a88404201f89140c0d0083800a3e01080483150300802001ea81826020b82d442201e09058a0200800103b51088048310e28e826021c801426020085c10a0613808000b50304c1c0005a84c020e0002140c130085c38a060986c02175
  | 5, 0, 4 => 0x10004484311a818260507001442201e09062a0601024020050300802100ba81826110002d40c0d010043aa28010800a04501080483111a808022d00111442201210c16a130103002005030080a100028181a020085d40c420100400a060980882015
  | 5, 0, 5 => 0x3008021723a80802000c021442201210c8ca21010808a315
  | 6, 0, 0 => 0x1f0800224000718421110064000b6108804851280718421308880000b61093c04200805d84202100902e4e6108084024189358424c01090000b61080840240012d84202100048a0061084c04202505d87c02100902e0b6108800249000718262810004002f610808401705861890021000400186
  | 6, 0, 1 => 0x180401080014425c10004481761096c4001248018425a1000400186108084005228d98b21301080000b61096004200080180435008900023610958400507091842021015c001861095840550089184240100902e0b61080840012a00184253010800217610880022512001842021000400526
  | 6, 0, 2 => 0x68a004200002d842351e00448006108800224339998421301080ca1760108002170c08d8420210190000b6000840420120b1442131005c161c61080840051218d83c0609808020061083404203102d8420210184021763000840240b82d8400e12000be2361084cbc20008018ba0210090000b6
  | 6, 0, 3 => 0x1084c04201b135842021a8048a0060980840051b08d8426c100044843610958403c008918261110004002360980840370002d842130888000506108800a0e121ad804201b8906c4d61088048001b1a980c130100400176108086a241b1358d2021000448176010800224001a184213010800a046
  | 6, 0, 4 => 0x1080840721205d87c0210090000b61400840010b86184202101b8000b6100146e3c120d98d820121c416236010805a000588d84213100006c2f63800840010006180420028906c6860304cd802008018420210090de17610880dc3c0085d804201b8048a00610808da011205d87c401000448006
  | 6, 0, 5 => 0x301d840011205d82620028dc1c0060304c0401000758420210090003161088002240b9a98420210090004e63c04c04200002d826200085c38236109dc04200002d84276100902e0b61084c40051e0d98420210090ea4d6108084024001d180006098041c0051084c04202500184220028906c736
  | 6, 0, 6 => 0x1084c40010b8bd8b2021000016186108800a3c121d5842201e0902e0b6109fc407e1205d842023e804481761400840100002d8424010090000b610880ca240b871842111000016186108804800059f182628010800a3661084cf620008018420210090007a63c818260200801826280888002006
  | 6, 0, 7 => 0x1088002240010d8427610004920061080840841220d8000609808021751088048362687184202101142e0b60304c04010002d82620070001623601080480005a098420210001020b63000840240002d842803b080021761001448360e08d8420210014482c6100dc480005871842200283800186
  | 6, 0, 8 => 0x10a0004200002d84202100902e8b60108114240022584288010044817610a1c0420420918422012000961c610880024500071842021004000866109704005120d9842024280448006108444001168018260210004006860108048512808d8421301080ca006098a040010b8718426c100f0480b6
  | 6, 0, 9 => 0x840420120c547c02100906c4d6108091e011200191c7610090000b60980840170588d84220008382e186138a004200002d8262810038000b61f0807801120018420210090006f6100f002240b88d8042016a34000b62008002240008d842021007c48006108084005308d98422002a3048716
  | 6, 0, 10 => 0x10880ca240007192a1301080020061090040241b13584220370147836601080aa240588d8421308880003661084c4005070d98422000890006a61080840941202d842021a804481760108032930002d80420008902e9261f008400122801842201200016916108084005460919200210090000b6
  | 6, 0, 11 => 0x140084001000f584220028906c6a6098a004200b82d80021100044843509808400005a698420210004c43d61080840010c85d932021000448176109004001228018420210014ca2464c008408a1205d842971000448006108801c240b97d8427b10004001861080840014b05d840011200038686
  | 6, 0, 12 => 0x10900408412001842582008002006100902e0b0e08d8420210000169e61084c22200085d8422012890005f6108082a35008018421310004009d6068a04001070018421301080120b61084c0420422718fe20070902e2360980840010026d8420210114000b61093004011205d842202a8f0480b6
  | 6, 0, 13 => 0x108032000588d84220121c416a06108084001120b180420120d89a2361084cbc200002d842021001448316010800a37460918ba021000448176210a004200080184213010ac0200610808402d0b82d8b21301080021761088048002707193e1301080000b6108084024338d984213101f802176
  | 6, 0, 14 => 0x888048005208d850021001420006108086a0112001840371e090000b61084c4001001a980c130100472006010804800059a18042000914002361084cec200002d81a2801080021761080840010ba8d842270108000a26100dc0224001a984213010800a8c6108084024188d9842021028402176
  | 6, 0, 15 => 0x1080840012485d84213100f0000b6109004024000d9842201e0906c4d6012a448000588d84202540902e0b65384c04200085d8422042091381c60984440000588d8424c3b090000b610a9804200002d82602100dc02176108804800059cd840051e0906c23610808402405a95842401003848006
  | 6, 1, 0 => 0x1f00840011205d8421310038004d61080840451b135842021a8144836610808406e0085d8421301080020f610880780122801842ad100f0483660304c0405008018262002838002361080840005602d8425b10004481761084c400e0b82d8420d098800a0e60108156000588d842135508002006
  | 6, 1, 1 => 0x1090040011205d84220008902e7c6108800a8c120718262808880000b61084440010c8018421358880020061084c2220008018000601004001853c04c04200085d84001121c540236109dc04200085d8420210005600061084c400e2880180c13010040036610abc0420008018420257090000b6
  | 6, 1, 2 => 0x10800224002e1842871003848176100dc02240b8718b202100042e186012a002240b88d82628100141c0061097040240002d840b712000382361080840015b00180420008914a23614008400900801842200089000b565a0084001122cd84202102c8000b600084402512001450021000420176
  | 6, 1, 3 => 0x1080e4240b88d84211100b4000b6108816e24000bd842ba01080021761095840245c82d804200002c3023610ab4400e121ad804351b80448006100f00224001a184202102ac0a3661084c2220080018420210184000b6108095205120d982620008382e2360108002240ba098c0021000448176
  | 6, 1, 4 => 0x1096c400112001842201219c6c1c65f00840011200184220370f0000b610958400112295842131000400bd60304c04010002191cbc10004481761080950240002d85002100042e47610a0004200085d8000609804001c500018261b00801442201e00448a061084c043500801842025d80448176
  | 6, 1, 5 => 0x4c0401000214422012000166a6108086a240b82d84202102fc2e0b6000a0042004805426200002c38236031fc26020080184220008902e9160980840051b8d98500210000161861f0084001120018420210090a2506108084001120c591c761000448176108800a610700182628100041c176
  | 6, 1, 6 => 0x108816e24001a98901301080020062c808400100309842c101080000b6108d4022400071842130888000a261084c400e0ba7187c02100144836610808406e028d984202100146c186010806e240b82d8424010004480061084440010006180c0d0980802006301d840240002d826021000400c06
  | 6, 1, 7 => 0x98a040000587184211100902ea46109004005120d98000609808000b510844402400311842021000586176000085c011680144202100902e4b61080840012285d842803b080000b60313c2602008018428710038480061084c4000058bd84213010800a7560980840010ba6984202100642e0b6
  | 6, 1, 8 => 0x300084005120d98400112000d42364f84c04200085d8042000afc2e2361084cb420008018420210230484d6100146e241b07184202102ac2e0b61084c04202b8018740609808020061080952240b82d8042002a30482361084c22200b82d84202100042e9e610ab4408c121c58420210154480b6
  | 6, 1, 9 => 0x1f04c0420008018421301080a2506108801c000586184220028f118246138a0042000801842c80108002476100f048000588d8ba02100902e0b610b1c400507091842132d880020061080840841214584213100146c1c61084c40050705d98c1301080000b61f0086a0112001842021000400c56
  | 6, 1, 10 => 0x181a020080144220008902e7361084c042065805842021a890000b6140084001000a9840371e004481761080840bf0002d80420008902e686200806e0112001842133b08002176108800a243a871842af2d88002006109006a011200182620008005e23610b280420121419920210090000b6
  | 6, 1, 11 => 0x1400840010200181a28010800a0163804c0420008018421310038009c66604c04200080180420558042e2361084c403c0085d8427f1009448006012a402240b88d81a2810004001c6010806e240002d82c021a8044800610930ec011205d842132008002006108816e240b8718421310004007c6
  | 6, 1, 12 => 0x4276100144836610880022421a818420210334000b61080840010bab184202100906c4d6
  | 7, 0, 0 => 0x108048000587046e601080840011205dc42130880840010038842620008006c1c73f880020e1200046e2101080aa0112295c0420028dc02241b38004202100048a0061080840243885c16e2109880020e0005dcc0021000448001b388426021000016187109584001070902ee981088002240b871c426c100147801123884262002804001c7
  | 7, 0, 1 => 0x4726026021000400e001084c22200002d80020008902e1c11b000420210004009e60108048510002c46ece10970400112001c4213010800a011b380840240005c162371000448000587046e00108800a3c120d9842c7100041c2400388440240002ca01c71080840243a85c16e001084c042004805800210888048005231fc0420120006c237
  | 7, 0, 2 => 0x109b04001121c416e001084c40050700184202100045a0005b8840420120d8165071084c0420008010ce210108002240b97dc42200089000750e3884400112000386a710808400e1205d38e001080840ab0002d9a0211000448000e388590130108002007108800224000bccce9867808400112001c0021012a4480005b08404203909000177
  | 7, 0, 3 => 0x109fc04200080030e0010880022438a818420210090000b6abb5042021001448367108084001120009aed310808400112001d3021260080224003a4004200280448007109b0042002a3048ed21084c04200002dcd80210090000b11b88404200280448757000840420008b42eccf1084c042000801c420210090000b17bb4442130108002007
  | 7, 0, 4 => 0x1083404200080030e981080840ab00801c0002100044800343084ec20008900036710ab404200089000e001080840651200193021012a402240038858e0210004481771f08404200089000e210108002240bb5dc421101080481705b88440011205c38a071080840011214400ed630008400112001cfe0210004481711b884ec200280448007
  | 7, 0, 5 => 0x1084c04200280016e001080950011205d8420210364022d0038840420028906c4d7108084005120d838e00108816e2400071842133600840010bb884042002838481771084440011200038e2101080aa011205dc42130108002006c388404200289000a47000840420008914ac00100dc78011200199c2109880020e00380840051b890000b7
  | 7, 0, 6 => 0x1084c04200080140e210980840001b02dc42021000448006db8849e021000400187000842620008382ec2109880020e0002dd9e2101080481705b88404bc10004481774726040011200038e000108156010008d842201e00448001b3884b6021000448007108800a01120d838e981080840240b82ddb42109808400100380004a90089000236
  | 7, 0, 7 => 0x840240b82c46c212b080020e12001c002101080000b0c308404200089000df71080840de5580400e2101080022428941c42130108002006eb8084001120005e237109fc04201200016e213b080022400225c42270980840010038840420028048a0070008404200080158c21568084005120d9c422002954780112388404dc10090000b7
  | 7, 0, 8 => 0x6a08426021000400e001093c042008001842400108002240038840420008902ee2710808400112000f8e21098084001000a9c420210090007505b884d80210014483677088404201200016ed01080840240002dc420210091c00005b93cf0130108002007000840420390902ec213f8801c24001add9e211000448000e388404761000448177
  | 7, 0, 9 => 0x10808400112000bee210108002bf0005dc4202100044817523884043500890004d710808400e1200138e9810808400124801c420210004480031b8841a1310004001c710808400112001c8e210108078011205dc427f08880480005ba3968021000448177109b0042000890a0e21010800a8c12001c42e3010800224003b3842130108002177
  | 7, 0, 10 => 0x109b040011205c38ee7109b04001121c5d30210108002000c3884042012398000b70980840050080046e211000448006c071d9c2101080aa01123884fe200283848007109fc0420420902ee981096c400112001c421301080021705b808403700890004d71084c04200081000e210684c042002805c420210005ca24003884222012000e20b7
  | 7, 0, 11 => 0x109fc042012000a0e2109808400128801c042002804480034380042021018402006098084001000d846e2101080480005ba1c006001080480005b084042045090000b710808400500891b0e213f8801c24000d9d5a02100dc0224003884260210004004d7108800a240002c38e21100041c24001adc424f0988002000e3b9c42021000448177
  | 7, 0, 12 => 0x10ab426021000400ee91080840011205dc000210004001811b0800a371e00448007481fc04200089000e2165008400112001c421101080480005b88440011200038a070108048000594046e2110090003605871c42111000448002fb88404202a804480b71080840b70089000e001084c400005871930213b8084001003a6042761000448177
  | 7, 0, 13 => 0x109b0400146090e2e210108002240ba0dc4213100147801003a39300210090000b7473b004200089000e21010800a0112281c420210014483605ba60422000890007c73600840370089000e21098084001003adc422000890001c6eb8844005008900073710b1c04200089000e001080840841227184202103a8480005b80042561000448b96
  | 7, 0, 14 => 0x10b1c0420028906ce9830008400112001c04201200016a411b8850e02100044817710808400112001dce212f008400112001c4202102ac02000bbb384220008902e1c7098a004200280400ed410880022400071d1c2109808400005b88440011205c38667108095201120002ee211000448000e3b5da0213b0800224003884042000a3048177
  | 7, 0, 15 => 0x108084001328902ee2136008408400891c420210005e0240bb8840420121442e0b7000a004200080030c21568084001121adc420210090000b77b88440011205c161c7108804800058705ee213f80840241b05dd30210988002000e388404201205c164d71080840240b82c38e13140084001000d9c427f100041c240bb884fe1301080000b7
  | 7, 1, 0 => 0x84400112000d4c9810a00042000801c220210004480011b8800224000d83823710844042012000a0e2101080022400389c00210108002bf0bb000262000800382364c3c804200089000e00109d840240002d8422000890004d0e3bc4420210004480071083426021000016e00108084005460918400500890001c11b97404200089000177
  | 7, 1, 1 => 0x108084005008902ee210980840010017dc42ad1000448000e38084005008906c237109b004201205c16e21360800a01121c5c420210014022d003884b8200280448007000084037008902ec210108002000c0a9c42021009000d805b808403700890000b701081d4011200046e8e5a008400112001c422000890a2000e3884d80210004486b7
  | 7, 1, 2 => 0x108084024003d416e21010800224003d1c002109880020017b08404201200016a0747260ec200089000e21010800224003cdc420210014c2010038840420120006c2f7109fc04204209000e210108002190002dc427f0108118240038840420008906c4d75a0842602100042ee001088078240002d8420210014022428b8849e1301080000b7
  | 7, 1, 3 => 0x108002240b87046e000001826020080144211100044800523bd8420210004480073f84c04200080046e21010800a3c120d9d9c21010815601003a38422012000161c710880028c12000e2e9810880022400245c421301080006205b88404201200016dd76708404a90089000e210980840010b861c1a9f09808400100388426560108002177
  | 7, 1, 4 => 0x684c04200080046e213f80840f812001c42021009000f705b88404a900890000b768084fe200709000e210984440010002dc0420028dc1c24003ba4420210004480071080840010005c30e2000890001c1788dc4213638084001003800262810004001c6109fc40240002c38e3e01080022400135c4220028f002241b3884261101080000b7
  | 7, 1, 5 => 0x10880022400070f8e21098800a0107001c42130108108010bb8842602100042e9c71080840014609000e9810880780112001c420210004480041b884260210040000b7000840420558042ec217c808400112001d30cf01080480005b8840420008902e8971080840ab0080016e001080952011205d99c2101080481705bb50420210090000b7
  | 7, 1, 6 => 0x690842602100042ee021003848000588dc042002890000b11b93c260210004002371084c4001070006ce217d04c042000801c42870108002240039b00420008902e237109b004200080030ecf1084c04200002dc420210004481717b88426021001400367109004001120009ae981084c04200002dc4220370147801003bb042130108002007
  | 7, 1, 7 => 0x108048001b02c46e213608048003882dd68211000448170e3800260210000162360008440010700030c210108002240bb55c427f0108048001b3884042012000164d73f84c50021000400e2101080aa0146091c42761000448006c3884400112000385f71084c042000800a0e00100f002240008d84202100140224333800ba021000448176
  | 7, 1, 8 => 0x108816e011200038e210108048007d82dcfe2000890001c11b80042021a804480061084c40010005c38e2106808400100189c0420028dc02240bb884ac20008902e1c70684c50021000400e600108002240005dc42ad01080480005b884400500890006a71080840013289000e210108002f012001c420210090a20005b80840011200140237
  | 7, 1, 9 => 0x1089c26021000016e6c010800a3700891d30213f8801c24003b50427610004480071084c0420008d82ee2163808400500891c0098010811424003084042000890ce0075a08426021000400e00108801c240017d89e131400840010038858e2000890001c71084c0420028042eece10808400100061c421110090000b0e388440051e090000b7
  | 7, 1, 10 => 0x108084072008902ee9810880480005871c427f10004480017bbb0422000890001c70008404200085c30c2109958042000801c420210090a20b28380840011205c162371088108011205c38e2101080481705941c4220008902e9c0e388426021000400c270004c50021000016c2101080020005861dce21098084001003884042002a2848007
  | 7, 1, 11 => 0x6a084403c0089000e003f8801c240008d84256100044800503885fa0210004480071084c04207e00400e021000448002688dcc02101080480005b8000420028dc483664700840011200112ed01080840011205dd3021099d84001003884266c010800a0176788440240002c38e2109808400005a89c42200289000360e388404200295402247
  | 7, 1, 12 => 0x5680840011200046e2136008402405941c00210980840051b3084042012000166674c08498760089000e0010090000b0e08d80021098444001003008400112144002371080840247f80016e2101080485100141dfc21010800224003884400112000a01c7108440420120006ce2127808400108001c4202100141c241b388404202a80448367
  | 7, 1, 13 => 0x5a08404201205c16ece1084c400100071c40051e004480011b800b21301080020067908404201200016e210108048000597dc4213010810801003884260210004009c73033804200089000e2101080481705a91d5a90010800224003884ec2000890001778008404200089000e2109808400146001c420210090000b623bc4422000890001c7
  | 7, 1, 14 => 0x108084001450902ee2101080022400405c425601080481705b884fe1301080003671080840242880148ed610808400112001cc00210004480005b884260210004003d7108807801120002ee211001402240b871c421301080020035b80042021001448756481b004200089000e21100f0022400135c002136080487105b0004202100b4000b6
  | 7, 1, 15 => 0x1080841040089000e210880840011205dc4220008906c170e39fc042012000162371088048001b0705ee001084c40010b871842ad100f002240038840420008902eb371084c04202880016e0010834042000989968211000448000e38842602100002e0b71084c40010002c38e2101082060112001e0421010800224003800c0021000448176
  | 7, 2, 0 => 0x109b040050089038e8e4c00840011205ddac2101080aa011238084024001c4162371095840011200038e2101080fc011205dc000d1400840010030858e0210090000b71080840ea008902eee710880022400071c4202100048a0026b884260210005f0007108086a050089000e210684c400107001c42ca01080480005b884042042004489c7
  | 7, 2, 1 => 0x678840420008902ee212f00840240002dc00210108002490033b0420210090000b7470842602100042ee210108108240b82dc424f09880020e003a60426c10004487171080840240ba7016e9810808400116801d30212e0800224003884266c01080000b71095804200280448e2101080aa240002dc420210004480082b884fe021009000757
  | 7, 2, 2 => 0x84042012144a0d061080840240002dc4220008902e1c17b800d82000890e22360000840011680046c2110210022400071c422000890009c0e3800425b100044800610880028c1200038e2101081082400135c427f0980840010bb808400112000be2370008426200700016cd410808400112361c00211001448360e308484130108002007
  | 7, 2, 3 => 0x109fc400e120002ee213b08002240002dc4202100044800353884400500890386671080952050089000ee110808400112001d9e0210004480044b8840420120020e0b71080840050089138e210108048175c82dc420d0980840010bb88404200080030c2710808ec201200016e001f0084001120018420210014028c1238855a021023048007
  | 7, 2, 4 => 0x10ab4fe200709000e21012a40224000d9c421301080020044b88440240005c161c70880840240002c46ece1084c04200002dc420210420022400388426021001420007470840420028906ce213f88048001b071c00213b808400100304c0420008002e23700084ec20008902ec2101081560500801d9c21100f00224003884400112000d61c7
  | 7, 2, 5 => 0x10844400112000e2e21010801c240b82dc420210014481705b884403c00890000b71093c2602100042ee00140084001080018422000be048000e38004240100044800600084400112000f8c213f8084005120d9c4202102ac02001b388404201e090000b76380840011200046e21010800a01121adc422012144000b0e3884fe111000448007
  | 7, 2, 6 => 0x10808400e120009ae002c808400100061842021000448175038840420120d82e0b70108002240ba7046e2101080022473001c002109808401705b084d82000890e2a07099b004200080046eb41080840240002dc042002838480011b808405500890002374c008400112001aae001088078011205d9302109880020e003884042002890a20b7
  | 7, 2, 7 => 0x7b08404201200016e2110004486700071c420210090003626b800262000838002360000840011200104c5d1080840011205dc4202100044800743884042007090a20074708440011205c38e212b00840240002dc42130108002620bbc28420210090000b77388404201200016e2101080480005c25c426c10090000b0e3800403700890001c6
  | 7, 2, 8 => 0x1088002240007216e021000448175c88dda8210108002240bb8855a0210090003670980840051b80400ed410970400112001d30603b0800224003800420210154480b60008404205b89000c21010804851000d9c427f1000448170e388422021000448007098a00420008002ee2108880480005a91d30213b080480005b884d80210014480b7
  | 7, 2, 9 => 0x6708440240002c38e2101080022486801c422012000161c33384c506c01080020071080840841200016e210108048004e02dcfe02100dc0224003a60421301080021771000448000b87046ece109fc400e12001c420210230480005b88440051e090003671080840011200218e2109808400900801c42c80980840010bb88426021000420177
  | 7, 2, 10 => 0x980840010002c46e2110090000b0e17dc420210090006b05b8002628100041c0061084c04200002ca0e213f8801c240002dc420210004490e0038f8042002804480074c08500761000400e02100041c240b88dc0002100045a8d0030084005008902e23710808406e0280400e213f8801c240017dc42021001402000c388440011200038897
  | 7, 2, 11 => 0x840420328902ec8e01080022400361c42ad36080022438b884042012001720b71080a1e201200016e00108804817058719a0210980840010039b040011200038237108084001121442ee21102dc48000e199d302101080aa011238002602100042e236108084001000d830e2101080022428935c00213f8801c240bb0840420008902e4d7
  | 7, 2, 12 => 0x1084c04200085c8ef1110808400112001c425b10004480044b884d80210004484d70000840550089046c211001478011205dc0021010812801123084802002804480073600840050089046e2110004480038a81d3021010800a241b3884042000924008971084c042000800eaf1010808400112001c4202103e0480005b8855a021000448177
  | 7, 2, 13 => 0x8404200c80016c131400840010002dcc0021001402240038004202100906c4d601080028c1200046e210108048001b17dc420210004480052ba384202100902e0b74c00840014509000f1210880022400071c40051b80448000e38000420028906c23610880020e12000bee21010800a240002dc0002100dc480005b084d8021000448177
  | 7, 2, 14 => 0x1000448000e19846e00098a004200085d8427f01080481705b800260210004009a6108095001120002ee2101080022400281c420210090003605b80840011200138237
  | 8, 0, 0 => 0x84005008900023747084fe021000448008000840420008902e0b74c0840420008900036800260421301080020074c0840420008384800800084260210004200074c08404200280448008003384202100044817700350420210004480070008404200089000f7767084042000890000b800084fe2000890001c700238422000890001c700084260210004006270008404200089000dd7
  | 8, 0, 1 => 0x108084001120001650800238420210090000b773884d80210004480080008440051e004480074c08404200089000898000855a02100044800768084fe02100044800800000422012000161c600084042000890a2007000084001120006c23700084d82000890007170000026021000400236682384202100044800800000427f100384800600084042000890004d70000840010709000237
  | 8, 0, 2 => 0x2d042021000448177003c84202100044800700084042000890005f71080840011200016a4873b3842021000448008108084001120002eb9800084042000890006670000040011200038236109b0042000a304800800180420210004480076a0840420028044800800084042012000e20b700260422000890001c7000002628010800200600084fe0210090000b7108084001120002e9c8
  | 8, 0, 3 => 0x858e02100044800700084220210090000b7001fc04200089000237000842602100040017710ab404200280448008682604202100044800800084ac021000448177108084001120006c1c84c084042000890007181080840010709000178108084005008900017800000426c1000448716000004202100045a00610808400500890004d84c084fe02100044800810808400500890001c8
  | 8, 0, 4 => 0x840420008902eb9700000042012000162360008404200089000507000004213100041c0060033c420210090000b7000840420028900036700260420210090000b7003b0420210004480070008404204200448177000840420008902e9c7109b00420008900036800084266c010800200700084042002838480070008404202a80448007109b00420028044800800008400112000e2237
  | 8, 0, 5 => 0x47084042000890001780039c4202100044800700084d82000890001c7000840420008906c1770000042130108002176108084001120006c0b8002d04202100044800700084260210004000b70008404200083848177000840420028044817710808400107090000b810808400500890000b8000844001120002e1c7003384213010800200767084042000838480086708404200280448008
  | 8, 0, 6 => 0x338422000890001c700084400112000386670008404204200448007109fcd802100044800800084042000890009c700084042000a304800747084d802100044800800000420210014483664c08404200089000d8810ab4fe02100044800810b1c042000890003680000042021015402246109fc04200089000178002604276100044800700084d802100140224700084ac021000448007
  | 8, 0, 7 => 0x23842021000448177109fc042000890005f847084042000890000b800084d80210090000b767084fe0210004480081080840051e0044800800084042000be0480076a26042021000448008000004220008902e1c600084042012144000b7000840420120002e0b700084400112000161c700084fe02100900036700084042012000161c700084042000890006b700084fe200083848007
  | 8, 0, 8 => 0x1b00420008900023700084042000890002f7000004202102ac0200600084042000890008974c084d8021000448008000004202548044800600338420210090000b7000084001120002e237000084001120003823700084042000890e217710808400112000e20b800084260210004001874c0840420008900017800084fe021000448177109fc042000890000b84c084042000890001c8
  | 8, 0, 9 => 0x8404201200016507000842602100040036773a384202100044800867884042000890000b8002604202100044817710808400107090003681080840050089000368109b004200089000a0800084260210014020074c084042000890000b810808400500838480080000840051b8044800710844042000890000b80008404200089000d570034842130108002007000004202100902e0b6
  | 8, 0, 10 => 0x421310004001c600000c002100044800600084042000a284800710ab4d8021000448008109fc042000890006b86a3384202100044800800084400500890001c74c08404761000448008109b0042000890001780008404201200016a470008404200089000757108084001120002e1c80034042021000448007000000420008902e23600000420210004001860000840011200016237
  | 8, 0, 11 => 0x840420008902e1c7109fc04200089000368108084005008900071800084fe13010800200710808400112000161c80033c420210004480074708404200089000368109fc04200280448008002384213010800200767084042000890001c847084042002804480080023930021000448007000840420028044836700084042075004480070008422021000448007000844001120006c1c7
  | 8, 0, 12 => 0x8404200089000a07000840420120006c0b700000421301080000b60000042201e0044800600084042007090000b700084042002890000b7000849e13010800200700084d8021000448177109b0042000890000b80008404200089000d870000042761000448006000841a13010800200767084d802100044800810808400112144000b800084400112000382f7108084001120002e0b8
  | 9, 0, 0 => 0x4c08404200089000e001080840240002d8420210004480038b884fe0210004480074708404200089000e0010880022400071842021000448001b3800421301080020061080840010709000e21010800a0112001c00210108002240bb084042000890000b76708404200089000e2136008400112001c42021000448000bb884042000890001c7
  | 9, 0, 1 => 0x4200089000236
  | 10, 0, 0 => 0x42021000448006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x34e0f00ffeffffcb0f0ff000aaf0fceaff0ffeaaf0fc0a0f0ff0ffffcb1f0ff001fff0c80fff0040aaf0fc0a0f0ff0aaa0b4eafa0c9e
  | 0, 1 => 0x550f031500f001aaf0c80a0f0040fffcffefffcffeaaf0c80a0f0000550f03f5f0f00faaf0c80a0f0000aaf0fceaff0ffe000034f0f00fff
  | 0, 2 => 0x555f4b1505f361ffffffff0ff001fdffc31fcfff2daaa0b4eafa0ffefffccb0fffcf6caaf0fcfaff0fffffffcbfffff04faaf0c80a0f0f60
  | 0, 3 => 0xffffcb1f0ff041ffffffeffffc9eaaa0800a0a0000000f37f000ffbffff0c80f0f0000fdffc30f0ff000ddccc30dfccf2c000334f0003093
  | 0, 4 => 0xffffcbffffff6faaf3c8fa0f3f63aaffcbfa0ff04fccccc30ccccf2c0000000fffffffffffffeffffffefffffff0000000f0ff000f0ff000
  | 0, 5 => 0x3400000fb0feffc30f0ff000eeecc30efecf2c005048e0f5036ef0ff001f0ff00100003400000090ffffcb1f0ff000fffccb00000000
  | 0, 6 => 0xaaf0fce0000000aaa0b40a0a0c90f5ff031f0ff001aaa0b40a0a0c90000000e0f0032effffcb10003001ffafb71f0afc91aaa3801afa3c0d
  | 0, 7 => 0xffffff1f0ffcd1fffffff500f00100030010003001aaf0c80aff004000000000f00f6cffffff0f0ffff0aaf0c80a0f0000ffffcb0f0fff60
  | 0, 8 => 0x555c4b0505c360aaa0800a0a0320ddcfc31dccff2d01003cf0f00fffaaaf831afaf321fffcff0fffcffcaaf0fceaff0c9effffcb1ffff041
  | 0, 9 => 0xfffcff0fffcffc550f37f5f0fc9f550f031500f001ffffc80f0ff040550f0315f0f001aaf0c80a0f0f60ccccc30dfcff2ffffffff0000092
  | 0, 10 => 0xaaf0fcea0f0ff2ffffcb1ffff361aaf0fceaff0cdecccfc31cccff2dfffccb0505c360000034e0000092ffafb7fffafc9f000000e0f0000e
  | 0, 11 => 0xf03f000f00ffff0c8efff004efffffff5050040fff0c80aff0040fff0c80ffff04ffff0fc0fff00d0fffffff0003093ffffcb1fffff6d
  | 0, 12 => 0xaaa0b4eafa0fbe000034e0000c9eaaf0c80a0f0360eeecc30ececf2c550f03f5f0f32faaa0800afa0c0caaf0c80aff0f6cfffffffa0f0040
  | 0, 13 => 0x555f4bf5f5f04feefccb0effcf6cffffc80f0ff040fff0fcefff0cdeaaa0b40afa0c90000034e0000fbeffffffff0f00400000000aff0ffe
  | 0, 14 => 0xfffccb0a0f0f60fff0c80a0f0040555f4bf5f5f36f55504805f50360550f37f500ffbffff0fc0f0f0ff0aaa0800afa0000fffffff0000090
  | 0, 15 => 0xfff0fc0fff0ff0fff0c80f0f0040f0ff480f0ff040000f37f0000fb0fff0fcefff00d2aaafb7fa0afc9fffffcb0ffff040fffcff00000000
  | 1, 0 => 0xfff0c80fff0360000300f0003003f0ff031f0ff001ffffff1f0ffff15550480505036000000005f0ffbf22333cf20330d3fffccb0ecfcf6c
  | 1, 1 => 0xf0ff000f0ff001ffffffffff0040eeecc300000000aaf0fc0a0f0cd0000f03f0f0f00faaf0fc0a0f004000000005f0f00fffffc80f0ff040
  | 1, 2 => 0xfff0c80ffff041dddfcb1dcdcf6cfffffff0003003ffffcb1f0ff361ddccc3000000000000000afaffbf000f37f5f0ffbffff0fce0000000
  | 1, 3 => 0xfffcffe0000000110334f1303093000c37e000cfbe005048000503600000000fffcffe0000000fffcf6cfffffff0050040fffffffa0f0ff0
  | 1, 4 => 0xffffcb10000000fffccb0dfccf2c550f031500f32155000005f00000222334f2323093550c0305f0c00cfffccb0fcfcf6c000f031000f321
  | 1, 5 => 0xfffccb0fffff6ffaff800f0ff000fff0fcefff0ffe11133cf10130d3eefccb0ecfcf6cfff3c81fff3041faffc80f0ff040f5ff480f0ff040
  | 1, 6 => 0xaaf0fcea0f0ffeccccc30dccff2d000f37f0000fbefffffff505f361555f4b15050040ccccc30cfccf2cfff3c8ffff3043ccccc30cccff2f
  | 1, 7 => 0xdddccb0dcdcf6cfffffff000f001000c370000cfbcfff0c805050040f5ff4b1f0ff040fffccb0dcdcf6c555048050500400000000fff0ffe
  | 1, 8 => 0xfff0fc0fff0cd0ffffcbf0000000000334f000009000000000f00000ccdccb0ccdcf6c000034e0000092fffccb0efecf2c0000000fffcffc
  | 1, 9 => 0xfffffff5f0f00ffffffffafa0c9effecc30ffecf2cfffffff0003001ffffcb1f0fff61fffffffffffcdffffffffa0a0000ffffcb1fffff6d
  | 1, 10 => 0x504800050040fffffffaff0cde0000000000ffbffffffffaff0ffefffffffaff0ff0ffffffffffcf6cffffffffffcffcffffffffff0ff0
  | 1, 11 => 0x320eefcffeeffcffe0000000505f361fff0c805f0000000000000000fb0ffffffffffcffeeefcff0effcffcaaa0b4ea0a0c90
  | 1, 12 => 0xffffffffff0cdeffaf83fffaf00faaf0fc0a0f0cd00000000500f001fff0fcea0f0cd0555f4b10050360fffffffffafc9fffa0800ffa0000
  | 1, 13 => 0x550f03f0f0000e0000000000f32100003400000c90fffffffa0a0c90aaa0b40afa0c9caaf0fc0aff0ff0fffffff0050360550000e5f0000e
  | 1, 14 => 0xaaa0b4eafa0000fffffffffff04faaa0b4e0f0000e00000000050360000f03f000f32ffffffffafa0000fffffff0000fb0aaf0fc00050360
  | 1, 15 => 0xffa0b4effa0c9effffffffff0ffefff0fcefff0cd0aaf0fc0aff0ffcaaa080eafa000efffcffefffcffefff0fc0fff0cd0aaf0fc0a0a0c90
  | 2, 0 => 0xaaa0800a0a0000fffffff0f0000e550f03f500f00faaf0fceaff0ff0aaf0fceaff0cdeffffffffff0cd00000000000f00ffffffffa0f0cd0
  | 2, 1 => 0xfff0c80afa0000aaa0b4effafc9faaafb7fafafc9f000f031000f001000f37f0000c9efffffff5f00000550f03f5f00000aaffff1a0ffff1
  | 2, 2 => 0xfffffff0000c9efffffff000f321fffffff000f00f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff3efffff8effffffffffffff00e8f2000e8f80ffffffffffffffff00008ff0000000fafe100faff1ffa5b1effa5c8e
  | 0, 1 => 0x120c1001207100000000000000ffedf3effedf8efffff3efffff8eff0501eff0500effedf3effedf8effedf3effedf8e00000c10000071
  | 0, 2 => 0x5a4e1005a371ffffffffffff8efcfff36fdfff8effa5b1effa5c8effccd3affccf0c00000c10000071ff0501eff0500e00c8d2000c8f00
  | 0, 3 => 0xfffff3efffff8effa5b1effa5c8e00ffff700fffffff00008ff00000fffff3efffff8effccd3affccf0c00332c500330f3
  | 0, 4 => 0xffcdd3effcdf0e00c9d2400c9f020005016000500eccccd32ccccf0c0000000f5ff5f7fffff3efffff8efffffff0a00a08f0ff204f5ff586
  | 0, 5 => 0xfafe100faff1fffff3efffff8effccd3affccf0cff5f4ffff5f37ff0ff2c5f5ff5f700322c100320f1ffffffffffff8effccd3a0a00a08
  | 0, 6 => 0xfffffff0a00a0800a0b0000a0c80f0ff204f5ff586ffa5b1effa5c8eff5f4ffff5f37fffdedfb0a12a7900a0b0000a0c80ff969dbff96c7d
  | 0, 7 => 0xa0b0000a0c80fffffff0a00a0800120c10012071ff00008ff0000000000000000000ffffffffffffff00faf2000faf80fffff3efffff8e
  | 0, 8 => 0x484200048300005a4e1005a371ccccd32ccccf0c00000c10000071ff5a4e9ff5a371ffecf3affecf8cfffff3efffff8eff00008ff00000
  | 0, 9 => 0xfffeffbfffeffdffa5b1effa5c8e00000000000000ffff20cffff586ff00008ff0000000dade100daf71ccccd32fdcdf0efffffff0a21a8a
  | 0, 10 => 0xfbfe500fbff3ff5a4e9ff5a371ffa5b1effa5c8eccccd32ccccf0cffccd3a0a48b0800332c500330f3ffa5b1effa5c8eff0501eff0500e
  | 0, 11 => 0x5016000500eff0501eff0500efffffff0a00a08ff00008ff00000ff00008ff05006ff322c9ff320f1fffffff0a33afbffccd3affccf0c
  | 0, 12 => 0xffffffffffffff00a5b1600a5c8e005a4e1005a371ccccd32ccccf0cff5f4ffff5f37fff8491aff84c0cffccd3affccf0cfffffff0a00a08
  | 0, 13 => 0xff0501eff0500effccd3affccf0cf0ff204f5ff586ffa5b1effa5c8effa0b08ffa0c8000ffff700ffffffffffff0a00a080000000f5ff5f7
  | 0, 14 => 0xffccd3a0ac8f08ff000080a00000ff5f4ffff5f37fff5a4e9ff5a37100ffff700fffff00fafe100faff1ff00008ff00000fffffff0a32af9
  | 0, 15 => 0xfffafe9fffaff100000000000000f0ff204f5ff58600ffff700faff9ff2120cff2108200a5b1600a5c8efffff3efffff8efffeffb0a00a08
  | 1, 0 => 0xff5a4e9ff5a37100010040001002f0ff204f5ff58600fafe100faff1005a4e1005a3710000000f5ff5f700332c500330f3ffccd3aceccf0c
  | 1, 1 => 0xf0ff204f5ff586fffffffff00a08ffccd3a0a00a0800a0b0000a0c80ff0501eff0500e00fafe10000a000000000f505006ffff20cffff586
  | 1, 2 => 0xff00008ff00000ccdedf3ccccf0cfffffff0a01a0a005a4e1005a371ffccd3a0a00a080000000f5ff5f700ffff7f5ffffffffffff0a00a08
  | 1, 3 => 0xffedf3e0a00a0833332cd33330f300edf3600edf8e005a4e1005a3710000000f5ed5860000000f5cc504fffffff0a00a08fffffff0afaff9
  | 1, 4 => 0xffdedfb0a00a08ffccd3affccf0c005a4e1005a371ff00008ff0000033332cd33330f3ff0401aff0400cccccd32ccccf0c005a4e1005a371
  | 1, 5 => 0xffccd3affcdf0ef0ff204f5ff586ffffffffffffff00332c500330f3ccccd32ccccf0cff120c9ff12071f0ff204f5ff586f0ff204f5ff586
  | 1, 6 => 0xffff700fffffccccd32ccccf0c00ffff700ffffffffffff0a5ab79005a4e10000200ffccd3affccf0cff0100cff01002ccccd32cccdf0e
  | 1, 7 => 0xccccd32ccccf0cfffffff0a00a0800feff300feffdff000080a00000f0ff6e5f5ff786ffccd3aceccf0c000000000000000000000f5ff5f7
  | 1, 8 => 0xffa0b08ffa0c80ffcdd3e0a00a0800332c500320f1ff00008ff00000ccccd32ccccf0c00212040021082ffccd3affccf0c0000000f5fe5f5
  | 1, 9 => 0xfffffffff05a0efffffffffa5e8effccd3affccf0cfffffff0a12a7900dade100daf71ffa5b1effa5c8efffffff0a00a08ffdedfbffdef7d
  | 1, 10 => 0xfffffffffa5e8e000000000ff5f7ffffffffffffffffffffffffaff9fffffffffccf0cffffffffffeffdffffffffffaff9
  | 1, 11 => 0x5a4e1005a371ffedf3effedf8e0000000005a171ff00008ff00000000000000fa5f1fffffffffedf8efffeffbfffeffdffa5b1e0aa0c88
  | 1, 12 => 0xfffffffffa5e8eff0501eff0500e00fafe100a0e8000000000000000ffa5b1e0aa0c88005a4e1005a371fffffffffa5e8eff00008ff00000
  | 1, 13 => 0xff0501eff0500e0000000005a17100a0b0000a0c80fffffff0aa0e88ffa4b1affa4c8cfffafe9fffaff1fffffff0a5ab79ff0501eff0500e
  | 1, 14 => 0xffa5b1eff00808fffffffff05a0effa5b1eff0580e0000000005a171005f4f7005f37ffffffffff00a08fffffff0afaff900fafe1005ab71
  | 1, 15 => 0xffa5b1effa5c8effffffffffffffffa5b1effa0c88fffeffbfffeffdff0501eff0500efffffffffffffffffafe9ffa0e8000fafe100a0e80
  | 2, 0 => 0xfffffffff05a0e0005016000500effffffffffaff9fffffffffa5e8efffffffffa0e8800000000005006fffffff0aa0e88
  | 2, 1 => 0xff00008ff00000ffa5b1effa5c8effa5b1effa5c8e0000000000000000ffff700a5e8efffffffff00a08ff0501eff0000800fafe100faff1
  | 2, 2 => 0xfffffff0aa5e8efffffff0a5ab79fffffff0a05a0e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 275 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 275 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 275 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 275 then wireAt i else 0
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
  | 4 => 7
  | 5 => 93
  | 6 => 1136
  | 7 => 2546
  | 8 => 705
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xce718076a028e40d80c067e96190cdcc54f6d19d5492edb30e4c0407
  | 5, 0 => 0xa62f5130a454cb57a43eee499e89f2769e59b0579c33d17599de4e6197a9472294af7f448cf6b8518a8880b089c57291895a015187aabc5486a98b768210a7207ebca3c57c51b26b78c43dc178a9663977df35f174f1e3e06fa8694e67c1023363ab521463476e2a5fcb92f55e56a9695dac36bd5bb1bbb35b7cd6285a710774594e43ec58ea6002577ef91d5625f13a5307c7eb528575ab4b8f9fc644f1d642439338bf3fc67a303ee1b2493cf59fa73c145a0437fa65993009987d2fa45e432f85125b29b5711d20639f881f1693171dd47aea1d98428a1d00847e1a077bf2104ac3b8103b6afc0bb7e3f304a0665c0299d12d01d832eb01854954006dd323
  | 5, 1 => 0xfe7af351fe1b5562fa210620f721bf03f6874ecaf1c233f0f0b89d84efcca270e66532dde554516de4dbfa90e47816a6e416aa1cdeaa1416de157c51dd2600edd9fecb60d2c8f2c5ccc8d86acafe93d4c99ff622c98e6735c64ad8d0b7bad9f3ae7a8164ace5eb28ab5e7085a798be06a68d770a
  | 6, 0 => 0x1161e45f10e6cb4f10de11441045dcfd0ffbe5d00fc2b6760fb71aff0fb606520f8ec4c40f84a6410f46a7b50f343e280ef486710ec839760ea3cc3d0e76b0b30e5bba060d7363490d61dec90c75a06b0c195d8d0bf71cb30be2fe130b368f5c0ae77f360ab1918c0aa911b00a2717aa0a0b4961090fc5e108d7f62e08707bd2082a1dbb07e3a76207c9039907ac4794079e7c50079a13630766ada306d7db0806c4b4e206b6b95906712378066ab5f5064d1c84052cb63904f3dbdc04a9978f0439386c03b54f2b0399aeab036cfe0a0343d3130327a47b031164c102d8d2e202d265a0029733500295a90b02361ad701ff3ef5017bfb4c012e7a7200896d2c
  | 6, 1 => 0x1f2378941f17b8491eff442f1edd38f31eb2532d1ea65d111e8bea8a1e7761c61e06cafd1de864821dc708b81d6e90241d5dbfef1d4bb1b41d4a39ee1d2b956b1d0b14571d00847e1cc648b21c96d6a21c3aaf531c32f2b81c31fbbb1c19877e1b85a6971b78bb101b6e9d7c1b551bf31b4d26fd1b32c92d1b1033f01ae554351ad7a2311a755d051a2b922519b9c86819aa9b84198f7d7519134b2b186aedcf185ae160181674c717f24f6d17d6d14e17cde66317aeb0441780280516e1fbd3164586f115e6266715b2028b15934ec9153d1f1014a5bbb714a4a2a114a23607146b8c3f13f8a57413f2ead71327e2a612d2eb381285b53311f5d01311f1a9ab
  | 6, 2 => 0x2ece18e22ddf97e42d77d34b2d42f9ae2cd6e8472ccef33a2cb82c132c9ef41c2c012c8e2bedc5d12ba766932b6dc09f2b5184842b4fd7bb2afc5b692a885f862a6414de2a208cbc2a17d9fd2a13b3952a02f34b29d0ae5129bf5fc4288899a12884ead1287b2a242873e50227ad6f2427975acd278c9c2d26a69610260bdf76260468cb25ebf19e25d767f225999f732570de49255ee6632559d4ab24bfbde4247b42e52414641e23646c792356c797232bc39f23128d822311d41122fa6cb222f43aa022ced8f722ab36ea2285259f227c8dde22668846223769d3222c8e5721da6d1321b5e5212184864221574c5a2094d9122042f4a31ffcd5071fe20530
  | 6, 3 => 0x3f313b653efbac363edef2423ebf80b93e74c7453df477883d7b1e3a3d680c0e3d6089e83d4337b83d3209773d27f5b33cea12bf3c5a5e5c3c4cf7943c29442b3bdc8d233bcbc2c83bca96b03b8676633afa10bd3af97e8d39fb5db83959d1a7394fcac63949017239433a0538f15b103897deaf388a91db382d9df3382b0c4737a5a48636d19d7636996bb036369b913622d70f35f0d95135bdacab357497e834f6cb5434bd92e334b2900d34ab51283499080a348314b534736aa6344e166f33a69a3d3387776a3348b4f33333a86832f68c2932ea9822325beb01322a0c073225c40a3118169030d8d6f330ba68d33095bdc53018c7cd2fa3511b2efbabc9
  | 6, 4 => 0x4cc2d6d04cafb1cf4c959ce84c80ff484c7b752b4c5c3f0c4c5434464c3fe0b74c3fd8204be8e2e84ba48c3c4b6882954b42168b4afd2b3c4ae9ada04ad8fcac4a4b14a04a1867fe4a0026a449e5b4aa4983a078497e066349657c8348facd0148893a7a483d744447e7a2b8479f608a472f7da24711a02a46ce433746906ac146763326463f6c294601a1ce45dc72cb455e89534546b16c44fde6ff44bc3b874497fc08447e59e4443e78e9443c538c43f8cb6a4302280c42feae6f42d94f5b42a5a6f1425e90da4227812d421efd3341fd7d91418782e641481d32414338c440ff086f4068871d400f94b04006f61f3fe41e243fcb0c843f494a103f417e65
  | 6, 5 => 0x5aad18295aa91c3a5a7d63895a6650985a3b12535a22c19f59dca8c759c60ea159c5e8395973902858e8208b58bcfd2358afb4c058aca21b584d05f357fceafe57ec899257c7cea65738c8965700fc2c56b3dc1d565b55415604df5d55e3a3fc55b4cbd1558a15f855222979547ef9bf54703f9a545fc3a054551f7e53f9a1f553edccb253b97ab2531ebfa352fc2c1f52e2b26d52030fc051de816751dc1ad451d92433519de9705180c8f450b8271c502e5936502c3d845007bc2f4fd2f5234faa861b4f8b90ab4f72b8ed4f6f88a34ecf0a024e838fd64e4ba9544e44e0f94e34e78f4e17443d4ddfd0754da9085f4d6d68604d0be7164cf141614cd05c30
  | 6, 6 => 0x6812ebfd67dc5e6367801ac86745f6636735b8f1672eb12a66f9338a66c9800f66bf861a669f31c8668cd2c6665ab2bc662662dd6624a083661766a5661467a1660ab14265c98d5e65a76f756540064065279eb964c1ec4e64b8667564763e3063f8b1cb637522046370c14e632c34926259174362555491623301d2621d6e0f620c3fce61d2dd3a61cb64ce619d4f43619b4dce618359c860dfc75060cbe38e60b2cfb360956ca7608515eb5fa8bd725f85e0a35f779d215f72a2e65f615bcd5f4cc50d5f33bf5f5ebd9f495e9d963f5e71f8f65e703ab65e177c725e062e015dc250ec5cb4d9595c89fc1b5c831b6c5c58967b5c3e4d5a5c2f1e1f5b5ea535
  | 6, 7 => 0x7589cd9d757e7e9d7536e3e3752cf137751c2fa874fef6d27484140c74391d8f73f2a65f73cb3afb7393a7617371c75b72ef6dca72e7753e7284e0c971eabe5671e07b3571c7c50771bccea5719c48eb71959a12717dbcb770ec9a8a70c2411070c0867170adc0e170800c2c703c04c9700c9b2b6e9992146e8fcc266e8ed3736e00eb676d5d4dc16d3fe0e16cfb97846cf6fe516cf0b04c6cc508186ca976cb6c85eae96bd4e5b36bbbcdb86bb1245f6ba26c6a6b8b6e1e6b76281e6ae6621c6adc05ab6a7fcef36a7eb61e6a3ed66969ff5d1669e4659d69d86f8169904ec9696cda5968ed019368cf68226856e3af6855adb5684e5a51683bd1aa683195c6
  | 6, 8 => 0x87181f8f86b1c3b58668196f864973578643348c859ab80e85940c668507269084fccbd18489c7d4846720458464003e83bca44b83a276fb834c2f4d833137e682c540418282656b822f9f8b81eb2aab81ba68ab81a5c4328168ae01805800bb8010c8dc7fefa5537fac3dbf7f85c0f17f520c017e0df33c7dea7c8e7d8dfd717d4f8b6d7d48fffc7d3f5a427c9df7527c60a6b47c2cfebf7bf62c0c7bd83eff7b6a8e127b3832d67b00666c7ad1cd877a9d3a757a0e774579c3405279a23f9e795e1f51792f55d578c7d28f78aca76e7893b1097830f6c0782f5f2277efbb2077ed36f277a7d2f07715d45d764d3db57629a40e760a6ea87601c38d758f3ea7
  | 6, 9 => 0x94b018d39494550e9452510a9442585894200e7b93f1ac00933cb47192bd31c99291bd31926190129201553091cd51a69180cfe5912f28de911e976b90982d889070b4e6906e3c91905f4d928ed17bd68e6a85208e601c448e5281a28e33b0768e23cd778e1fb3d08e1ce4e08dfc55588ddf651d8dd121028dcb5d038d5005f68d4a06098d202ad18d181f748d06f1338cdd875f8c4405f38c28e0db8c1c89e78bdccf508b21deee8ad44ba28abef05a8a8c3d068a6ebe3a8a460fa98a34f76c89acf5a2895094e78927abbd890c933988ff551a88c9cac988b8614088a39e31888ed9628875a870881e7b16881cca85881c252f87e66eab876329508755af51
  | 6, 10 => 0xa13ec482a0b5832da0b0e34ca0a84388a06c59e3a04d3261a048e404a02fecaba0247da69ff633e59f2c17d29f0e42f09f0270899ef473049ea165819e8ae2429e67c6c69e3ccd099e3c3eec9dd379259d9eef069d7ba7379d6cc6679d1c7a3c9d020fbe9c6ee9799bfc0a5f9bc07e1f9bb0efce9b1e3da69b153e9d9a303f6999fe063199ec4e4899d5be1199ad4fc1999dd78f9976f369996d849c990779ca98f9ed2598e9b181988b72759879f3089872440297c2bb3c97a7848896e66ad696cfa3af969704fc96875dae9617f8759611857b9607916096053d6d95e2e9b195b07dad95950452957f0386957d26f79562efe795521fb294fb352094ef2bf3
  | 6, 11 => 0xaea8734cae57b51aae18a156adf791dbade53914ad68e0a3ad5b484aad16260bad120fa1acfe6085accd603eacc93509acaeef68ac6edc2aab9efa82ab9d4a29ab7bd72daada7934aacd477baa9b5389aa7ed77daa6ee141aa4ba25ea9f354cda9f351bea9dbbaafa960b275a94c43caa93d64f1a91dfff4a8fc3611a88c3ee1a88a1d88a855c303a82d1511a8205880a7b55ee0a798126da6e4c227a6b9e057a682262ea67bea80a6646f30a5f404bfa5dd8462a5b28cb1a5a410efa5363430a51cc68ca4e0dc78a4647bb4a42f1e65a415e2fca39288d6a38e626ea37a3db9a31bd42da30fa256a24de71ea24403efa1c9ba37a1b79a5ca153e9d0a148bf36
  | 6, 12 => 0xbcd471a4bcd07f40bcc23074bc956cabbbc1c53ebbb5610cbb847f5fbb6a6c29bb425d0fbb2941c7bae3eb25ba9e2218ba9604c4ba760891ba04a7adb9f439cab9be7655b9a966a8b9968a82b98a3089b9653685b94cf4ddb931e345b8fad399b8d08cf3b8a97675b8679c3bb82ebbd9b82a9571b7fc6b79b76d0ea6b72a1f13b708b8fdb7083d2cb6f23891b6ea188db65b39aeb533cdc0b5229a6db50388e3b501253cb4f22e93b4d4f304b4b878abb3e5f7adb3d0ece6b2d22bd3b2b22d38b275b11eb2642231b24d5a0cb24d19b7b22c2cf9b22337b7b20e9388b1bee536b16a4509b10b1c7cb0e5bad3b04c36d4b0141a89afa850a0af7a35b8aeaf73a4
  | 6, 13 => 0xc951183ac8897092c8396520c80f37eac7f8fea7c7d9c888c7bf8fd2c7b29091c7849e90c77aaa0fc7755d16c7697bcec74d1ea2c7401047c7227b3dc6cb0205c6a3f08ec6a173b7c6903264c629356bc60a7666c607d091c6064e03c5993c20c5761cd1c56c2a25c5231a5bc50211bfc4c6cfa4c4b04d8cc4acc54ec44d7d6dc3b3b1e9c3769d6cc32b8212c2d474bfc2c44a00c2c419b7c247e6cdc21cc1efc206fdf5c1df4642c1bf31eac191b661c10179fec0c50a43c0acfb09c072ccddc07085d2c01c56f9bff45877bff09b06bf7c50a7bf657f3cbf5e68cabf53aa4fbf0715b0bef5053abec16045be63b288be3ee67fbdba32f7bd36373fbcd93b6f
  | 6, 14 => 0xd757587dd72bc128d70d66a2d6c0ee67d67e8103d5f6adc5d5d34554d5a36463d58a8a63d4fd4f38d4df0812d4d1b38dd43c09f7d43a869fd42f64bed42cd49bd41e9489d3fbdd39d3ca8f6fd37422d2d325338bd2bb33c4d2746b7bd2555ac5d24da9f0d22a6399d229058ad1821633d16efec7d0ced859d094dab7d07bab05d03e1decd02ede41cf882324cf2bc269cf25d8b5cf2017becf04c4d1ced9e374ce176e7ccdf9d50bcde5d984cdd1de6ccda92b94cd8838eacd687b8bcd56adafcd4dd7decd399a63cd16893ccc2be02acc1b0ff5cc046ba7cbfb7665cb8f5d17cae4ef98ca9ffcf9ca81906eca62abceca53daeac9ba3b53c9683370c967d71f
  | 6, 15 => 0xe95faaf1e8e0fa4de8d62dd2e805f0bde75a88dee756925fe75275cfe750ae4de6f6f846e6d0311be614c5e8e60b1a2de5a31b3de55bf19ce520dacae5096338e508099ee3c99959e3386025e2f46f7ae2ea25e7e244c770e2091489e204ae8ee1576ba8e0c98468e0877e5be0687112e04b4372df48f503df4468d3df3a5626dee15d07debd2b5ade8c91d5de377536de34afe3de326f1bde26537fde129ca8ddf23f78ddf0ed09ddef4439dd893ef7dca3b192dc7bdfd7dc5ebb8adc496d0adbc88e73db9f50c6dad9b8acda6a8532da3ecbd9da14db38da11612cd93c8ac7d922ad33d8ec34a5d8e251aed8d79602d8be031fd8078597d7fb8f7bd7cd3507
  | 6, 16 => 0xf598a97af51fc91af51ee33bf51c47c3f4a3b4a2f4998b8ef44c7c60f3ccd4a1f3c7c120f3afbd40f3ae0ca7f3680c83f358ccf3f34e57b4f3211d2cf3181916f29d61bdf28d200cf28b6f30f2739a17f262fee5f2411edff19ea1f3f187f824f0ad7f10f0939f61f0884b8af0733ccaf069c8e2f04ed8fcf04c4bd7f01dcbc0effc3e8eefb7e551efb22faaef8bcdfbef5f6455eea13f70ee983d24ee289fceee2007deeddb106dedae2e3ced63a6e9ed552de4ed2150faed1a96a3ecb1adebec4ede85ec4582deec0dca4fec014438ebb11d6beb97799ceb8dba33eb6bcf7eeb473d75eb1048ebeaf3f912eaa71707ea63252aea484c04e9fabb05e9bc24ca
  | 6, 17 => 0xffed0496ffec1097ffca62b9ffac7beeff56d438ff190230fee72adafeabccaafe9cb331fe3e3619fe2d2417fe245a0efdc0e7dcfd93ab53fd9036bcfce1bbeefcd1cfbefc48bce7fbf440fcfbcd6803fb6d2ecffb4498f2fb42655efb0d569aface935afa76c52efa4b1321f9da85bcf94c4774f94acfaef94a7b64f8b9611ef8a4c5c6f86e0c57f86d3565f867215af824f50af805289ff78c0182f7629c57f704b136f6e5180ef69a73b0f66d9e4ff6405877f63f4529f60c8ba4f5dedc51
  | 7, 0 => 0x81475360812e9d208028ac807983db6074a9e190749dc20073325e006fa0fc206e0c14b06d1977a06d133fa06c39a8e0687481d0680e71e0674bcee0620bd3c0618093a0612365d05f6b71805eac085056eb7e505406a460533fba604ab1eb904715e160458ae070441dcb7043d33b9040a2ce203e0152903afd0810399aeab037a645a0371beab036514f10345af7c02e42d5302d338cd02d022a802bb630f0298e12a0295a90b028ca67a0262b71c02463e4702210919021f2246020181a201ff3ef501c750d801b60d1501a6da830181c74d015a517501539bcf011195e200bcc8890097d0320084b00c0048bc1c00161144001528ba0010041b0001bf79
  | 7, 1 => 0xdea00600de616750daeef0b0d44dc3b0d42ff1c0d37803a0d16ec7b0ceb4f190cd494d50cd3e9650cbb9b490cb2e1170c95bc360c93bc140c9328990c8a7e230c79b8d20c4d96010c11c00d0bd8f1a00ba8a9e60b70e1e80b66943c0b5d6d290b54099e0b3c43420b2837460b24a2690b0ab8450af1588d0accf95f0a9cd3050a96e8980a82b9610a668a080a51d1c70a4a18090a42aebf0a200d4a0a01adfb09e5203509c8d28f09a8b18809a86bcf0993718c09897a58097b206e097a53e009691cef09426d5e093db680093a66870931d26309309006090422d808e3b35808cb9ce108c78f8508c04d1d08a584ed089d8c4e088ec9d50882600e086df8bb
  | 7, 2 => 0x14c71e6b14c1c47914a98756149a4ea114641791144ddb3d1410a82113fda56313f3fba013ac2e7a139e8f96138bc72e134044b8133bd6551318adb51300569312a5b21f128e86e21238304e1221f70f1205153611c9fc5911ac345011abb5301194d57e1182c6e91158bc8d11500d461134c6be112e0729110fc78210f5763010d0e51c10b512b4109959ad10987933108dfb00106e2b611056c74b10562e9610391595101cf3100ffd599a0fee403c0fb89c5c0fb19ba80fb172a50f8f22d10f5e8c8c0f573c4f0f4cc8470f4449ac0ef660410edf48620edabba70ed4fd100ec14a8e0ebcc9260e876d810e86711a0e68f5ce0e5684bd0e53a0c90e171701
  | 7, 3 => 0x1b19bbc61aeb4d881ae777391adb9ef91acd25b31ac426e21aba23451a8db47d1a8c40601a74c2051a700ee01a57e9971a528cec1a4bbb151a30dd4d1a2741a61a21454a1a0397ba19ed676819df8ffe19ba77fe19b9c86819b45c2419996e071981400219813543196926bf191c880718f4e10a18da7e6718b26e2218a1f7771877b407187627b3186521c71864a273185a6271181c66fd17e2fc4e17dadb2a17d58bc317b09b261783d36c176d23721769b970173b2b2916f1fadc16a0d74d1682538b167ebc1d1669e48c1605706515ef008615dd810b15bf0bfb15adc8e51585bdc915613a26155737d015441b0915303b88151d51991515e26114df93dc
  | 7, 4 => 0x2176133c21701c68216845b421677a512146bae8213b829920f9197320dc7ec920d9601d20cb0c8a20b14afe2096603c2016bee32014b8841ff874121fea4f221fe205301fd1057c1fcef5c61fc3edc11faca7e11f9548cc1f4677561f1742f61edc361d1ed883611ec8cee61eab3bf91ea89fbe1ea65d111e835d671e82e74f1e6e87f31e6e6ef41e4df89f1e2098c81e0058df1dcb709a1d85b9e61d7fe65b1d64beba1d3625b71d1bc8901cc8338b1cbc6c011cb8e6d31ca861561c9476741c8311b51c711fd81c6d03511c54452b1c3192771c0377111c01b2da1bb5a1481bb028501ba767941b9b06e31b97141f1b88e5471b67bfdb1b5aa7ce1b50f3c4
  | 7, 5 => 0x2787b39d27872db92773e48627298cb726d8735f26bdfa95269d048526822a1b2662215c2651f780262615ab2613f6fd2607c43325fb5ca025cd7f4925be43c225bbaabe25b515bc25836aef257d279f2579079a2570de49254ab6f825492096253544ac2525ce5d25044d2724fce11724e19c2324e01f0f24bc32c924b5c5fe24b28a9424aacf5524a752462465f4e22461748c245634cc242a74e02405376e23efb98523e95a4623a12dde23128d822303807922ebe21122c0922a22afc1f522a39c5a22991da7227289a02254b62c223fc74c223769d3222383cc221bd38f22072a1f21ea349621e3ed0d21d64afc21c06e8b21a06acf218387ed217ea905
  | 7, 6 => 0x2ee7997c2ecd445d2ea3657f2ea07b222e93b2902e8a83252e8223a12e4fb54f2e1f778a2e176a562e0d38922e05bfc72df952922ddbe4da2dd5e4112d727c8c2d4ca52a2cfd4cb22cf366bf2cd48a3e2ccb91402cbfb75d2ca9b9262ca054372c9c3fd02c7739642c56f4bc2c3665772c1729ca2c13df762bd981bf2b55b7142b351a482b32ee6b2b3290202aeacc7c2ada82fe2ad2ef212ad101ba2abf74ef2aafe6892aa950482a8854e22a71985b2a6951e22a62b2842a20277c2a05c5f029ebfa5729ea1d382920d6ee28eae0ff28e8dcd028e13c0c28ddc17728b2e1ea289b697328997e9b2885da4d285eafc82841347c282e0aca282a545327f773d8
  | 7, 7 => 0x34aeaf24348ee9a33457b942344e166f341c5d50340e40b133ecdd8c33cc820933c1281c33b9b7a933b8069c339bda72338c9ad233725b2e3344a17a333fecef33266cac331102a833036e7132eeda0232ea982232dd0e3a32be679b32b0148932ac8e8132a7011732887c6f320e33a331f3ad763188d9d4316e6aac316e3c8731673d07315c3807311656bb3107d3ae3102835a30f8fd8130f28d1230ec4ec230d6eeee30d3ff1530c2219f30b123c5309aac2030563133304cf6a4301c9a44300ddcac2fe666d42fd90f922fa3dd342f775b232f487d702f2b863b2f27a1862f2664432f244e602f1482242f03ee1d2efe1d172ef590472ef39fb92eee210f
  | 7, 8 => 0x3ada7dae3ac40a993ac38fcc3aa0418d3a9deb413a8040e63a7a495e3a728eb63a69b24c3a6372fa3a5731083a123b9e39f7320a39d772b739c2e4c23970fb69395c8367394b5a233937de223928b26a391f6c3e390a721138f9f1d038f9c63438e99df938d12d8038c12eb93899b8e13872f2083864c6d4385a300737f131a537c08b4037b752b6378255a237394ce0371be0213701a1ab36fd231236d0862036bba0ba36948cac36936f6836817d763620a03035d91ad335b6dd36358f846f3582312935747c4035741658354fafed354c0f9d354adb58353ffe893532e67c351d3e3a35017f8434f6108234d3ac5d34d1c21a34d04f5c34c3851934b3dda7
  | 7, 9 => 0x41bf15a941be98b9418e8d714183d77f417604ab41553246414e7062413bc9074135f87b4133cc204101164340fd5c8940eb971d40e7045440d54bdf40d19f5740ccdda640c06580409a68f440826b974070448f40677ecd3fde8c5b3fc6f07c3faa646c3f4ff09c3f4bef103f36e8fe3f313b653ed723943ebdeb8c3e9d0e5c3e845f2a3e7f90f43e7737423e51fe3b3e4848ff3e435d163e294fff3e0301fa3deac13e3dd895033d964f053d8f133b3d60479d3d3209773d20eace3d1bf2473d084ce73ceaa2313c7bdb083c7923253c5cd0913c4b2c0a3c33c6be3c2f78233c2cf4da3c2865463bed95723b6137b13b58f2743b22fa393aefec363ae0775c
  | 7, 10 => 0x4852601f4821a6fa47ef23c5478d59814781f5234778ffe1473a6d9247308869471f490c46cfadf846a5aa93466217a9465486874646e00c462ee2104625c7c7461510404606945f45e428f445dd1c1545c9387e45b4731b459eb65d4591ff1b4569e2b34566e49145661be6453fb3d3451526ee44ded79a44d7578644d389bf44b0b53e44a2d48b446ec076446609b6445383ff4426bc56442397a6441595d643f9671443f8662a43e869fc43d0d33c43cf6b8543c6877f43bdd2474397165d437f917b436cd63943358d1543327a6c43174d544314ce3a42f9159c42ed00d2429bb6704295f63842797bb7424d62df424c735b421efd3341f305b641e403b9
  | 7, 11 => 0x4e38bd404e31041e4e2ff7f04e10be834e0533fd4df9f4364deb64974de987784dc38ab24da171e74d94c85c4d6e1b0c4d3751584d26bb934d1c2ed24cf6630a4cd3f7294cc3be474cc2d6d04cb7f0c94cb7d81e4cb54ce84c9ad3b34c55d7474c4172b64c36ac474c24813e4c1264334bef9b8c4bd65d2f4bc432324bb6a0f34bafb81c4b9779ef4b7eba714b5a26174b550f714b3476b54b237d8b4afcfe734aee95694ac0c02e4aacdde34aac3dc34a5fe4354a4690744a310bbf4a058ddf4a04c69849b03c2b498aeb904926b5104926880b4909972048df894f48bcb60a48b5303e48a0c9da489e7dbe4880087e4869a69c4861424c4860daab485d290d
  | 7, 12 => 0x5385f47e535b431e534c3a7b5321ec1752d27e1452a96c2e529c534852996d67528cf08452862178528577355271f78f52652dd5524b30b652368d01522087b852084b2c520551e451ff788351fb152a51db4f1a51d54e5151c45c5651ac9de2519e47455190737f516577965148472e51439bea5141b62e50fcb6f250f3ba8b5098253950909ff350890786508168075073a02550429db55028bc57501fecb150129a1d5011dd49500f9d4c4fddf10e4fb993734f968dac4f85907a4f5a6fd74f2d2da44f1c75a54f09552f4f064b1d4f05d74d4ef8dc934ee201a54ee10d1b4ed160d14ebdb7684eb8278b4eafe4014ea88e0a4ea2bd074e7f95ac4e7332bc
  | 7, 13 => 0x595bb8d4594b89205937a3815922ec46591f80e658e9a7b558e5b5ac58d6963f58c2ef5958bc646258849cff58814a3c5867afd658612ef15830b881580aba2258039e4a57d3c1c357c698e757a4b8c5578258d057238dd85718f8f75710d06857106ce85702d8b156ee1a7156ed834756b59cc556abf8c15679d0435676aba056713ef9566b826956661dac565d83fa565a3d77565742285618d38c5618a06b561314cb55fdc57d55fd7d2155af346c55784b9c55733494556da6c755533b6f5539a68b55316531550d90d455073dee54bb755d54b2151054acffc254920a80548cc5b55478803b54551f7e542a9fec53ed427d53dc75bd53b97ab25396465d
  | 7, 14 => 0x5fe1aeb85fded30d5fd758985fcd3a315f83829a5f687c825f66e6445f4c913f5f48864b5f0fe0325f0d19ab5ed571945ed1d7c75e88f3ec5e71f8f65e64bd3a5e5e18185e38bf355e34c80e5e0044cb5d4631575cff8ca15cf961705cf0a9455ceb59e05cb2738c5caba7035c85aa775c8048ac5c63e04e5c46243c5c4617e25bef74535be7e2d45be5fa8e5bb9c0fe5bb6bcf65b96d7675b60eb4b5b38b7205b26af105b212d615b1b4a615b10def85aedf30a5ae30a1b5ade90fb5aca5d735ac5d1195ac1f24f5ab5abb15aa92d0f5a9fbe915a97e7f35a910ab55a69bac65a656b815a5f46385a1effc55a0615b659f3bc1659d88513599d706c597840fb
  | 7, 15 => 0x6767de4a670bfc6166f87fdc66e7305866c4c6f166c18c7966c0728d66a3ea20667312616661719b66606e586653a3d9664bccff664adcf26640f86d6624a08365e93dc065af630c659a5792658f52d0657dcd85655c4e5a6555e603655258d66539ae46652dff2d64f39bb064a6aa8e64a08c946499d33464818a936459fc4764499c766430b85d63ae5c0963ac53e5639dc48f636d36a6632afeaa62fec6b962bc2e5c62adb27b6245d479623567bb61f7222a61f4fd6b61c7627361bfce0461b0ce8d618e74ac618359c86158bd67612af5566125e0e060fd5a8260e5b79460becb42606da59b605c2bfe603fd012602bde886013f4555ff7d54a5fef18d9
  | 7, 16 => 0x6cb058c66cabb9786c8189526c7449096c3ef1636c3d6c836c24c4ee6c0b2e346bf616126bee9c076bad69396ba0ff156b9ca6a46b92e0466b010c036afb3f026ad5748f6ad51fd36ac5e7666ac0491a6aaf47ce6aa33a2e6aa123026a6ad72f6a55e1356a161b426a0ced6c69dd4e6969c27d7569be6e3d699d81266991695b69904ec96986998d697c5b606952765469415288693e0e7b691e0169691cc0ba690ee37e68ff83c268ddca63689eda7668377a746821e50d681a14186814c4b167fda5b667f8c41b67e9fe8b67e20fe067d44f0c67c0882367bd3c8767bd1bc667adb0e367a5da86679b211f6799124b677efbbb677ecdb46773c1ad67729a9d
  | 7, 17 => 0x73b0c3c1739519307394462072fc5f3572db623972d95bf472c4b9af72c1e66372a6bec272a6417172a62222728261117261ed23722f6230721cf68871fe564e71fe46de71fae6db71e37b3771cee00e71c0bd1b71bccea571b483b471afb55271541dde7124adf07114f9d670e8ab9670dd06eb70db175f70c6591f704a659070322b677030f8c6702a355f6fef05cc6fd5c76f6fa45a446f7a8d556f658ee36f508a4a6f4597c26f21cbf56f0b2f436eec8df16edf7c9c6ed3404e6ec296556eac48236e991aae6e36e1126deaba066dc5812b6dbdca856db233bc6d5d19f86d2cf7b16d2bdfbf6d2479296d025b646cfba4ef6cfb97846cfa59176cb45539
  | 7, 18 => 0x7a453b297a1a3cad79fd2fbd79ef6f1079c53e607999a798795b686a790df74a78db4aa878d69b63789e7b0c789de8b6789d0a56788c2ff5786dfc59785ddb12784a37a4781ee0f37819384277dfd53c77dbdffd77d62f1f77c708b577c666a7779a8f9a776cef35773a9c7c772c349e772a6b0d771e700577026e9376d7a6a376b21c7076ad33d276a6eed27691306e768bd090768b955476832976767a2845763e9c9075fee2c375c3c69675ab5e6b75a2edc7759fc1c77590c5d17563827e753c1a057510f5ce74f8aee274df0af474d7cef374cc57067480d247747aa90c74653a047440f117743c0a8174391d8f7419a07b73ff5c9c73ddbece73b1da6a
  | 7, 19 => 0x819b4b08819ab9cc8147aab08128f3f380f8cbb080b18522808514b7806c43f7806943d1805199b480458e7c80231ba0800174f77ff8515e7ff79ad27ff196777ff0659e7feb50507fe707dc7fca39d47f9e142e7f8349fe7f5150ba7f34c9357f295a5c7f1dbf9e7f12c2df7ec9c7b37ec15c8f7ea0af847e9e811e7e7ba7e07e7211e27e5eb0787e151cff7de5e2f37dc7732a7da917f67d91ecac7d8920d07cf5c9777cb5e48e7c9f7e7c7c91203a7c85f1297c83cce07c2e85b57c1ebfe47bde17317bd8a2127bac4d1a7ba844317b7c8fb07b6a8e127b46cb957b43ed7d7b2ee3df7b103aa87b0dfe0b7ac3e1087a8fa28f7a6bf5b27a5ac6337a5716df
  | 7, 20 => 0x868b04e4867fb449866a6f8c865fd91e865f7def865c8e32865a602686519f6a864f2f8686453eb9860fc65285f6bca685eb68b785cf5b4385c3ded685b1d8b385a7cd0585a4cbd185a4a12685a3bc0f8574e55285721f6a8562cae28560270185437c80851b0f9a850b95fe84f3169584e9fccf84e9995984b95b2b84aa34ef84a52c198494ba2f8488c06e846d0fdb845b963e841e33b984135e9583f73f8a83ee054e83e19bc583df50ce83d6900c83cbd3c083bf71ac83b377ea83b31a7d839abc238387f4038369a80983665084835f684e83365d7083114e2f83000c1682da866382c9e5be82b59be6828f2ba3828b485b8277192481c812c2819c32b2
  | 7, 21 => 0x8c82d77a8c79a40d8c6c2dc88c6c29718c50b03d8c3afb688be58ad68bd6858c8bc366798bb47e078b90331e8b6a2f168b67488a8b3dce0b8b34a47b8b2f33b28b2d69678b277e8b8b0ab19f8addff2e8ac431318aadd7d88aa2abe88a720fed8a4b93f58a304b448a2ac2838a1656d289f0af2c89dd480289c7447a89c21aea89ae061d89a5d5a78952d794892fa4578928487388c3bb4f88be59ce88a97277888b0dc6888486d1887a6e298869664f883bf967881ee4ff87f6dc7087f329e787f2185f87e29fff87cdf41f87c248c387ba31dd87a82a1f8796e709874f8de9874a584a8746a1cb87299de487263362870c485c86bb989c869a895186945ef8
  | 7, 22 => 0x934ff48a934502029340ec7093384e8a9318279892ea23de92c580cd9296efa99295b5929277121392646ea3923784189231eb7391f0135a91ea244691e1923691b813ea90ccfe88907998f89073fc369073fab8906c05739033b524902dbcf6901b86269007e3a18ff96af68ff3586c8fcffd1f8fbfa2c28fb464b68faea48c8facd3798faa2cc78f8b65ae8f6f7fe28f69047f8f55072b8f4ddcde8f2f8aec8f1a9f138f006ca28ed3aa658ed0cc8d8ecc8e8d8ebec9e28ea204f78e97e38c8e64b5868e6302838e4b49138e3d634f8e3467d78e3270a98e26e5f78dfa8a278db72a9c8d9ebf6c8d9ceb668d8425078cdd34a38cbc9eed8cbb13f68c8d4e38
  | 7, 23 => 0x98c30bb098a4197098a2066198999b3d987780ca986f0e639836ef269825ead29804149497eea95497c9562f97b291b3979e957997843c88977f3c569773f4429754ba51974fe9e99735636497086f9f96e09d4d96d72ef996d0132196b9727496a9d51d9677bd2a964ecda795feb81b95e556da95d69c0595d6492b95cc8b04957a19a99553881e954d6df6954c91e4954a07bc951f691794e8795694d8f1f0949410e394818a609478e9069475b1e3946f5c0e94669d52943f95f29437159c9430c6869413414f93db5acd93d1892993c669ee93ba148c93a98caf9393fe43939314a6938b73e29389847c9381d39d937ec4bf937a22389378deda93593a8c
  | 7, 24 => 0x9dfaa0c39deb9d439dd975b99dcf7e389dc7e98f9da56a379da2dab39d9623759d5b790e9d4e037f9d3f16bb9d3e8f329d1ecbc39d1bdcb79d14bd429d020fbe9cf8b2539cf729b79cf485d69cd5fbe69c926e6c9c8ac0209c7c6d9a9c6d66999c31e4e49c2c0e949c0945a09bc07e1f9bb85e6a9bb392f69b9c0f759b9703f59b81d8f89b73afa39b4776929b2dce579b2678409b0132a19af3a5179aeb76b19ae041d49ad10a5e9abbbe959abae1599aac9e129a91b62d9a8d7d6a9a817b329a759f419a56ee569a3db8bf9a1dcd2a9a030f409996391b997a459a99613532995d02aa995097ba993f19229937be1a993636ee992e37e09909388398f5fe4c
  | 7, 25 => 0xa50cf57ca4f8a110a4b7b929a4b3720da4a016b1a49c6fdfa454cffda451de7ea42ac53aa4255465a406231da3ffb770a3db5ae4a3a86329a3a09916a375a935a3731f65a359e2d8a32d150fa2e8a51ca2ded25ea2d0bef4a28a69a4a26fa34ca241a4fda214873fa1e53f60a1d3aa3fa1c22db6a1607947a14a8c27a13bd84ba12496a4a10e7670a106323aa101dc92a0eca533a0b62e74a0b0d0eba093d74aa0855b69a07a6a93a05bb1f0a03d4760a01eb416a010042ba006866a9f813a2d9f65ca979f643e339f219ef39f1dec7a9ee7c6f89ecf60d39e6f30de9e59eb029e56811f9e4ff7719e454e899e33d4ec9e3074d79e2dbe589dfc23f69dfb7236
  | 7, 26 => 0xabb8bae8aba7945fab9fb80bab965149ab65e7feab627818ab49c28aab3f7d29ab2ca36dab0e0fa3aaf36980aadb85f3aaaa4cddaa98f8b4aa82d705aa7ba693aa519dc7aa0f9412a9faaec3a9c34916a9925c3da9907e58a98f4f02a9744f92a95eb75da930a090a90e0771a8e6f272a87daad0a85b9c23a84a90f6a84315e6a82e2574a7ff01ada7c7773da79f1c77a790a99ba78ae05ba76b4f4da75ecfa8a75d1072a75add60a751d461a743d37ca7352dc1a73369e3a721479da71daad5a6bea662a6bd7744a6ae84b7a697cd48a6768364a6464019a63f4fafa600dd48a5fc6fe3a5c927e6a5a62a98a5803f2aa56dc7a2a54714f0a53f8738a51841d6
  | 7, 27 => 0xb2a16f37b2a00218b274a0a9b24bb139b23ccd8fb2069b61b1f1e989b188cfc2b187c3e5b1838f47b176d427b165918ab132018fb1200722b0ecdc49b0e12fb9b0e0351cb0b3fbb9b0a709b0b08bf13bb03b1c5fb01e0bfbb0053cf0afec201eafeb2d17afd5efccafd30abdafa76b89af957413af82e6f1af7e5c2daf770d74af6a03a4af470c66af196d51aedd696eaeacd1bbae8466bdae61e737ae448bcfae3e33f2ae04ef61adff18beadee40ccaddc392fadcd7a96adc0b5f9adb6f100adb23f2dad9e7681ad88c7dcad5e09e2acbf819aac86f3eeac64da7bac5efcdbac52d070ac526cf0ac4fc60cac3c5989abfb59c2abd61055abc121e9abbac71a
  | 7, 28 => 0xb9720104b954389eb949a0e2b93a9098b9238bb6b9114bf3b8b4c543b88ec8b7b88759bbb86e349ab86b004fb8679c3bb8329afdb81852e2b802dc33b800ff14b7d3b0e4b7d2bcfab7aa7e56b7a8f6efb787d481b7825681b758a4ccb737b8cab732b815b73008afb72bfc32b7068388b6e2d1dcb6b74dc0b6b24b4fb60754e6b5ff4747b5e1844eb5b77e2ab57e1cc9b554a760b5449823b4f0c84ab4e02a7bb4d3a14db499ddf7b47bed3ab4734b87b46b6fb3b4660b32b4122ae2b4081b57b3cd29f0b35aefa8b3562109b34d471eb33dffa7b320141eb313de72b3129c5ab306768eb2f700ebb2f698f4b2ed23ebb2cca7dab2cbded0b2bb86c6b2a179de
  | 7, 29 => 0xc0c3705dc0b195f3c0a7fd53c09fd083c091d8acc08bbe84c08b5834c02871debfea1328bfc6f6c6bfb0bb14bf8fc338bf851e63bf7654e6bf7262babf581b4abf2940edbf174ebcbf1361a9bf12365abeee72e6bedf812ebeb770adbe9f0fa5be302c54be159bfbbe04ba19bdfcbc5bbdc4de85bdad5056bd801c7dbd63b217bd5c6ceabd4e8db2bd481cb7bd341396bd2dda18bcc7e982bca06b93bc9c44d0bc8cd216bc885194bc7e4ed6bc795ddbbc4e049dbc45963cbc33c8cabc1d1430bc038c81bbf2c6b6bbecc5edbbe6e79bbbc7133abb91fc45bb6bf353bb3c1f44ba97e60bba6ddb7aba49ebecb9fd1a70b9e5e246b9ca7d3ab985498cb9852ceb
  | 7, 30 => 0xc77e063ac775e74ec75da8f3c73fbf3ec72a8082c722c4afc7049024c6f1b55ac6ca0f67c6b20031c6af14d6c686c8f2c673f56fc6357f08c62aab9ec5f87b2fc5d82793c5ce3492c5c197f6c58dfe2bc5825014c56e8ff7c5502ebcc5481b76c532c1fdc52c1dadc504e21bc4f17c22c4e571b1c4d489a9c4b85152c4828b8bc45b15b3c449940cc43bc065c406c3f6c3f570d6c37633d5c32e9a76c319e2a8c3011f51c2c6e57ec2a488fec2742114c26e9b1ec23764e3c224bb64c20df43dc1e67121c1d9b175c18ac36bc172e78ac157bd32c1522c87c1438dfbc13dbec6c11b76cfc11a504dc11499b9c10d84cbc10adb92c105920dc0df4715c0c437da
  | 7, 31 => 0xce846d20ce777943ce6b659dce6b0b63ce13228fce07748ecdfbffc3cdefb0f9cdc26d72cd813366cd66305ecd3f927ecd330f57cd20c72bcd18a10accffafb3ccd81dccccc52a17cc924b33cc7d1510cc7a28d9cc684041cc4e89a5cc32a41fcc2a050dcc1d501fcc170221cc1168e4cbef33dacbe8bc9bcb76685acb6cc003cb349801caea07e8cae7dc61caac0d7dca6dbb23ca537f57ca4c937eca04774eca011952c9f3d846c9c932d0c974095fc93615f1c8f98b0cc8e2cba9c8dd3f94c8d9d8abc8d5c14ec8a57c1ec8897092c87d6749c87c4895c854f1bac840604cc8357a45c832d664c8144c74c808bf5dc7e84179c7e69b45c7d4609cc7c6f986
  | 7, 32 => 0xd4a6262ed476c93dd4468e80d43a869fd430d163d40806fed3e45aa5d3d9f511d3ca8f6fd3c5c492d3c51035d3a8e0f7d39bfbb1d35e178cd347bebcd3265b1ad2f274dfd2d4b27bd2d200f6d2b65212d2a25092d28c47b6d281ea23d257e8b9d24a03a1d21a4e1cd1d4b423d1cce4d6d1aafba8d1a2bfbed1967357d16ca0bed132554dd130e37ad113e0a9d10ff778d10ba971d0f8af51d0ee4d22d0eb3043d0cb6bfed0c255dcd068c94ad062548ed06121bed05844a8d0523ab0d036f19ed01ff44acffac402cff2d151cfed907acfd785f5cfbaf8aacfb93b24cf73c5f6cf355582cef2fa75cee27a34cedaf033ceb74facceb14ad0cea6c849ce87419d
  | 7, 33 => 0xda1a3f7eda03323cd9ff41f1d9fde2d5d9fa4268d9edc432d9e72c21d9e0ee8ed9acb6abd96b5e00d959f241d9109240d90dd3c8d9046a3fd8c3bfbfd8b63777d8ac13ecd89c90c3d88d0844d8547699d80be5c6d8078597d7fb8f7bd7fb84bcd7f82372d7f17e9ad7f0e012d7eac8bdd7d12babd7c3a15ed7b8ce6bd7a22de9d79a1cd0d7806269d774e66cd75e2dead73f0427d734ab98d70d9e6ad6e7a459d6e2b88bd6dd4b10d6cc8efcd6aecd92d6a04de8d69eb6ddd6741049d6683848d631ba0ed61a4d78d5e6dcbdd5e64755d5b41e40d5ab43d9d558a97bd5443201d51f7162d4f26931d4f171c4d4e3be7bd4dfb9a3d4cf5e84d4c51439d4a673f0
  | 7, 34 => 0xe00de424e00dbdb6dfce52b2dfa83d6ddf99d6a4df8df90ddf8942cadf739b43df705132df604d6adf382235df19dbf9df039b99deeb28eddee4c313deb1fadbdeb0d72fdea260c9de9849e3de8a8201de83f433de54f0b0de53bb01de49630fde3f5106de3703a0de2a09ecddea6151dd22f5f6dd076004dd06e3d7dcf66048dcf0d390dcc898cddc9fdce0dc9865f2dc8e32f7dc5cb19edc46d9ccdc1cc0e6dc15be7adc0b8b92dbff3966dbdc8959dba270bddb9bd890db8f26fcdb873ec1db24685edaf3b57ddaf02c62dae3d806dadbdb6bdad3c4a1dac314b1dac1377fdab41f72daa7b70ada9e200cda7c2b47da61dd2cda35169dda2fc246da211020
  | 7, 35 => 0xe885de1ce881f5cbe87a4e92e87487cde85a7ff3e843adcfe7deeac6e7bd6f55e7baf5ffe78f22d7e75621b1e7253829e71705cde6f3b19ae6ed781be6d3c175e6b6f618e689499ee63dafc2e6371234e6334511e5f2c308e542f83be5281812e51e8298e4c88117e4a63fcce48f5f95e46f7636e437c9cfe415aa6de414a759e40bfd58e405ac2be398d376e38f2d78e36d0c67e368e5ffe2f73a11e2e802f5e2deeb6ee2d452cfe2d1c9bae2a3a791e27552aee247098be221226ae2203660e1fd13fee1f74cd8e1f35799e1e4d452e1acba96e194e607e16490aee11162d4e0f74a87e0d36f7fe0881446e05f096ce04d6edde03f75cae0165a5fe00f3e87
  | 7, 36 => 0xee3b7731ee2e8df6ee12c54dee091011ee0296c1ee026a45edf34286edf00c4ced7dc820ed7b3b92ed6973f8ed53f630ed454e83ed1d96d0ed1c0faeed09f100ecf958ccecf524f4ecf44026ecde4c59ecb24acbec99ef6dec540acdec489e51ec452fadec40b45cec3fca8cec306a44ec1d97a3ec192f01ec0546f3ebe840e4ebe60585ebaa2132eba52384eb6d571aeb5aa787eb584f55eb576e8feb406b8feb222eefeb10434cea9c8c53ea8c07c4ea51b237ea4107f8ea31a50cea2a795ee9d791d3e9d302b0e9bfc200e9942c9ce992187de984f115e94bd022e93b0ce9e935373ae915f6bce90c08aee8e13f4fe8cb3923e8c0469be8bab8e2e8b32ee1
  | 7, 37 => 0xf47849c7f4782ca3f4567f9ef4211c37f41c0488f3fd03d9f3ee0630f3eb797df3c25075f3b130e6f391f779f38d6f6cf3733036f36d449cf3181916f2e7271ff2e0c010f2df8832f2d5a96bf2d187a3f280ddebf27b317ef25261f5f1dfc445f16df488f1411580f136cbbdf1327997f1267429f11de759f1167821f1003673f100029ef0d31038f0c4f169f0c49457f0baa007f0b46d5ff0aa7ab3f0a4ef4bf0a000a7f09b91cef0939f61f091b573f06fce5ff0640af3f04f03a7f047ce9cf041bfecf0296f4defee9e1aefedb01def9e2f1eef8bcdfbef7db586ef0b74aaeede5f57eeb92effee848777ee803053ee7eb29eee6d2563ee576d3cee3f6fdf
  | 7, 38 => 0xfb2abd33fb185e60faf455a0fac3d065fab0dfb1faa3a2ccfa9cc423fa7457def9f9b931f9c5a654f9c5922bf9c44b15f9bbe27ff9b38880f94b341ff945d598f93c4d6af93a5051f91c22e6f9158fc7f9042433f8de9fadf8c68978f8aedb32f883a775f880c6d4f861dd4cf848f742f82e5cddf821a1bdf7dd5dcff7c46fa3f782419cf7813a1af7717167f7712f20f768559bf75ba0adf75b3d8ef72d6c32f6fb910ff6f4ac3ff6f4507cf6e10719f6d56233f6b5bc52f68e4a3df66671a5f644b462f5e05daef5b4f1e4f57ec026f574dc78f54f98ecf53d07daf52b5c6af4f73e89f4dba8cdf4d2a7daf4d0f0ecf4c930adf4b303e2f4abfe94f4857ffd
  | 7, 39 => 0xfffea3a6ffb3ea6bff949e93ff86098aff46578cff424114ff3a2dc7fec43b3efea4321afe971ab2fe7e7e7afe6aa313fe64aba8fe554becfe42c9bdfe24198cfe0dd74efe029c7cfdfd4d15fdf806f5fdee75b8fdb57673fda1edb3fd9f70e9fd93ab53fd68b427fd676c26fd5c799efd106000fcafb956fcaa14ddfc8c7284fc8bca0cfc7569ebfc752bd3fc212756fc20dd5afc17f959fc019be2fc00886dfbfa800afb9c1d90fb945e59fb863f8afb84f944fb793a90fb6d2ecffb50f6a5fb3e6e67fb31eed1
  | 8, 0 => 0x15dadce1159b56a6155b070714f312d414755aa7147387c8141f8fdd141724b913b478a2133606d9131d3b5412d88d1712cd7365128177ed126ac74e122bc8a911f546a611b6e00f111d5c6110eee49c10dfc44d10af5719108a8de8106602d20f970d4b0f52f7e70f1c517e0ecd7e060eb2ba8a0e9187990de1f81f0db3a33c0d4c5b2b0d359d660d31a8270d2e3d660d2c2e290cda57470cd4669f0c041eab0b8bbf6b0b54aaed0b198ec00af1fed60ae68dfb0a9f6c0309efeca509d69a7108cb2a35082f241e07f0d02407a3890607852a5a07540f0806940e5505c078cc05a02dba0544cdf6052b8f9904e56c620402104d03e5727601737d8800f26ece
  | 8, 1 => 0x293de1852900b4f728a5bcb4289aca2c27a4a978273fec70268e2ccc25029ba3250036df24f1d90e24ba3ed62492319723fc0e4423d4986c22f2b3902232fccd2209c14921f40ce021b4474221a9023c2136416c20bd10b42085ba6f2019f95b1fbe639e1f96edc61f505e561f28e87e1eb180c41eaec2be1dbf2e791da0f8bb1d43fbd41d42c60e1d22f2e51cc1ea541c8d2d2f1c7f660e1c1160c61c02e4e51b9b06e31b54b30e1b36540e1ad3e37a1a6beff41a51558f1a3039c419c2d80519b15e6819959b0d196926bf194d07b41917953718bc18ae1867ad1418035660179ba5681773f9151741648716ff67ae16c885cc167ebc1d167506e1164e93da
  | 8, 2 => 0x440fed9243fdcee443ee7c4343cb0728436b49e5435ab78b434d744142ed440f42a809fe424b4c7341a8351a414c634940fd5c8940ec1973409f8ab440826b97400015073fd89f2f3fc0243e3f521ef63f1911403eca17bc3eb72f933e0da1cd3d9f9c853d9cd9ed3d41059b3d0bb5b13d084ce73ce7d84a3cc117773bcc4b8e3b9517d93a9cdd1a3a1aa6c2387f886f37a1d1e4376a4f6936aa157736209e1535db239333dbc03533ac494933513a6032db8bcc3265f79931c32ec331b30d7c315f0dca313507a630797d6f3069bd2d3002663c2ff1212a2eb8b4e82ea7d59d2e84000a2dbb214e2cf45da32c8995d12b5379482aa950482a9cb8fe2a5066c5
  | 8, 3 => 0x60c081b760965ffb608a602b603fd01260364b426001d5a75fecffb25ebd6c475e4f53365e471a635c5597f65b8b47325b7badac5b1760205ab5abb15a9a33625a448281595bb8d459428c4e57c46348572b3dcc567ab1f455fdc57d55e7a0d6555e780a552f3dc75400b90d53fc1e2653d9433553ad13b65325690852d41b9452b2351451a2f1b55123e0195111b38450c1bb7d50ba5f8b4fed6a864fc5f4ae4f01e97c4dcff4e94d476b1d4d2885244cfebf194cae6cf64c8d80f44be20cd84bba97004b550f714b43cfa04b36c4a04b0d46544a93910d49c137dd48a30f4847f73761479295b946f3f1d646d95771455fb1d04541e848452bb7f644333198
  | 8, 4 => 0x7414985b740279ad73f742fa739f2b397391a15173793d24733d13567278be20724ff73c71e3fb2171801e44712a2db970dd06eb7082196870227bd66fef2b266f9675c96f36b6b86f321f156ea16f056e3ca8b56d97aec66d5d4dc16d42739e6d16df326ce0bd3b6cd46e566bf2d3266be3cd786b58cb236af4746f6aeac5db6a866f276a75398c6a314b076a20792e69fc3c1a6999900369904ec96986998d69415288690b818467360e8c6722ad006716b473664b1a3365be917465a802da655be55d65508c2c64ede0156448c29f6438425e6430b85d63ff7f4763e020e463d8096f620d6f8d61fe340661d2dd3a61b0ce8d619f6a456131850560f5b642
  | 8, 5 => 0x881c49d687a84624877f470c868841c18646d6de861a5c81860042dd85e77d9d85cf5b4385a3bc0f859d96c6857f3777855c72848544664484d0ab2d84613cd48402ce3784013fe783c2ed8d836a9b7e83490ab082fc9636824f20f6824ebd7681f4635f81a9d2f781a2fbbd819592b6813bcdaf8124f5e7811ec7de81127705810644fc8077f71980067e947f2d59fd7ed5e67c7dd7bdf57dc3c7c37db0481d7d57e2b57b9abeb87b4367897af98ef17ae964887ab727867a98c0657a076bf279fc07f67937382478e4f5a278d7caf17834b398779b444e770282c076e1ad9c7663a7c675b7bbb075a33707759045d874e1c74f749a204b745985b3742c1b03
  | 8, 6 => 0xa0bdc985a07a6a939f9b20929f36c9de9e34edaf9de491ff9ddb52d89dc6e8679d717a869cee05e09c4dfd449c26fc249bca85189b87d20b9b4c7f429b237b579a8d182a9a80d3c49a02cdee9a00e6e3999e3acc99661cd89839f57d9825ead297eea95497a2ad88977c745d97181da9964fc4fc95ed985c95b97c50959b5dd2958aec45956af0e495546bd094dbd1b494213f909406f9df935864a69353153f93080b4c928a0576923c767591ffdd0791e23aae917f8e9790943691903af60b8f0950aa8e6a85208e3118c78dbf9f568d8425078d4f66ca8d29a2818ca877188c0b847c8b9a7c8c8b3625d88ac1d32889941c668911bc2488c8f86088a3b6dc
  | 8, 7 => 0xb93140c9b8db3bf4b806c79fb800f691b7f96484b7acf0edb7aa7e56b7794bf6b6b375dab5ec2866b5e0fc76b5611d4db535655eb51da5ecb3ef6d88b3c7f7b0b399a266b1f1f8aeb1d8d9dfb19e29acb1838f47b0bd8805b0b06ff8b0316723afe37ca7af99e6ccaf8e44b8af359018af0a244eae6ff2a8ae08364cadcd7c31ada97aa9ad066350acd99b96aba7945fab858806ab75d046aa7319c3aa6baa8ba9ffad1da99d0106a96bd003a9536d8da92e1f67a906a98fa8fdcabba8dc75baa6ea9da8a64e8b36a643b4c5a61c3eeda5ef21d7a54e664ba4c92733a3dc3944a3bebdf8a3ac4ce7a304b735a2729855a1eb8460a1cf80fca1a94993a184c90d
  | 8, 8 => 0xceca0d03ce63f497ce26f5aace16f6e3cdef810bcddc3d11cdc8ba32cd52d7cdcccd458fcca5cfb7cb884e68cad7f953ca965058ca93785dca8c625dca5896e9ca261786ca1e5d15c9ad816cc98e47ffc972257ac92fe007c9123a57c90dcec6c8bac5fac840604cc832d664c7abb727c77d5d96c74aa3c2c6dc9e7ac6b20031c66c1ee5c6457565c629c73fc5eaeea0c5742e9cc5547d17c52d073fc492f2f4c47d69b0c3d7ebcbc3753fb4c33bcbb0c2157f87c169a7a0c1522335c0edcc81c08ae272c088584ac026c9e4bf75efa6be769f18be2c3e52bdf9dc12bd541193bc41653bbbb7e986bb553d6fba11faf3b9fd1a70b981579cb9653685b940c30c
  | 8, 9 => 0xeac36ef1eaa4dc92ea5d0618e9430aa7e8a202a5e892c0b4e78c552be7311744e72b167be7125d9fe6a45857e6918e0be6527f1ce5685c65e5563db7e4ee680be3a3bb46e3412cc1e33f4fa2e286305de2760958e1f09bdde1c02f6ee0b0bd65e042b81de03fa7b4df0b1436deae0fc1de7c5035de355179de139a83de0af868ddb2f137ddae2572dd44ebefdbff73e2db5c5c89dabcacbbda8a437ada70651bda067d68da025fd3d9e2caf7d99ad6ebd97c8480d963f390d7fdd228d7c1c93cd7a32b09d753c3f4d71460e3d6a4388cd58f793dd519e096d5053b33d3f12e28d358ca24d304bc80d277431ed271ba71d23eabb7d20f18d0d118e234cff609b7
  | 8, 10 => 0xff89d50dff652815ff257e59ff18459ffee73185feceb7ccfe87aae0fe64aba8fe09dc14fdf4a2a0fd1304b1fcd4c3e5fc4e4806fba0a51cfb8cf931fb25dc2ffb1f7172fabb6945fab21684f9ef9b5ef98cef47f8437cc5f8037aa5f779aaaaf6b22f67f6b00b97f63e7977f542c7dcf4c886ecf4643038f42e45c1f3c7c4c5f3c7c120f36e4cfcf2dc4118f29bf981f1de1c4af1af9c79f179c596f13196a3f10c8520f08e7f4af0715766f071128bef2e4d3deee28738eecba126ee3f6fdfee18b783edacebaced71f1d3ed03ec8becf3ebfdeccf062fec85e6b5ec663512ec58a0dbec43e29bec01c0ebebe13684eb7d2b56eb500845eb1c83beeace13c6
  | 8, 11 => 0xfffdfc59
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034c708d5a6c68acfd0c0a94172ba47a138b749d50ab40748eeb158ad0fa4234630a0e187958302b3d677cbd18269904ec962a89ff75d017f515b40b6ca4e31041e46d9577144efaef6448b58423f5575473ef2c9303ba453601957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2828618860000460c5028c0c00c0a908298100118154c0303003128601c6000006914314c0c000d29286180001183140e303003188a18a6060062114314c0fb22002c20a0060514520c540300312861886000050514314c0fb26002c60a01800000000000600000000000080026514300c03b24002c40a01f64c8058c9403000006aa08409d810416101000000029a821020018d5250c3000000000000011d82041620100c00001900510280000048c8205000000000000f416250c311001b80d292862000000000000001
  | 1 => 0x1b0408246060030016304c0c0000000010820000002812202001b0208806000062501028c0c000100c0718000181314c8303003026a08260000464c5310c000000000050820000000081104002304080460600264d4008c0c0000128829010005930002303000324a01c606000080a048c0c00c29900118180000521052020018a409906060000000000000000000009082000400584130000328408246060060114314c0c00c4a18609800011831402303ec9880b18a80000460c5320c0fb26002c60a0000000000c8105
  | 2 => 0x18a4a01c6060000090008808006298809180000002048020200318828046000000115038800004c82807181800590500e3000020a0301c6000000000410410000d282641818000005905202002320b0826000000041310800000a828031800001a31412303002322a01c6000031505310c00006098009180000004540a2020018a050246060020402038c0c006402c62981801883540230300000861884000036416414c00006281c091818011935002303000002a81440400000060388000020880071800005935002303
  | 3 => 0x82a10404000000000000c0084a9086981800410180e30000000a2a104040002816314c0c006402c64981800d8104023000012a4a00460600354d4008c0c00c2a02031800000002802202000004a02440400000d5420808000022862901801813140230300000840144040000000420408000d0aa601818018532012303001b20b082600006254c414c000062882621800000000000002003288281c600000180e048c00006c88207180000c532002303000000000001200464c8028c0c000001c091000000024081202
  | 4 => 0x2320b18a6060020548304c0c008a9a84098180119314023000030a640146060036481200c0c00a2902641818000a03812303001aa62814606000010c038800004098a401818018131006300000008282440400324c8048c0c00000000508100000310022000000082814404005054c424c0c000d1a8209800001a454c430000292a418a6060000016414800008c10240181800000000210a002286a0826000000816314c0c008a02c62981801181040e30000000489204040065041048c00000101c091800011915002300
  | 5 => 0x32a620046000031514204c0c000c8a801180000c1104c0300003188a882600000001624080800002286010000184354023000030a6080c60000000c004880000c620a031800014153105300001b0408146060031402038c0c00a0a8062981800c531002300000000b08240000464c8008c0c002081c09180000c50280e303003284081c6060030505300c0000c628282980001943148130300182600146060000105008808004082c40181800593000a303003188481460600001452408080040804051818000020412202
  | 6 => 0x1aa6a00c6000063109008c0c00001a8209000000031012200000b20b102606000014c41480000000000308200141501093030002a0a01460600264d4008c000060980091818005930012303002320b1026060020402048c0c000d22a641818018535081303001020b18a6060036416424c0c000022840901000c53200a3030018a6a90260600000020288080020880091800005905909303001024001c6060046041018c00000000407100001190080e300001aa8a1026060000000028428008a9a8209800018131012300
  | 7 => 0x230208046000000002048808006c90207181800c0058c1300001aa6a08260000304d4204c0c006299009181800c52040e303003282081c6000045481320c0c00002a04090100181520c530300000001202040031402028c0c000021284101001182040e30300082a21826000026414028c0c000000007085000005050820200082030246000000015420808008a29062981800d820402303003288481c60600460d5104c00008ca98829800009931006300001b2208246000036416204c0c0000102051010015831509303
  | 8 => 0x1b0208246000046081028c0c00c09900918180181314c43000032a640046060046541314c0c00c621240981801050080e300000b26a00460000001053108000001014071818000201812300002306a9026060031402048c0c00649900118180141058c53030028220988600000014d240808004c988091800018142402303003188a9026060060545320c0c0020a0a201800001a504c4300000008292040400650c5048c0c000028282901001190080630000282829886000036041018c0000c0990051818000000812200
  | 9 => 0x31a8281c6000046041100c00000002c40901800001500e2000012a8298860000314d5028c0c000101c091818001a514c8303000aa2a00460000354d4008c0000001a803100000d53500a303001b04090060600464c4018c00004c82c20980001813140e303003026a1026060000101400808000008260100000593500a3030020aa221a60000624c1028c0c00001a8011000000045002202000820101c600000005540080800629020518180000000c4109001000b1026060060505008c000000210011010008120012303
  | 10 => 0x8201024600006150d018c00008c28262981800993100230000000408044040046441100c00004081c09181800003100620000000090144040000150024808008c18a4098180000430c1200003026281460600354d4204c0c00629a8409818004105840300000820100c60000068d4204c0c008c9a8011800011435081303002324090060600654c5204c0c00c098a0118000185304c030000102a0212606002040a038c0c006c9020918180095104c43000018a408246060032481320c0c000c8a8071800010500806300
  | 11 => 0x90044040035514104c000060a28409818018c41441300001826000c60000604c9008c0c000018a6210000189304c03030020a6a08260000204c5008c0c000d298829800010d53105300002324081c606002040a048c0c0000120051010014d53105300001b2208806000031016314c0000609a82098000115104c4300000b20a00c6000010014018c00008aa0a6218000181324c830300302628246060006494008c0c000002c8410100000504c420000182409806060015481300c0c000010264101800c545481303
  | 12 => 0x7024406000000a04880c000022a64101800000000e1000000020880400000014830480c00001800510180000454c42000000062804406000000202880c0000000848810000025402202000006080c400000014131480c000028282900000004240e203000008a8044000000114104800000018a05101800003150920300000a621240600000c532080c0000192051018000020480203000006a80c4000000002018800000000009081000000181220000000829024040050481320c0c008c98801180001191040e300
  | 13 => 0x64900406000011510480000001000910180000415012020000062824406000014032480c0000182071000000031501203000006281c400000000a03880c000002a0510180000000081020000000004204000010503880000000004088100000304c02030000001024406000001631480c00000008008100000350812030000064024406000008104880c000019264101800000500a203000008081c406000010d02880c000020a01100000000080e203000000a01c4060000014038800000012a011018000025002203
  | 14 => 0xa418a40600000c102880c000021a07100000002000a20200000648244060000041038800000000062080000003540a2030000040814406000014142480c0000202051018000045081203000006098040000000410488000000080091000000035402203000000b08040000000002444080000100051018000052101203000008a98a4000000000300400000022a011018000030441200000006281c406000011530080c00000008288100000058c92030000086804406000005530080c0000028031000000035481203
  | 15 => 0x8a880400000014532080c000018a649018000043505200000000b212406000010002880800001280110100000154c020000000a098a4000000101048808000018a60901800001000e200000008a81440600000c100880c000021205101800004548020300000600044060000144434800000012a60101800004140620000000a4a0a40400000c900880c000022a60901800003544120000000a099040600000c004880c000021a011000000031481203000006a900406000004100880000001820910000000414c1200
  | 16 => 0x60804400000010d20480c0000280829000000030481203000008081c4000000000008400000002a031000000010406200000006081c406000008000880c0000228051010000045481203000006a014406000008103880c000002c869018000040441200000008a98a406000014042480c000002c809000000045406200000008080440000000c104880c000022a011010000000080102000004a01c406000011532480c000018a031000000015402200000006a00440600000c800880c000012a621000000020402203
  | 17 => 0x24200000010920480c000021209101000005250120300000200044000000101018800000000080881000002000e203000000000c20000000c543480c0000290869018000043509203000000021820000001404148080000280869000000005880203000006000c400000000000002800000a8011000000041509202000000a014404000008130080c00002020510100000058c1200000002000c40000000c520080c0000192071018000031412200000006490240600000164348000000190051018000042402203
  | 18 => 0x8298a4000000101008808000028a86900000000010d100000006280440000000814208080000280869018000040002202000006a8804000000015028808000021205101000003540220000000a2982400000001640480c0000000640818000041440200000000b182406000014440480000000280910100000500c5203000008a980400000010510480000000000488100000524c52030000040004404000010100880c000021a07101800005150120000000a09924060000144304800000021a0310000000058c5200
  | 19 => 0x20a200000000020440c00000006288180000000401000000000212206000000002840c00000006088180000000c01030000000202200000000003840c00000006488180000001011030000000024206000000000840c000000020880000000010d103000000018a200000010900880800001000910100000000c11000000000022204000014930480c000020a40101000003144020000000a018a40000000c5104800000021a20900000004048120300000a6a0a40000000c0008800000020a6010000000454c1200
  | 20 => 0x80103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2000000040000000
  | 5, 0 => 0x241404c1203400024110400f000090380d0300002c00028090200700000018000140400c00
  | 5, 1 => 0x101b018100001d02c14030200001f00c1e0001d0701b0301a00c090640a06017058000541100009
  | 5, 2 => 0x1d0980f09411090230180d0001b0000d06c000881204c1b0240005000084100000e05406
  | 6, 0 => 0xec2b0e8390e0000dc00000350d8350d03303c320c43003c2f0b8000b42a0b02b0a82903c2800027
  | 6, 1 => 0x14c521445013c4e1340f1300312c4a0a4490004811c460d43f1143b11043108411003f0f83d0f029
  | 6, 2 => 0x168651900f000630d0620f4611805f0c45e1740f0f45c1705b0f45a16400040580f4571585515054
  | 6, 3 => 0xf47d060291f00f1ec7a1e4780d0771d8751d0731c87101c091c0091bc6e1b46c1ac6a1a46819c66
  | 6, 4 => 0x2348c22c8a03c89220610f487218072146a0d43d0d0840b80020c1d03c1e15882204800c8291fc7e
  | 6, 5 => 0x40000f49c2543526c9a264980a8971ec3d258951309424c9316072000922449000c8923c0f23843
  | 6, 6 => 0x258a52b003000ab2a8a90d4662a0a7298a52900f03ca3288a1000422809f03c3503c352784b1589d
  | 6, 7 => 0x3c12150002dc29134000e4b603c890a4032d4b42cc500f4b22c4582c0772bc762b8330d0ad0003d
  | 6, 8 => 0x314c40000003c350a8c3308c10f04c30000078bf2f83d1ccbd0008f2f0a62ecba18c5810c342e4b8
  | 6, 9 => 0x184d00a89e0c45e33c973384900028334723303d00ca601ccb19cc71b4ca324563203431c033186c
  | 6, 10 => 0x114dc0d49f01cc836cab1cc353684034c3d364d835c0028cd60a4d5350000f48f34c9527cd2290d1
  | 6, 11 => 0xf42a3a4e83880f39ce6394850f4660f4e438c00388b3204930a8e12d43b0fc03110e037cde37400
  | 6, 12 => 0x3d42a000f43c0f300c1027cf1218963c8f100c2c3c03d0a8ef3b8ed0d4ec1bce83ac352c8ea17c42
  | 6, 13 => 0xd4000f47903c633fcd43f8673f4120d00f0d4fc03c003ec033e8f9344f83dc00308102c4103d810
  | 6, 14 => 0x21c2a108da0a5073dc35418003300f208000a5050f4b803d0440d0203c2a001011647d4003d0b489
  | 6, 15 => 0x43c1c184980fcc50a8911240f000423f90e434d6430923003d060c42246642c583650a3640042508
  | 6, 16 => 0x464ed461174591527c3503d1423c0018c0044c10448034440700cf73342912c223c0c90a8104403d
  | 6, 17 => 0x184580b1212ed1e3e5202046218c3547c0f47879474ae0f4294711b00cf229429468f10d04829ccd
  | 6, 18 => 0x18400498f54b4241bc004192c4acca4a8d94a5230003503d2800d274983d219254909600d2348920
  | 6, 19 => 0x4cc98000f13d1354d0c71b9332546a0d4923b097170db4c931210541043d4c0db11c1c0012f03d2e
  | 6, 20 => 0x2588a29c352900034d3c26cd74ec22000d50f03d0b4030413a024d94e5380a41e339044dd3607003
  | 6, 21 => 0x500002c8004b007434962c4f14fc3d0013e4f4300d08f0a49f378030ac07314342940f1fc2b47912
  | 6, 22 => 0x3bc0700027520e00000324d4716ce844c3d0012e5183e514295107f1fce239c3d50c0f3714250410
  | 6, 23 => 0x31c00540d13dc0f15424320005314f4194e2980f2d4f00a94d5302701c033654b0f4485285645149
  | 6, 24 => 0xc0003513a1b5551a052190f435c07001021b03d55012168074055316552338073fc7e3315116488
  | 6, 25 => 0x3dca21f8030003d0d4323080355cb90d00f0b95618ce0170de1a07a0d4d90a40003ca629846198d5
  | 6, 26 => 0xa410578815755c53061444e8000ec0e44122d5b1505b00088000e25680039d590d5580ac100f403
  | 6, 27 => 0xa9660d56536921591630016214d0b121615800f00d5f0d41010c3d0a4673151500c71000f20f410
  | 6, 28 => 0x5a43d2a0620400f00d1e404593a56847c883e4730a8a8534100411d59c0046c2a23c4c024350d535
  | 6, 29 => 0x3148f0d03d34c00190f400041374fe0a56a1dc001d8780a923140291a0ca03c3d0d46b2b0354807f
  | 6, 30 => 0x496d340e9498030002a4442b4ccc529934108345b012204001840f110030d056210034c56b23000
  | 6, 31 => 0x4393e5d4004149e00d050011b0d48503c675d00027973121720f5715c112454635bc294ac3d4e56e
  | 6, 32 => 0x480880cc6848cae0d4000f83503c3300066210ab168ca0f4291a00f1011d1142201c292aca33645d
  | 6, 33 => 0x36c07000355e83d5e5781f97709c3d39856000b52cd76121381c4ac1ec073640f2200f0d0b34b072
  | 6, 34 => 0xb0106080347cec4e93801d81365336017f3d0595f85c001345f5502a00017d7c1547a484035317b
  | 6, 35 => 0xa43500c2418c0315939325840609b5c49160cc6
  | 7, 0 => 0x65995650c564d880d5920d42a645900a58f6398d03c033158c5916462d8a615896200761d8661400
  | 7, 1 => 0x615a468c91689a167c0f6819f678ec6759c658c51859b6599b4f19a041996146e6601065c2a4000f
  | 7, 2 => 0x68d9f4a4036c5b0185af6b9ad6b1ab01c006a41001c101a1aa0a9a96a0296559c69c0f4f5a60d1a5
  | 7, 3 => 0x4f5bd6d9bc6edba6e5b86dda91b8076d9ae1f98b635b11a1b56d0916cc68171056c8356a9791a1af
  | 7, 4 => 0x71dc6659794007e485c56d861655c41841003db070dc2661841a06303dc16c9c06fd990d44203dbe
  | 7, 5 => 0x714c5000c5634106b442245cc01d006c1cb6b1b47299d1a1c9131866c5a50d5a46d5c860c0f1a007
  | 7, 6 => 0x699d36b000368a601dd27458d2440f659d00a9b70a46165db873d3c329970d5b37383d1a1cd619ac
  | 7, 7 => 0x1c40f63c357752e2bddc499c576c0f0a9da585d9760fe4019d01c0f75d927586e4019f6cdd3755d4
  | 7, 8 => 0x6200364068761e478c1070de203cd9785b30a535624297810077d85001866a07e401d80f5967793c
  | 7, 9 => 0x585ea374611b9e901d9b7a010691990f5b3618071f9e76bd9d03dae635ae62db71a00f6d80f799e5
  | 7, 10 => 0xa84c0d4686200f785ae7683d03c0f0016101c07625e76743503c0f7b12e71c904980f6cdeb3b06e
  | 7, 11 => 0x1a19f7c9886302c6c1a37c5bb01c5c7c1986287f6a5987bdee66c0f68491375ed04029681b2245c7
  | 7, 12 => 0x7e807678717e42a678fe7e1b303daf369f76198e7d99f6d9f50a98763d987d02a1a1e60a5957cdc8
  | 7, 13 => 0x1ff1a00f03c00679fe61072725fd000a0185fc7ed850019b03dd50d1c603c0003da8714917102a
  | 7, 14 => 0x7643564cc51fc036a5d303e051ba04002038080380601801c501d976c1ec4a5b166191715bd70900
  | 7, 15 => 0x659b36d80f612097f8031f9c2612086a82a81e06741a47d06810835375a369c0f0a98b615bb31585
  | 7, 16 => 0x3dc7761c76160f03c7b705a574dc9611a483a0d65a0c6747282dec6be0a65c3d674106898d3f829
  | 7, 17 => 0x1c2a1a2051fa020021265d8424600845db1f9e3841851c47e03e023158e01d8d619866d9c51fc07
  | 7, 18 => 0x79c2971d000f410854ca79a146398b7240f7159e6119576dcf63e1301dc50a4076d9a100d3c6b58b
  | 7, 19 => 0x498420d00f01de70d40f6840f36868751ac860da681e985d9c0f42a7d40f851ff03db303d61859d4
  | 7, 20 => 0x659b21c5a00406f585f31f9001fde7369e486c006421a6b0680a98867cf38640f741f1041e27c1c5
  | 7, 21 => 0x1a1a88619a79d92882085906887c0f8793d00d8f7918d6b1c003d8a29a17629841f98b8740f6ba1c
  | 7, 22 => 0x66c2a7082903c290f407786268962488d8736a226540f1f8dd8840f7b000634071a00f8318831558
  | 7, 23 => 0x3c6867d9e3680f8a59e03da886da803c34590a603e28184105902989c2a80dc537588691da859b0
  | 7, 24 => 0x8b98b685dd00e08801a062df81c9fe03e0d01daf0d22d8362c3b03d8ac7b5e5a403db56edae66a2a
  | 7, 25 => 0x705be8bc0f01dbb0010003cdd0f5008319f1080f8180f69c0f385846919b3687b1599b6e1a324452
  | 7, 26 => 0x70602750ec244c51a00f6a5858007e6d807244347959b109868c22d298686de2403de8665b27645c
  | 7, 27 => 0x1b9c98c83d660356b1853298d2982a6b07e0420b6fa0f6fc008c45468da465a276d9b0709d51a1ba
  | 7, 28 => 0xa81003c036346184d8d0a5b32462d1700f8cdda03da403e161a1b50f468040c56c5970a996041b6
  | 7, 29 => 0x1dbb7146861a0f768686a47e0a80f6b5af75dd01fa340002a8bc1071c0f731b37a6176780f3146e
  | 7, 30 => 0x8d5358300f1b9e76d5ab849b63f8dc6a58a749c903c7103dc262dae4f02a8721231585740c5315c9
  | 7, 31 => 0x8e237679e471c3d229c37449103d8574d581a00f6a5c603c71375b66cc0f5e56403caf8d9de6740f
  | 7, 32 => 0xa80f7b588245b38f1c50d435614425e40778a3b6206801e19621988e8da761056cd987c40f8e407
  | 7, 33 => 0xf58d715a18d09174da01f8688f58810a2623e3900d647a1877a9c50019a79e2003c0f5619b3f9de
  | 7, 34 => 0x1dae8f9968607e3699b67c933759c00d0003def62579715a77982a765fc68d8a2d86e87c0f0d407
  | 7, 35 => 0x6bc91900da721b61c4298d9c3675e76e99e001a9109c5150036840f0a9b33f9b303daf8fdd167c91
  | 7, 36 => 0x7f5a4811977ed956d643041d565a019099c0d5b60f5bb6a42a0d1d3905a903df3368915e6397f9bf
  | 7, 37 => 0x1b99b0f2076798578ccd6cdcc615ef6ce05315b66a9a9315b67b1c26c1a43cc0f7cdd90d0b67140f
  | 7, 38 => 0x8298631579245ee1c9c5649f58bcdd67e074a0078207e0f6016880f0f60181d9681c07002078b5b2
  | 7, 39 => 0x6cc0f91442634077793532891618dc24de7001d48b4a60000f62c6822a160a9b61ee1865a440f598
  | 7, 40 => 0x91c3d621d76187e6198603e0e0d000801888a042371ba82a1803e111a0546e646369c36886165dc1
  | 7, 41 => 0xe481ed866cd8b6a1d80a8ca6740f03d29615b3158686b1ad185f201c346c1e47083d03c7203e01
  | 7, 42 => 0x74a4c6d9ae01c2a0024b8e5db03c42458f31c5ac6c2409286e7083c71c7e615e888608925d77a800
  | 7, 43 => 0x822500f5a97c1a58e4616b80f93dd0734ec74de71fa0e37585635ef6180f62a4e7518f6364d6bda2
  | 7, 44 => 0x9542a7480f0a44c916548d0356cc686c43d6164c94e526b46103dd36cdca6cc4232861246517a8af
  | 7, 45 => 0x6788f615a46bdae3ce5703dfb8918e959ad7544267c7e88000335dd84d9f5e40f3709103d8803dae
  | 7, 46 => 0x95cca01e586bc7e6bc0f74e147152e8c19886dd16b80f03c3414a016142a61d87715a203dfe8da25
  | 7, 47 => 0xd579749af77e074016466dca00010109fd6707e0a99e728dd6a246850da968b6964680002a95007
  | 7, 48 => 0x6283d81a1f03c616c25b149bb709b46580f592486c1d370900041a00020185c686940f874422299f
  | 7, 49 => 0x8c100829006482a6721c00185811d21f80f040c503c070f62d3fa59631861a20f1080f108f30f5fb
  | 7, 50 => 0x4f62e899ab8e61203daa6780f03d9c8319b03d64150038459b65c076907e7b1966a900629857fdb6
  | 7, 51 => 0x796e0784dbb6487e706016a5c76cc688000f4f400685973cc076902a185868100f8480f1cc3d
  | 7, 52 => 0x6740f03c7e768076d9c501c68921c086daf041794f0546d5b66100f1bc07376317f80f245a66f5b0
  | 7, 53 => 0x1f8916b18d0f5d4245e40d65d63c0f108dd10a5c03d9d4d49170179001848b8f3590006c80f4a40f
  | 7, 54 => 0x930af72c9101e51872394848f4f1ac0f4c56747103d9b8d598658f18800071d8d79df4848c5728f3
  | 7, 55 => 0x245b324054611e26a4541a1841846e629857600f6218a8e1e4185977f83c8998403c0f01d97401d8
  | 7, 56 => 0xd46167a3463c6e61d8800c00041cb9040f93dda6b998761a68083583203185a56607e65da87b42a
  | 7, 57 => 0x3c1077c7e64010981b903c6397c0f639a8979af67d5803c9124c7162596819884b80f9519e8ec0f
  | 7, 58 => 0x7798c674da6c1c81706e74c689840f3145279e2203d5b4003d62034665fe716543cdd98c0911a1e7
  | 7, 59 => 0x918000f1a23280784e24996641a1a46cd646b58c000f301c100a89303dd3705887bdd098e387ce62
  | 7, 60 => 0x1840f2d99b9982a81e140f452715646580003dfe62207611ae68dcc67c037063b0aa4c01da46cd88
  | 7, 61 => 0x3dc6989d7679dd66dc56b601711d390a216ec103159775c03655bb65dc56cd8b0a5c01a1a003c61
  | 7, 62 => 0x8e83500c3c24c0703d966c21b70a35689b67258b18d6462a008106803d9c01dd98b52d8da129440f
  | 7, 63 => 0x3cda68667369797400703dac66e0f84a0e74c91761a48e1ec03c0f03c2a69007765c171e2e61198
  | 7, 64 => 0x6b1db661af2440703c916200f884903cdae634078b9d765db30a668611a479e211083579df27b5a1
  | 7, 65 => 0x4f22678d840d410750900a98801df2715c06203d3c5b16c0c501e194b9d84980f82d86370da88042
  | 7, 66 => 0x8060800d616160a9209163dc5374077cdb3628dd0a80f0421d3148f1a1e6244078466393a4f821cd
  | 7, 67 => 0xdda01df403e2e9a584585f379c71790007a8cd92dbe914716e21803dfc0aa191b8568d86e3ce52
  | 7, 68 => 0x691f07162564dfe6be08315a1641fd681886b88f1f81003c0f944078cd977d4340026a6cc0f8d403
  | 7, 69 => 0x335ab1b83d6aa598660303db1042070d1f36e40f03c007940703d8b1a0422459b671887c4682440f
  | 7, 70 => 0x8207e61596715c56a19b23dc467e5b691c2951927f5a4695f3734001c59d1a1b38100f6198a91a14
  | 7, 71 => 0x3658471c0f612086ce6b2459672c0f80c0f6cdbe988da1cd9d00c8a678f100d8b6da4567868714fe
  | 7, 72 => 0x75e48401c53686e708c5905977c9bb01dab03dbb619aa929a97f8f100c7e69010839e26ac7f18403
  | 7, 73 => 0x76a6718429042018e868788104f0076a5ac01d266d8006b00f4f5a48843d03dfe108da6cdb868dac
  | 7, 74 => 0x94a0065d9693c2a6da087149103dcd9b204244421cd96635b5874688e4353740f8008a6f48f6c1ca
  | 7, 75 => 0x9153c03dc9614f317164931c7636526580f1b9f45917903dc0315790f1d267602041d70023831601
  | 7, 76 => 0x1de901d9b6920885dac715b36140f8e5869b5e11084284a16375e2041ac03d970400f3c5a701cdd
  | 7, 77 => 0x8897903c0f6b43503dac9bde81fa6e001863361c0d5d003d9b0a8358b9ae895b503c420f06103c35
  | 7, 78 => 0x89db20001077d8f2440f6bca61c5ae0d5a6109bb03c2c3c5649198b85068871f56f65903e60245b1
  | 7, 79 => 0x7c4dd63c3c041fe375fe8946867c006600f79db277e18
  | 8, 0 => 0x9e6760a80f6c61a972788de749ca7703e756725c8e6769d6749cd9c9c1b31a2729c6511fa708e59c
  | 8, 1 => 0x9e42a9f1ca246769c67286a5c1a0689ea1a8dc6872a7b766779be719de72670689ea7a9e2759be76
  | 8, 2 => 0x9fe6c9d66f01e519fa7a6cdca6b40f8dc911a27e86a7086a1a9c02a8de379b0079be7c03d9c03e7d
  | 8, 3 => 0x822779cdc59ca749bc681ba379d9b19f27c6cc68766379e0919e2809ee7d765d99c6719ea3767275
  | 8, 4 => 0x1a2709c46803e1a9fe379ce7f9fc7e9ca7986a7a6727a8de7b9ca769ea776727b0aa778ddb301c03
  | 8, 5 => 0x1e089e2749edc572a7b9ea809f66f1a27d1a00f6719c1b9b11a23f9c6519fa799727f8dc0f9da3f
  | 8, 6 => 0x9e4101a2769e21a9be6f9d19c729d91a2759ca5c9700f9e82a9cc0f0aa701a23f8de3f729858fc68
  | 8, 7 => 0x9ea729dc0f041859ea799da7600e519b27e03e758680f6b67203e7a614688dd9572a727280f0426c
  | 8, 8 => 0x9c4689c21aa027c0a80f2440f6721a9fe809467d7667e9c6516700f8de728de511b82a03e7e9ca76
  | 8, 9 => 0x1dad9d99c7667603e7b9e26c8200f7161a9d1959f23f9f2799d59c0a86e03e776c6791a1d976671
  | 8, 10 => 0x9b25c9d21a03e3f03e3f9d1959b068042769ce749da7b9ca087167aa02729ca7f86a7f9b06e8ddb1
  | 8, 11 => 0x1a27c9ea7e9de729da8003c0f6727201e7d9e80f67091715d99de719da7a946519e42a9fa7903e7e
  | 8, 12 => 0x9be1a9ed858de7b9c67c9d2749d40f9c25c1a010868689c2376167c9c2778699c672379fdd99ca71
  | 8, 13 => 0x1a00f729ca9447e8e67e65468972739ca6f9ca6f86a7a9ea78728680a80f03d9c9725c9e2751a00f
  | 8, 14 => 0xa027d1a0916167a1fa1a9ea379459c86a1a9f9ad03e7a6719c9ca6c6547e03d9c9da809da7da01ad
  | 8, 15 => 0x8e4919ee749d5ca03e7f9de788dc0f972729b26c9bc689d6372447e9e40f1a237972371f9b39d270
  | 8, 16 => 0x9b1850aa7a86a779de769fe738fc689d0689fe7f1a2739ce1a9da379f1ca6167b9fc6803e791a26f
  | 8, 17 => 0xa02759f61a868109da378de379f2721a068946709f67e9da7a8fdb39de3f9e99c03e379c9d99c40f
  | 8, 18 => 0x766789c6809f63f822519ca7e672751ba7f1fa519ee7e6700f9c2809fa396ce5c9e2739e49103e6f
  | 8, 19 => 0x1a00f86a7872a76670688fdd99c40f1a0101a27c9d0689cc0f9ea7c03dd99c6769fe801fa7f03e7d
  | 8, 20 => 0x1fa5c01c2a67280672809f67d9c0689c8078680f6ce7a9467e944919fa720aa761f99c9ca7c9ea76
  | 8, 21 => 0x9b27b9b1d91fa789e00f6cd9c0a87e9cc2a7280f616759da799b00f9da6f6ce709e67a86a1a9ed85
  | 8, 22 => 0x3
  | 9, 0 => 0x680a82a1f82a1f87e0a82a0a87e1f87e0a87e1f82a0a82a1f8681a02a0a87e0a87e1a07e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 6 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 7 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 8 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 9 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 10 => checkCutEntry dom_39 roots_39 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 84 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 84 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_448 : ∀ i, 448 ≤ i → i < 453 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 448 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 453 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448)))))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 744 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 208 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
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

def target (x : Fin 6 → Bool) : Bool := (723666495934102032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [15, 10]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128727__k11_aux

theorem PEqualNP.Outside.V_meta_128727__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723666495934102032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723666495934102032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128727__k11_aux.upper, PEqualNP.Outside.V_meta_128727__k11_aux.lower⟩
