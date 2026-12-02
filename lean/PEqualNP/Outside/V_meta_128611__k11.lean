import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128611__k11_aux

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

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf000f00f000f0000f000f00f000f0000f000f00f000f0000f000f00f000f00
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaaa00f00aaa00f00aaa00f00aaa00f00aaa00f00aaa00f00aaa00f00aaa00f00
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaaf0aaf00f000f00aaf0aaf00f000f00aaf0aaf00f000f00aaf0aaf00f000f00
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a0f0f0a0a00000a0a0f0f0a0a00000a0a0f0f0a0a00000a0a0f0f0a0a00000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf000000f00000000f000000f00000000f000000f00000000f000000f00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaa0aaf0aaa00f00aaa0aaf0aaa00f00aaa0aaf0aaa00f00aaa0aaf0aaa00f00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa2a0a2f0a2a00300a2a0a2f0a2a00300a2a0a2f0a2a00300a2a0a2f0a2a00300
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 8), (4, 36), (12, 8), (40, 8), (32, 36), (44, 36)]
def r1sG : List Nat := [0, 4, 12, 40, 32, 44]
def r2sG : List Nat := [8, 36, 8, 8, 36, 36]
def mpG : Nat := 0x3f
def pool6G : List Nat := [48568228907016]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a461e037131135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11000000110000000000888c444000000020200000202001100000011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x284e166883
  | 4, 0, 0 => 0xa13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2c1f8993
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd372cb2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_44 == dom_44) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (5, 21), (12, 8), (24, 8), (13, 9), (13, 29), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29)]
def r1sG : List Nat := [0, 1, 5, 12, 24, 13, 13, 17, 17, 20, 24, 28]
def r2sG : List Nat := [8, 9, 21, 8, 8, 9, 29, 21, 25, 21, 25, 29]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349704366088]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdc9a0b92d7564fbb8658056657a08a914ea4f45b29faf0d10a5bdf4b
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc3030303cc00cc022220000cccc00033303330c0c0c0c22222222
  | 0, 1 => 0xcc00cd1111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x31094351843510451074350643514432104
  | 5, 0, 0 => 0x35104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6f593c78180f90e7ca6c1e6
  | 0, 1 => 0x387e19
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3b53bd7bfc4fc4fffac4fe6
  | 0, 1 => 0x284019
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (4, 36), (5, 37), (12, 8), (40, 8), (13, 9), (13, 45), (32, 36), (33, 37), (33, 41), (44, 36), (40, 41), (44, 45)]
def r1sG : List Nat := [0, 1, 4, 5, 12, 40, 13, 13, 32, 33, 33, 44, 40, 44]
def r2sG : List Nat := [8, 9, 36, 37, 8, 8, 9, 45, 36, 37, 41, 36, 41, 45]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [14349704366088]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa516518ea773f6adee2532fd9ba4611c8d73083b4d03f25b1f91fd6a4b0e3126fd065af5d45a58f5c81ec1443fba32d40e45db8
  | 5, 0 => 0xda2fe0cab77acba78c23bb3080b37b3d8009a0d87fefc1c26f5bcf956d6501a25044673d376cf2bb1ab71f560d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccf33300003300cc000000000303000003030cccc0000000333000003030cc000000cc0222200002222
  | 0, 1 => 0xccc0000000030300000300088880000cccf33300003030c0c0000000022330000223300cc000000cc30300000303
  | 0, 2 => 0xccc00000ccc300000003000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c6004784804185c041848d4091a741848a4605604191494201274181094081074314804188204
  | 5, 0, 0 => 0x1849002b0612014c30900a0190094184804a802401d061200ea01840841c424028c2520146122c0a3090085
  | 6, 0, 0 => 0x184804
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x37fff0e0828dcfc838fce3c06ca
  | 0, 1 => 0xe0828d01b7fffca0007cf1c3d723
  | 0, 2 => 0xe3f28d0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1cffffd202b8cfe33f8cd3cf6ca
  | 0, 1 => 0xfe32b8cdbeff8cae33fce2c31473
  | 0, 2 => 0xfffe080
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 14
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9ff398f89f2fdf7d96742cca95b0734f90d2d7508f528ef88ca51f5d8325b32f7322e81c59aea4333708a55a350f2602344b6c8721c0ac67
  | 5, 0 => 0xddb0cf78b229b2e9b012f50ba8aa46bba69388dd9877aea990d2d7506be951bd47453ff3452e8215111e7452
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100a1002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x99f0fe4
  | 5, 0 => 0x3fffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(4, 36), (5, 21), (5, 37), (17, 21), (20, 21), (32, 36), (33, 37), (52, 36), (49, 53), (52, 53)]
def r1sG : List Nat := [4, 5, 5, 17, 20, 32, 33, 52, 49, 52]
def r2sG : List Nat := [36, 21, 37, 21, 21, 36, 37, 36, 53, 53]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [57398767395876]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000033000000330000c000c000c000c22002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8398a5d4e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf971afff5e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 8), (4, 36), (12, 8), (24, 8), (40, 8), (32, 36), (44, 36), (52, 36)]
def r1sG : List Nat := [0, 4, 12, 24, 40, 32, 44, 52]
def r2sG : List Nat := [8, 36, 8, 8, 8, 36, 36, 36]
def mpG : Nat := 0xff
def pool6G : List Nat := [48568228907016]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x391be810
  | 4, 0 => 0x92d4f9c08890cd197b30a60236f13e69340ca7d32b1f12b810b495ad
  | 5, 0 => 0x69d022d74a69f4f64211f51b27253feb19c518d4099c5c18037515a8020372d9
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88880000888800044404440404040422222200222200011001100110011008080808080808084444444400000002222200022222001110111011101110
  | 0, 1 => 0x8888888880808084040404000000000000000022222222101010101010101008800880088008c440444000000002222222222002201100110000000000
  | 0, 2 => 0x1000100010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x79c8e43918d411d8b43a883449d03411cc44114834
  | 5, 0, 0 => 0x11c041abc4720d44720dca03906d4008e35a08e41b144720e0a23906b5
  | 6, 0, 0 => 0x11c834
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x88d6d85cc6f0ccde
  | 0, 1 => 0xf6c00f39a3d0fc50
  | 0, 2 => 0x44
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe2001de2e200ff
  | 0, 1 => 0xe2e21d1de2e2ff00
  | 0, 2 => 0x0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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
  | 4 => 9
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xce2aa00fb5fa27079a14d8e1729331ec59751991473f30d13bbb95d42e5b6ebd266ab136
  | 5, 0 => 0xe5d3a3a3ce11fda88a6aa157872987d57f38ca4e729331ec67c4e5851edfd11c1b2067e0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100a1006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5f90
  | 5, 0 => 0x3ffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 8), (1, 9), (4, 36), (5, 21), (5, 37), (12, 8), (24, 8), (40, 8), (13, 9), (13, 29), (13, 45), (17, 21), (17, 25), (20, 21), (24, 25), (28, 29), (32, 36), (33, 37), (33, 41), (44, 36), (52, 36), (40, 41), (44, 45), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [0, 1, 4, 5, 5, 12, 24, 40, 13, 13, 13, 17, 17, 20, 24, 28, 32, 33, 33, 44, 52, 40, 44, 49, 49, 52, 56, 60]
def r2sG : List Nat := [8, 9, 36, 21, 37, 8, 8, 8, 9, 29, 45, 21, 25, 21, 25, 29, 36, 37, 41, 36, 36, 41, 45, 53, 57, 53, 57, 61]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [5755476969508]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 114
  | 5 => 887
  | 6 => 1396
  | 7 => 351
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x803f4def7d0f088a7896a53577907b0275f478d075578c92755119a274214d3d73bc19fb71e75f6f707dc5de700543816ebe1c426cf08c43686d820c6298d9e35dd8a39f5c3fe7d55bc1f4ec5b8d258b578906b2564d1a6b55a5d4924fbe92e74e971c264de54a764d7d04054a570a2e4a2e85ec434c602c4296346e4228baaf41140157401214413feae0cd3c5b93f83a035b21394d181438ee675c37d0f0c9374b0e7a345eb7c130268ab82d2cd9f52bd3bfd4292cab5227e4c913244e3ae62159982c1eceb8ee1e7008361b3d77d2189b344218754ce117298adb15a82b9212ae7acf1061041d0b781e410a22b7e504a2f5d6030dc55f028dbca100221868
  | 4, 1 => 0xfce2b1bafc7a2549fc39789bfaa770cff92ba730f09b8146ec074345e80f5d7be3a963a7e04fd86bdfd5b331dd9d545cd8667e4bd70ce2c0d5d323e3d4dccc5cd44c7666ce3d40c4cd3498e0ca3a9916c774bc82c6e8a923c2808ec7bde15048bda37170bcb23740bc38ec78bab9112cba775814b5e819cdb2a64cfead48507aa8aabdf6a5b61b3ca481ecc1a1f7b0189f99fae2992c8afe978d67b09763197f95f44e1395b4fa359528e6d6944f3ee89399132a910e1ec190c07d028d18e25a8a038d9b84d04527
  | 5, 0 => 0x12d9915612c74be6127f3b19122e83b6118305461152eb1410fb48b80fe383630f5770040f4edbfc0f0afd540ee269ed0eab7e010ea848680e8f1b8b0e2c45170d8218a10d5234b90c8eebb20c6c77640c34a7a50c3389160c181a450c005de30bd30bbf0ba894460ba334c80b9e58170b781e410b6d2d6f0b48de8b0ad678a70a8a1fe60a77fc100a5996490a568cdd096ad5f30897592e0894f4280815945b079461d406cfffb2065853210655fc520632a4c404cefe40049caf310475a44c0409375c0393aeae038c0d8003079b4f02a550cb026f7ea30210cdeb01a2fc2e0146f35d00f30deb00bc6bd1009f8fb70084d391005dbb19004a6bb600263849
  | 5, 1 => 0x23d3e92d23a79b092293deb7228a28bd227960382269f616224ad9b12227e63221f62af321ed4cd921c9e457210d330a20811fab207a0296203c00531feffbcb1fed53c41fcf66f71ea438361de46f291ddf3eca1dda5cd41d28babf1d1229431c4daaf61c43610d1c345d871c08bc561b6bfe391b47811c1b10ba1a1ad2139b1abaff3a1a9a94dc1a9387c91a8155141a0608ad19e4ff5d19b3926d19244c5518f2f4491897443d17f4f21817b225f217a41da71794d2af17298adb1722b54216e810f216c4fa3a16a8e23c1671c00015e1da8f15af150f14661b09144b22e5144654961435a1ab14352d5413ba4137139bb70d138b49e913665bbf132ce990
  | 5, 2 => 0x33b5510633a35ac03394b2d0338cccc4334acb1d323bbe3f31f000b531d4c54431a205733182b4093163ed5631513d23303056ee30073e462fd3ec952fa90ac72f82671d2f743f382f471b852ed5ee352e5e9ca52e4d2edf2e3153692d715b532d446e1f2d18d8e12d016a772ce1d8d52cdca8902cb4680d2c5c3e722bcdd0d92af49d842ab2e7702a72482f29ca3b4529afbcc6299cd83429705b1929583b88294548ca2923a967290fdc9b28f5f45328af0f22286d0b7227a57818278c3c582771f822274bf487272d8ba02724838e26faf6db26e2596b269847b3269038a326127f152607936225f67d6725a9c1d1253d26b724e16d582497744b245559f9
  | 5, 3 => 0x4668563745b58cc7459048d64583e3f345314b6244eaa4c444b3e6d242f70c724287d62d42514346422c88e240cc3f6940af634f409f5d5f406d8eb1403aee8b40234ff03fab61433ed2ebcd3e5872673e4361b03d1b06b73cb24d3f3bf225193be01c473b9e1fd13b1ae6b83ae7b5743ac892cf3aa8a9d33a9295003a0e67f53a0681a139e694b5398254963964ac3e3962cea3391cd9bf3905fb8638792b1b3874a80037ee0ef83743914e36db4add36b496c136aad49d3668c0f836414d403628836235ea796435d24c6c359e17cd3569dd98354189eb353bf9f3353414b835270b6c34c39fe534ac014a34378c863413545f33d6de7c33bbaefe33bb12de
  | 5, 4 => 0x5de96f355de778ac5d9cb6285d7f94155d4da28c5d2d29085ceb549e5ccbcf895c248ebb5bfc37725bca80265b8b6e4d5b26465e5a6975045a59757d5a54242859dc0cb6599fa96f59957999595da9da585fad5157b2d0b4574783ba565c7fd4565560a1564d1a6b55eef667554a26c854bf11ac54aa42f354968d6a540a7a0b53b8fa875321945452a34b38526dfb8f5225eb4550e05e2650d61db850bcb0e350789f0e50544ac74e7181654e12d0ad4db467aa4d9eb2c54cb72b864bf8d4b74bf720bb4be027974bd1b8544bcc7e894bc0aed64b7c08d54b037f7a4a93b6074a2d690049b235ee49ac80b649777bc949206d5748e94d284736ea77470b3e54
  | 5, 5 => 0x6f822ea96f27327d6f0226546e9b1f1e6e59f6666e2e8bff6dcde3076da453506d00e1616c9a19346c6570bd6c35bf356c2624676bf30b8a6bafc5206b3a0df26adbd71d6acc89356a7c38de6a7847446a61ba5f6a5884876a0c2dc369fcde6c69cc7128695e08ba693fe51f690002da68c5cfae68af5c2868366aa86823e44d682348c96706dd12666f07ac658d29f26544cfcf64fad8df64e3d6e3648b9de064796892646ec5806469669b644aa8f5639ac235623eabd961d0219961b7b736618fd20b616e63336126f5336055ebc5600ddc105ffda9515fbfe0615f96abf75f2826b05efcbb6d5ef59e585ec4b1b45ebfd95b5e9c13515e3438cf5e33c5fc
  | 5, 6 => 0x809e4067807756cb7fe312947fc5eb6c7fa4aa1b7f5294eb7f1902ea7ee458e17eccba467e8954bb7df2c6da7d8d20d07d6e3eeb7d3ad7047cdc264c7cd5bc237cabfa0c7c2f09647c13b2397c0ed6f47bf77c407bea7d8b7bb57b597b973c3e7aecab4a7aa037d67a8fc1837a64b7b17a4f30ed79f087bc79a89d597981f96378c4b0de78ad66cd7865a14377a68a7877965db87700b2d476f668a376f33d7a7656c442759052f475785101755dfee3751354c575043f9574b16f7474ad1ec2740ddf7f73eaf44173d075c2738e76c3731adb8f731367ab72dadab072d5898a72aec20e72706a80721233ab71a62454719816ed71345407711a98e5701956aa
  | 5, 7 => 0x9234fda691d648c191b9735d9197aaa99184403f90dd744b907e97149073c5988fd22b628fb6f9da8fb0d46d8f8261418f68efb08f58c35c8ebfc34a8e82be3e8d7fae5e8d74ee898d2cd4938cf39aff8cb2ba788c5bc7b58c0d87fb8b81749c8b03fab28aeda8b58ad01c4b8a494f9589483a868925df8688fc8b34887a77df88401f7b880fb7cf87bb973587b8dd5e87adb35987551cfc872cc9ff8696b5298618a83c85fdbf5685cc8bf4852f38f78525407984b34dfc8474bef68448439d842d6c2b83f5c5a5837fef24837e6200833e9cfb83137b9982f3dbc58231e9a581ef82f881eca21a81a5d6468154289f8109c2ed8107a19a80ffe0b1809fae97
  | 5, 8 => 0xa5973350a571541da567e648a543df59a4ee4e41a4aeaeb6a447baada3e65a3da3a27d8ea39cf822a35a46dea322e3a5a3166a2fa2f43378a1d34528a1c04c85a1bf8f9fa19fd028a137a2b7a0cb8936a0a4dc3ba0176e559feaf28d9f850b9a9f797a779f4b17f99f3f390b9eb746669e8b334c9e2db4a29e09605b9def52f69db7f1b39d75832f9d411ba29d115e1f9cf141ca9c8611d09c81f9199c3faec19be5a3629bd4908f9bbdd6ea9981941d99648443982528329811155b9808dc7d97a4fbda9791131f9780e9d8970887f0968f1fea95bae53c95b4f9cb95791c11952d8d959529418b951f9350945272f2942ac900937b8cee93747d7892dafc89
  | 5, 9 => 0xb8292767b78ef5eeb78186bcb75f0a0ab70f8ca4b6efc98db6e7999db6e5dad3b642508db623a95fb5d85e5db58cc609b54b6f22b4e9ced8b3e63fcbb36f1251b33526efb29ec3b9b212b05ab1f3e612b1e14d14b195355ab1940ecbb10e8c60b0e785c7b0afdba8b067f8ccb0094814af7caa5baf3fe4b7af19cc34aeec2e06aeea3562ae387caeae1c139dade1c19fadc00e47ad615d8fad48507aad171eceacb1d101ac9eb3a8ac37ac74abd99948abd8fbbcab5f239dab429b10ab1f856daae0ddfaaa6461c8a9e4f0bda9b8f0fea8e09257a8016c49a7e7ff04a7435f8ba73f9720a72082e6a701b848a6f0fba7a6ab6511a5fd677ca5d3a7f3a5aa3ea8
  | 5, 10 => 0xc8435917c8406985c801b10dc7f9475fc7f0158dc7e1b8cdc78f165dc72692c3c6a0f3f6c63732f7c5ed90e0c5d63455c59e49b1c59bdb6cc4ea7374c41fcf93c3e952b5c3d59d26c39dd580c3785c54c3572a9fc313a4aac2b95529c2af5c30c1e21f57c1c4c523c1ad0428c1827bccc14e5370c04a7bb9bffd5d69bff266ddbfd83b9bbfcd030dbfbadb6fbfb10bf0bf7b7c73bf5f83f5bf316abbbeef1810bed9d61ebe6304b1be1e022abe1df62bbdfcb789bdf50e9bbdbf761bbdaabd3ebd949eacbd78ad1bbca17749bc867900bc81cbb0bc5034b2bc202b66bc0725a6bbcc83efba1a8651b9ad69aeb91a42b3b8af8c9db8950e1eb88676ccb87aaf62
  | 5, 11 => 0xdc54b6d3dc2ac41ddc28a945dbe6da66db74bc77db2e49b2daa8b093d93c528cd906ea92d87819b7d85d6981d6fd501ad6daf51ad6aae6f8d686d581d64ae315d61ed399d61a0439d5c4cd63d5bd2261d59568f7d5658a1dd538ba04d50c5af2d50a3290d4e1df93d4302700d3581d76d3510061d2c4ed02d2808eb7d254eeccd1debfebd1d9965ad1cf09abd0b15a9fd061bb31cfb88ecbcfa4988ccfa13785cf5aebdacecf96e2cec51144ce5cef51ce1567b9cd07aa7fccc263decc87c227cc52a2a1cba31692cb7fc214cb4a3229cb443277cadd3e13ca83d27bca5c277eca3feb16ca215830c9fd105ec97afe11c96a90edc8de7d8ec8b8d85ac844b384
  | 5, 12 => 0xee147a24ede349d0edd80227edccf8fdedc3368aeda3cc78ed65d124ed0d0accecf44e9fec595261ebc08924ebb7bfa1eb8b7e3eeb8ad7b5eb0a5d66eae9990deae81369ead9f04deabaf0c7ea914cdeea64a2e3e9f4c455e9af1405e99a59e2e9805f40e968b0f6e90e4683e86fabb1e8694188e7fd5374e7e39852e7ce9b21e5d86c21e5ceabb2e5bdf211e5b62600e5ab8979e597bf73e4ba1554e4ae4923e48a2c96e460cb86e3efabb7e3d400d8e2ce85c9e294c5f9e289ee08e2568fcae251cdc1e1ed98a2e1cd5189e153cb35e123bd3bdfea133adf4e4691df4cc03dde847e33de77ac09de33aca8de19948add553027dcbe0a79dc84fc1ddc54c82d
  | 5, 13 => 0xffc7c5eefeff3cacfeb39e7cfde26e8ffca5ac90fc906588fc6336fbfb829d68fb66b526fb3a32fffb332768fadb8247facbd074faaee603fa982e31f9fe945df99d6357f90df284f86faf06f85c20d4f79f254cf796993ef70b451ef709d72cf6cc1d38f6ab2674f694b1f9f660ddccf64f4084f5f2f537f5e28632f5c32d6cf59c7150f511a888f49c2db2f453fa1ff3f35203f3dc434df350033cf32669b1f30371bbf2fa4dbbf2f2559ff23698e0f1b89daaf0cce0e5f04be5daefc4f4d0ef5e556bef33b002ef19f4e0ef18e3f6eefd37abee9b8f70ee485046
  | 6, 0 => 0xd017f180cfe2d5a0c7219fb0c6b88730c5e874f0c009d6f0bec9c250b48de8b0b26838b0b0a0d470a7df9e80a105bd409dca23709adda4f09a30c00099fbfb7098448750957035d09445b48092d6e04082c10f807fd437207dfadf107cc9972079e92ba06a33364064f135b055117fa05462ca805282ac1052113ca0516ed8104f47fca04f2674204a5c7f4047b12a6041496a103fc830603f026fd03d33b3103a72a7b037e42a20375ee9203706fa703279a51031b255302dd4af802d7b684027aa7fc027a50f30279f74f02723e83019053f60171deaa015338f00141b99c01132df200cd5e4b00b46f1200988d36007ae5d90068266e0009a8490001b54d
  | 6, 1 => 0x170c809616de645816aa2e3a16a25f6016a21e3b165250f916164c011556df3a15068971148ece6b14829445145aaf3b1452e45c144b50f01435a1ab141b0b9a1402bb0c13e2e65e13a1e501139148db133ceed712fcfba612f84f0812d5171f12d353bb12b473af127f3b19126f517a1210a0c211ec1f3611d3640c1177b3ff116be93b11600bd71145219e10ec75f410c05a9f10bb6602108d5feb1082ca661064af33106286b0104cab730feef3230fbe106d0f962cb10f73d1ac0f70c5ed0f47d8700f4114950f377bf90f31fd0e0ef484be0ee927b80ed4e4720eb501360e9a356e0e3b84b60e27f3cf0de725430dafd0ba0d8218a10d74921e0d14f462
  | 6, 2 => 0x21d771f321b813a821b2e97f2197575a216d3f0121487540212f791e206b8f0f2011469a200cde571ffe542a1fc707d01fa4cc831f8b2de01f3093441f26b6471f0c50991eff1a811ece22871e4052c61e2248b51e21e6bd1e13f64e1dfaa2761de0fb051dd0329a1dcbb9561db43f671d95d35e1d7d5a771d6ca59f1d54e7a61d01a1981c8425431c47f0511bde04401bbbdcf21bb659c61bb4ed7c1b9a05171b910bc91b7ef27c1b6528481afff06b1ae0fae11ad5203c1ad32a561a3237dc198f0a3f194bf5691921bd371909c09a1905a3c518f451c718f18ed818c30c7f18ae108d18a5625d1862019b17c75c4117bb591517ab75b7175fa54d1756a91c
  | 6, 3 => 0x310b2beb3100ae8d30f13b0130ead96730ce9ad130b6f8ce3076190f2feb478a2fdcd3652f3fda462f349eed2ee22acb2ed5ee352eb3c6e72e4d3d292e39aefe2debf47e2dd851c72db5b2dd2d8447b82d75a4bc2d299f7e2d23623c2c2385d22be61d052b5507272a087c4c29d4cf5d2984e250295090ee28f8cef128e9460d2867e80e27b149e82771f8222752993027035270267d8a0a260e119125ac5da42581b441256c3388255aeae325170e34250d82d024fbeb1824f45aa124c3440f24b6cee02497744b244e871c2445fc4c2442449f2406f0ab23e1b792237c4b51235afbc7234597ea231460ce2304db6423023de522d0d7132293deb7221c8492
  | 6, 4 => 0x3fe6da6f3fab61433f935be03f78dcf43f559bb83ec988593ea21b4e3e9725ae3e85440b3e1d58843df4d4423de924263dc954373d68c0e33d0e8df03cc3a49b3c1827e33bf504133bdf30103bd7cf943b1ae6b83ad518ae3aaae9283a3ba9c93a1af7bb39af966a393df5b338d6ccca38d45f0e38a8683737b2e4753780e05f3773ca853749e053373de64136fd7b4b36f308cd36bdccf4369dbcfb369908bb36981df53608b43935bb0f16358d480d354c9832352fff2c34db400534da4fad34c025f334baa44634a8d382345ffc0c345536ba3413545f340c7ccd33a51c4a3380696e3345da8a33391f6a32e5fbbc322c839b320a6f5e31bde17b31430c2d
  | 6, 5 => 0x4aedb5bd4adf21934abdd9484ab3e80d4a9ddf6a4a79e9b64a31c5e94a3096964a2d690049b4329d4983715e495217e24935777548f39a7248eb697848e3e2ba48cc84574885320248801859483ab654482b45f947f404fa47d6d85a47abd167479f329a473552604712da57471271ab4700022046ec1cb6465be7e846499b7646311eac45cfd48945cd823c45b8d22945b2f86f45ab9a4845a50b4d459f59df459e7985458673e94582d593452cbeca451074f244f70ae944f5dfe4449839e443e2c35c43b26b00439253d642fdf04742f70c7242a4eb8041f4aa5240da7a2340bda86c40803a2b4063a8b6405811df403a53ea402189734015833940003edd
  | 6, 6 => 0x56b43e5356848cfb567d4bbb566941945660dc35565f283955f8799c55e2e5cb55ddadd4556657fb5558c17b5553781c54ccae1c54c5910754a056785481b8115441a5c05414431953f766ff53b59261539aa298537ae35d534194a052eb35f452bf7f6b5289d02752604f575225eb455204fa0351eb990b51d43bf851822b25507c983050668ef75044278850105b7e4f9952e04f1333da4ef1b1134ee877534ec847354ebe8c6e4e365eae4e34d9da4e23a7bc4e1d3c024e0c57614d6e0a354d566ba54d4b5b834d3ee1054d2ab7824cef2eb74ce1f6d64c9490604c631b584beac60e4bce96724b3ffb6c4b1b58164b05fd154afca5f14aefffe24aef8eb7
  | 6, 7 => 0x6186961a614e4bb26143b3616127e56260fb85df60c48752606f1443604de7885fcf18d05f8585315f3e9b105eee99cc5eb096645eaacf295e8ab9875e808d765e707b965e62866d5e2e70655e21dcbe5df47a175de7e9d75dd79dfd5db3a8495db09c8a5da408b75d95c95f5d72a8e95d5b6b0c5d0b03025c71ae835c3651d75be3f3bd5bcfe9955bc3759e5b9331995b6d6ba35b3371f95aac00e45a5e0d865a569ccd5a1d4a1959fdf30259f7ec15598e4854592f979c590234f558e558db58e0758158a3843d588dd3105876614258684bb258667d5d581f1d5157eed49157c7cdf8579023d95760398b575574d557395e0956d6f5fc56d4262c56c8c1ec
  | 6, 8 => 0x6ca6b3576c9ce3d36c7c239d6c5085d06c2fff5d6c1a9ff86bfe72e66bcb97766b8e3c296b6954fb6b4ae8f26b0eea886b09fd3a6aeccdf66a4f11f96a0da4c669e43c5769ddd22e6970f286695f393b68f83e3e68f78fbb68b505ff68afc54b6831e26d67e79b9367b36fb86765df2967651b5567510db266f9d7c766dda59a66b68a8e66928c8d6685bbcb6674f79e660a40e466096fec658a674b656d1dcc6555c318653e34866513c231650bbeb064964962647fab516436d5fb641b058c63fe7eae63f1fbf263ee085b63cb6195636cae6563488697634563e66339d32162f8a4c862e0403b62bfd3d562a01de262688d946223e03861b7d0a0619c989f
  | 6, 9 => 0x7870c3ef7843c5ea78211d6177e1051677dde247779422d47789e4f177080f757705a682763f65a076110150759f45f275669c00754ab5b07517cdda74fb4d8874faf1c074d7e0ad74c1d5d974b91d22746ede61744bcd4e73a7966d737ff05073273e3f72a604c0729535bd728ff02d7274f3cc7266ebeb7236850571cf1c0a71c74ca771bd864471aaa56a71a9643b7196cd26718dc950714bf4b27120334770bddc987085eca770643e8570409284702168bb6ff9d9486fc4add06fbce0ec6f8c34cf6f496b4e6f368d816efd8ad46ece99b86ebd57ef6e61798c6e6130b76e59f6666e482bb86e10bac26dcde3076dc4f0fa6dbcd6be6dbc18596d3fcc7a
  | 6, 10 => 0x84020fab8400f28f83ca7e8583461fd7831b47fa8303923982c2cb1b82bc97c5825e5f1e8241554381c683ad81b541e48196e9f4818765a981836f0a8171e0ae81719c19815e7021815ac80a81085ee8809b1150801619aa800c3f557f8a064b7f5585d07f4290327f3ce5e17ef245be7eca7f627ec0417f7e9531eb7e8bd46d7e6c0e627e53dab57e4118b87e3e6c037e0478627de441137d42e22e7d2a68647ca047737c68dc7b7c64bfe87c63dea67c25cbec7ba8d0147b8229dc7aeda7627a7ece4d7a7cad1d7a6869d77a09b91f79f099be79dc567879d2025a79bf7a5e79bc1d3b797da5c079600a997942f6bc790159e178fda93578f9a1cd78e0a819
  | 6, 11 => 0x8efd4baa8ef5f7198ea226318e72be008e640b2e8e5f2b548e4c076e8e2007ce8da9384b8d9f164c8d74ee898d2df2888d289d078d2297208d00c4668cc9ec4f8c8f3d4b8c7e9ded8c74b1078bf7d2038bf1f9058ba063bc8b86f96b8b6a74c78b4b0ab58b1dd6778b14505d8b0964768ab449098a41ce088a047f3289b1e66c89a5ce7a893215f28924b56c891ac6ba88cd4682885ace5887e244fd87c17e8787b9bfce87a267fb8764abfe874c76388743b743873dc3a18728cec686e00de086d3ca0786c062d986733947864f88a2861b729a857775468562be0d854bad30852c9c8c85083f5484f9dcbb84f1ed8884b20614845c62c5844e6f56844b04f9
  | 6, 12 => 0x98a2cb51988113159868fda19852f4fe9837fe00982eff4a9825e3e897e650a697dcf60797cff06a978ec331977d46b7971ac1f6970fe7b396fc4b2a9633a83895d2248b95bae53c95a91a8e957373d39560b468954aabc59526b61194fb764f94e10a2394ad412e94a17a36947b58ff944a693c942d68f79407a22d93bb9d0693b4fa7b938a29819384ea1d9360afdc93124cf092ee573c92e61e9592e1d45e92c3c4de92a0d15592816743925a0b36924aaceb9234cfd691eaa597919b38f8917ddefb91581409914c92ba91111d1b90f7ab03908fbf90906ead75906afa54905866a3904f427f900ffcbd9003ac318fd98b258f4edc0d8f4b17338effd2e1
  | 6, 13 => 0xa612a4b4a6121e85a5e01288a56ce2e7a54631d5a4f2dd85a4893bc0a44567b9a4447cafa4437d87a3edf0dea3de63dea3b38d84a3ad8f30a381103ca37ff03ea2aa506da2a89f32a281c3b0a246fd57a21c8bd3a2156ebea1c958ada1840059a16aa7f5a126137ba08da9afa0149a53a00196509fd5389a9f89518c9f7f1ebb9f777c8e9f7687e29f75c8fc9f6d49a49f5651309ef42cc29edbc1f79e9d4b659e7a8fc79e6aeb0a9e0c3a529deb8d4f9dc571129dba36d29db7f1b39d39bb9f9d115e1f9d0f7f629cfb53bc9cd2046d9c81f9199c8108539bcb15519b771d799b5e14179a970c6a9a9306f59a69739a9a1830ec990d267498f5940998e111c7
  | 6, 14 => 0xb104a936b0a7b53db0a57296b063fa5db02bdf96b010c9e3afff3aceaff87e65aefa2951aeea3562ae9f0fdfae5892aeae56697baddbcc24ad7e71adad76e9bdad728ef3ad4ae950ad389b52ad33e3fead18b825acfc1c58acade7ceac21d46fac179c01ac07d7a6ac04f855abe1ec29abb780baabb50ed8abad9a7daba98fabab7bc447ab4c8047ab4adef3ab3ecbebab244d6cab0ed9fbaae9ea12aaab48c3aaa5e7daaa9acde6aa7f75d3aa7df1ccaa715522aa3c1d2ea9cf9bb0a9a98d54a98598fca959f9bea935c2a9a9192247a8c9a928a8c09a02a88a2986a7adeb3da75afe61a6b74a89a6b46a5fa6821376a65cf9aca65899d1a655fdfea63c3265
  | 6, 15 => 0xbb82f89bbb3ee657bad50313ba294e9dba274866b9edf961b9d8ae23b98abf8fb950d5d2b938f644b8da458cb89b007db87d7526b868e4b4b85ec83fb8292767b82815c5b7d4bed7b7c9650db79c0266b77f264cb75f0a0ab73d51aeb718d250b6aca54fb69fb3f2b660a011b6476d72b641033ab62f242db62091f0b54b6f22b51228b2b5015d6ab4e9ced8b4c4e1bbb4565933b4233395b418b767b38ca408b36f8b01b364915bb33f7cdfb31848b7b3015292b2e377a2b2e0a614b2c8d7c5b2b79cd3b2879181b25492b5b24d75a0b23cc466b22fcf84b2268d2eb212c69cb20b3832b1e1a551b1d5506eb1b6c0d8b1a7b1b0b1328826b1131ba4b11123e1
  | 6, 16 => 0xc5dc3347c5c9bb8ec5b30f05c5af86c8c58b717ac5890af5c53ba9b8c51d9f0ac4ff5e1bc4d18f1ec4bd2509c4612d6cc43709a2c428aa4bc40b0599c3e571f6c3a71cc5c39f9f32c323a93ec2cce36ec2be4c71c29795dfc280de30c26e32b6c24acf77c240d00fc223f3f5c2222d78c208fad9c200e2e2c1e77e74c1e21f57c1bebc18c1bbb059c1b4dbd0c18e2e26c18bff01c0e51fdac0ca2c5ec0c843c0c0866f22c07c90a2c04b067abff4cd87bfcd030dbf5fbafebf4917c6bf2ffbe6bf1baabcbf010a46becd5d57bea9eb32bea7cfa0be9b85fcbe500da3be4fb80abe491ee8bdf15cebbdb6ade7bd2ad0debce7aa24bc8b5a88bc1cfc4fbc0725a6
  | 6, 17 => 0xd25c3106d2581d0bd254eeccd210eaf4d1e135bdd1dc4b9ed19e029ad1737a2fd16d2f34cfec73a6cfae3cd5cf6a5778cedc0be0ce8d5791ce85c049ce6e260dce4f0824ce08a515ce014432cdb012b4cd58b4e5cd3f1bdfcd050845ccfd49f6cccca186cc3269eecc2f5768cc2ccca1cc150ba6cbf38197cbb65aeecbb4d6a2cb71e588cb21115ccb024ba3cacd285ccaaad92fca36d2a6ca064381c9a89e02c9812c05c95a0973c9294ec4c920fb21c9113a5fc8f518a6c8eb385ec8afdd87c878f768c83d3a6ec80088ecc7fe73d1c7f8b3dec7f40393c7de89b6c7816308c756fb03c6f7aeeec6cae7a4c6b376ffc6665874c6651da3c60e3780c5e1ee10
  | 6, 18 => 0xdf1efd95defab828de8208ddddca0a6adda997fadcf6714cdcf4ca40dcb2949ddcb1e3f0dc72dca8dc61b893dc5d1190dc402984dbf4375cdbab3428db0a5efddafc49ffdac4cc40daafe737da9d9947da9cd952da9a076bda254cc4da1fe125da06df54da04a637d9cf4590d9b374b9d95d0798d9475c11d8f1ab6bd8c965f1d865980cd7e8a107d772c0fcd6ce90c0d6bfe655d662773fd61ed399d61c95b5d60b1e10d5b63666d5908256d53c801ad4ebd9f9d4e91e8dd4d01ba6d49b026ad475786dd4716aeed43b64d3d424b650d420c70bd3c21653d3979c4fd3842f76d368c67cd3667cc4d300aeb1d2f8a0bad2e84465d2ba175ad26c8d5bd2614edd
  | 6, 19 => 0xec2fa55bec04f931ebf14dd6ebcd152deb68eca3eb014306eaae62abea23eccee9d1d6d0e9a8b28ee93df339e90cd113e901e5fee8ec85b1e8d2220fe8737157e7e39852e76570f8e6d02556e692cb9be68991cbe681ab78e671749ee636c59ae622531ce5eeac60e5dce5efe5679a30e5112b25e508e978e4e0e440e494df46e45a81cde408cbe7e3cb9ce0e3b33c7fe383025be3445766e335c3d3e319853de2ecdce2e2cc3dbbe2c0c6f8e25b306be22f7290e2179a92e1f157ede1ba67ace1a08679e145a0afe144bfe1e13fa748e121aafbe0fd5f72e09cb756e044f46fe0346a01e00f20cadff9a956dfe643b7df89049bdf7277b0df4b4eeadf2a53e3
  | 6, 20 => 0xf7631d01f75ea2e8f704e39af700b5dcf6b07b91f64c7153f62dadc8f62890a2f5ee4667f5ab74e9f5892330f551a08bf53c4096f53953dff4ef87bef4ba6223f4b9a3bbf4ad4080f40ea00af3ee5227f3e866bef3cdea7ef3b91edef3a5dbb5f39773b7f385af17f34b7220f327aa64f326fe5ff3211610f2ed0811f2d73ca8f2d14906f2b66d21f24535a7f23a5ff6f108335ef1066bb3f0f2a8acf0ebcd70f0c021f1f0af4086f066fb45efd1a167efb699f9ef8adb71ef8a74c8ef18e3f6eef23414eeb7e9d9ee9adc24ee74dd0eee6614c2ee22ba00edfac2efedd6982fedc9357cedb6abe4ed65d124ed35e97cecf1f586ecb9d53feca0fdf6ec65e227
  | 6, 21 => 0xffc0ee5cffadfce3ff89cb71ff75a1eeff5a2405ff598dd9ff34dafdff0d5be7feb9becafe6482abfe2dab6bfde075a5fdb61f5efd82cde1fd54e1cbfd3cc805fd2a0bfffc8b3068fbf9cff3fbdd0553fbabefcdfb7e49c5fb43f465fb3fd64cfb049bf3fafa45d2fae14c1efadc3843fab131ecfa9942b8fa81ceaefa598f90fa57729efa48f6eefa0c502bf9d6ea03f99701bdf9803cccf93a7825f930d9dbf8de110df875437af8742b23f85d71b4f84fe37af84009a5f82229fef7f45882f7f132c2f7bb7936f78a8beff7674005
  | 7, 0 => 0x33054d3b32e1b836327939dc31a0703c30ead9673004e6ab2f9824cb2f1459e42efcc05d2e5426bc2e2278742d7c684c2d6c78762d299f7e2c9b71eb2c694f432c3cc1332a26680829989ac227770a2126460bbe2548fb58253422e624a032fc2306141d2289184522023a552124bdb42100a281207b33cc1f4d06a41e1e6ccb1c9766421c3278921bde04401bb39d141a81b71a1a1fb86a174486b616da2179152d7348145aaf3b1444a9b5126e845a121598db120450361201c27a103f816c0ea8706b0e75550c0e1515b80dc70b680d4a772e0d14f4620d0dde1208c106de05cb228a04dd395404c36f2003b5e5e9018aaa50005bada7003f100800006513
  | 7, 1 => 0x59f0cafd58d37f4e57bfc0645791265b5610e49555835f945499cd67546d3160545cd50b5001e8374fee7b674fb0b6b94e2ffb6d4d8eedbf4c06e7864b29f2c94afc36454af5bcab4a9ddf6a491f9f7048ce277c48cb8ba948512ba447dcd74c47bcca59479898e7470ee362470002204637ada7460e446945ab9a48449839e444417414441a245644099ede43e2c35c43bf601d43bc545e438ca306437d8b7f43008fa742e5c3df42ca853742871327418d44024149bbcb40bda86c409c766e401f7a963ddc935b3d0c9a153b68b60b399ca66b393df5b338481177382135f537bbfe1836c585c0358d480d3518ecbc34e41ba734dae907345536ba343d686b
  | 7, 2 => 0x8c7e9ded8b84ec7a8b14505d88bbe2338852739a868dd36a861f6ee98610d792857113ac848fb5f98415637783cdf057828924df827b89de8268ca7381a51471818a6f7681357f0280acf2d5807908ce802e4f707f3f611b7f2ab0047ed29f3b7dffc10e7d1812c87bbaadb37b80e0d17acc46037a96a99b79d2025a790fa3127853c260782e51cd775dd8ee76ccbbd776ade48575a9f64d744bcd4e7445d9ac7234b29771b9153070235e056e66862c6dcb11836da1da9f6b3e973e6762bf3a6711cf2a6685bbcb66096fec651a2942640080c563a4a6ba61c1332d6070cf115fe3e2c85f5fa4595f3e9b105e540abd5de2eadb5d14cb615b4d5b545a663c11
  | 7, 3 => 0xbbb03a6fb9d991f0b8be70f9b7cc6ce5b70e598cb5810d73b4e69fc1b30bcff0b2df212ab2b79cd3b0b46aecaf7648c1af2a4383aeea3562ad8e852dac092051abd57362ab5134f3aaf972f6a975d895a6e0c42ea6821376a5e25b97a4d17b18a44567b9a4086f5da3491945a2e90667a2201e7da16452a8a07719289fb4e36c9f558bab9e1bd5bf9dbc80f79d51c5ee9d0094709c94cf369b84d4069b697f0a9ac0860f99574d219956c53d98cb39c29852f4fe98459a629816f00698031e829744333996f744c996dcb8859696e22a96035f1195ea24b1938a29819360afdc9204ffa79132a11390b5a53b8fd6f0de8f59f5068e72be008dae27558d170dcb
  | 7, 4 => 0xebd8eed4eb41a4efeaf833c0ea6c2061e8865fd0e81063c6e78b0b50e7146636e68852d7e6804f56e5249f21e4f948cde3a73dc6e335c3d3e2cd9f8ae1f4d5eae1c2782ee14111c7e0632a72e02f146adff51e1cdf966d64dd7e052cdbdb81addb02d8fadaa42842da547b24d8d4ca31d7f91da1d6cd5221d614e71ed5b63666d57b8762d56a5321d410a580d3d4dffdd3798aa9d21d3d83d210ff83cff11273cfee29d9cee29adbce63bf5dcd718b83ccee59c2ccb48c12cc9e836fcc7a8dbbcc3269eecafecd51c9f4a8ffc99fd69fc8d0be88c7d0788ec7ac3e4dc7a5af52c72d62cfc610db75c2be4c71c17980f9c0ca2c5ebf6964e8beff6a1fbc5ef589
  | 7, 5 => 0xff18b6cdfc3f9204fbf13dc3fbdcfa7dfb7e49c5fb439ac1faf24518fa1ea177f908b37af7e1bbdaf71871dff6b9c127f68c5e80f66f8266f64c7153f62dadc8f5fffff6f59ed49ff4a6a8c5f3d1f12df3ab496ff354f555f34c98b7f1fa7d4df1120e1af0bdfbf4f09ecd18efce870cefbcbc5eeea47380ee1b43fd
  | 8, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21db479dde1938a2981788d0285782e51cd6c6cc4666888f6dc653667d8390efd9130ead9672f8f293226460bbe1acbddc71944d73e
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cf333333300000000ccc00000ccc00000330033003300330cccccccccccc0003333330030303000ccc0ccc0ccc0ccc2222222222222222
  | 0, 1 => 0xc00cc00cc00cc00f300330033003300c0c0c0c00c0c0c0c000333300003333c0c0c000c0c0c000000000000003333ccc0ccc0ccc00003030303030303030
  | 0, 2 => 0xcccc000ccccc000f000300030003000ccc0cc00ccc0ccc33333300333333008880888088808883333330033330000ccc0ccc0ccc0cc03333000033330000
  | 0, 3 => 0xc0c0c0c0c0c00c0f300330033000000c0c0c0c0c0c0c003330333033303030444444444444444733333330303030300000000cccccccf333300033333000
  | 0, 4 => 0x88888888888800000330033003333008888880088888802222223222222232cccccc00ccccc003030303030300000cc00cc00cc0000ce222223322220033
  | 0, 5 => 0xcc00cc0000cc00cf333333333003300888888cc888888cc303030303030303ccccccc0cccc0003330333033003300000c000c000c000c000033300000333
  | 0, 6 => 0xccc0cc00ccc00000303033303030333ccc0ccc0cc000003333030333330303cccccccccccccc03030303030003000ccccc080ccccc081111110011110000
  | 0, 7 => 0x888c888c888c888c3030303030330300000ccc00000ccc1111110011111100888888cc88880000003000300033333ccc0ccc000000003333333300030003
  | 0, 8 => 0xcc00cc00cc00c003333332233330000c0c0c0c0c080c083333333330303030000c000c000c0c0c0330033003300338880888088808083030302030303020
  | 0, 9 => 0xc0c0c0c0ccc0ccc0000000030303030000000cc0000cccf3333322333333220c000c000c000c033333333333330308880888088800002222223322223333
  | 0, 10 => 0xc0c0c0c0c0c4c0c7333030033330000cccccc00ccccccce22222222222220000000000ccc0ccc2222220022220000cc0ccc0ccc0ccc0f333010133330101
  | 0, 11 => 0x888888888888cccf020302030203020ccccccccccccc003333030333330202cccc00cccccc00cf33333303333333000cc00cc00cccccf333222233332222
  | 0, 12 => 0xcc00cc00cc00cccc0000000000033004440444044404443300330000000000c0ccc0ccc0ccc0cf030303000000000cccc0000cccccccf333000033331010
  | 0, 13 => 0xcccccccccccc000e222220222222202444444444444000333333330033003300cc00cc00cc00003030303000000008888888888888080000000000330033
  | 0, 14 => 0xc000c000c000c3333333333303330cccc0000ccc000003030303030300000c0c0c0c0c0c0c03333030333330000cc00cc00cc00ccc0003000333333333
  | 0, 15 => 0xccc80000ccc80003303330303030303cccc0000cc88000333300003333330088888888888088800030003030303030ccc0ccc0ccc0ccf330333030303030
  | 1, 0 => 0xcccc0000ccc0000000000003330cc00cc000c000c000330033303330338888888088888880000000003030303ccccc800ccccc801111111111111010
  | 1, 1 => 0xc000c000c0c0c3322332230203020000000c0000000c3333303033333030cccccc0000000000000333000000000ccccccccc0c00003333000033330033
  | 1, 2 => 0xcccc0000ccccc0c3333332233332222888888888888cc88000001100000011cc0ccc0c00000003232322232323222ccc0ccc0c0c00003300330033303330
  | 1, 3 => 0xccccccc000000002222222222220202c0c0c000c0c00003333333330203020000000000000c0c3200320032003200cc00cc00c000c000000030300000303
  | 1, 4 => 0x4444444044444443300330023002300cccc8c8ccccc8c8e222222222223232ccccccccc0c0c003333330033332200ccc8ccc800000003333333303000300
  | 1, 5 => 0xcc0ccc0ccc0c0c0f030000033300000cc00cc0088008803333300033330000888888888888008b3332222333333330c0c0c0c0c080c08033003300000000
  | 1, 6 => 0xcccccccc0004000733333333000300088888888888888cf300300033003000cccc0c0c00000002222222022220000cc00cc00cc000c03232320032323200
  | 1, 7 => 0xcccccc0ccccc000030303030313031300000000ccccccc0033003300030003cccc0000cccc4444303030303033333cccc0c00cccc0c03333330333333303
  | 1, 8 => 0xcc88cc88000000033323332333200000c0c0c0c0808080b3300000333033300c0c0c0c0c0c0ccf300330033002200ccc0cc00ccc0cc02222222022222020
  | 1, 9 => 0x8888888c8888888e2222222222322230000c0c00000cccf030303030303033cccccc008888880000000030000333300000000000000ce222222222222323
  | 1, 10 => 0xcccc0000cccc000f333303033330000ccccc888ccccc88b300330033103310c0c0c0c0c0c0cccf333000133330001cccccccc0000000f330333033203320
  | 1, 11 => 0xc0c00000c0c0c0c0000333200003332cccc0000cccc00473330000232300000000000000000c0f030303030303020cccccccccc88cc8b333333333330303
  | 1, 12 => 0xccc8cccb3332323333300004444444444404441111111111111100cccc0000cccc0c0c000333300003322cc000c00cc000c00313031303130313
  | 1, 13 => 0xcc88cc88cc88cc8a233223322332233ccccc0c000000003333333333330033ccccccc0ccccc0c3322302033223020cccc0000ccccccc0000000033003300
  | 1, 14 => 0xccccccccc8c8c8c8000000000030003cccccccc00c000c0011001100110011c8c8c8c8c8c8c8ca323232323232323cccccccc88888888101010101010101
  | 1, 15 => 0xc0c000c0c0c000c3333333333332222000000000404040732233222222222288cc88cc00000000000000000300030c8c8c8c800000003300330033033303
  | 2, 0 => 0xcccccccc000000cf0003000000000000c0c0c0c0c000c03333333323232323ccc8ccc8ccc8cccb333333033333300cccc00c0cccc00c3333333300000303
  | 2, 1 => 0xc8c8c8c88888888800000000333033300cc00cc00c000c0302030203020302ccc8ccc8c8c8c8cb0303030003000300044004444444444033003300220022
  | 2, 2 => 0xc8c8c8c8c8c80003333323233333232cc88cc88c888c88a232223222322232000000004444444733033303230323088888c8c88888c8c033003000330030
  | 2, 3 => 0xcc04cc04cc04cc07030303020202020c080c080808080822222222223322330c0c0c000c0c0c033333332333333320c000c0000000003222322232223222
  | 2, 4 => 0xcccc00cc00000002322232223222322cc88c888cc88c88b3333333333333300000000000440047323332333233323000c000c00cc00cc000000033333030
  | 2, 5 => 0xccccc8c8cccc888a233223322222222ccccccccc888c88b03330333030303000000000c8c8c8cb3333333333333220c0c0c0c0ccc0ccc032003200320032
  | 2, 6 => 0xc000c000000003000300030000000cc00cc00cc44cc4733300113333001100000c0c0000cccf33330303333300000000000cccccc03333333333033303
  | 2, 7 => 0xccc8ccc8cc88cc8b303330333003300000400040004000733300333333000088888888c8c8c8cb33330302222202000000000c000c000000010100000101
  | 2, 8 => 0x88888888cc88cc88000000300000003ccccc0c0cc00c0030333033000000008c008c008c008c03232323232223222c8c8c8c8c800c803322332233220000
  | 2, 9 => 0xc0c0c0c4c4c4c4f322332233222222000000000000444703030333030303380c080c080c080c3330333022202220c0c0c0c0c0ccc0cf030303031313131
  | 2, 10 => 0xccccc0c0cccc8083333333333003000c0c4c0c4c0c4c0c7030303030302020888888888c8c8c8f2323232323222228c8c8c8c00000003300330333003303
  | 2, 11 => 0xcccccccc004400473333333010101018c8c8c8c8888888b3333333333332320444044404440444000000033223322ccccccccccc8cccb333333332003200
  | 2, 12 => 0x101010100040004000400040101010111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa024101340303c000c40803c001940c004120040305c2c1340a820000a40a02410004030401e134018401e0040904410004030401e00407034000c40082c000a4048200007403014000440180802004
  | 4, 0, 1 => 0x180416254018381024411838440040808410004018381020403000080c40800008194080383e0040a070000a40a0783a0040304026044018400004401850381b40d048020040a0242c0040483816004
  | 4, 0, 2 => 0x18381030417820000c40a020260a40305c1e004170481013401838102d40c004000a401850262c41580416004018a8160040186000294018040028401860021b4018041627401844160040802000264
  | 4, 0, 3 => 0x90383a004080e41e0041c0401e004170dc100040185038274080381a1b40c0241c004018040036401850382540a0d410004018d01c1340a02416004030503827419848380040900464004018c402004
  | 4, 0, 4 => 0x30403604407020780a415860020040187000074080e40004403058263d401838782c40a024101b40a024002c40186002274018602200401838103b40a020003a40306002274030401e1b40180416134
  | 4, 0, 5 => 0x1850004340082416004080bc101b4080bc002c4080340042401804103c40182026074018503841401804800040a07044004030401e3f41a0241c00408038003e4018503800415838160041585010134
  | 4, 0, 6 => 0x1804102d4250501200401804161b40a024104940183810484030141e0040182078424070205a0a40a024102740a024102540188c020040a11c440040186002134230388a004018385a2c42205012004
  | 4, 0, 7 => 0xa070120040182c00294
  | 5, 0, 0 => 0x2838100029a80c1c080586d45c1207020a4a030702c002c5030040a1609a818a20025831420510012c32a032803810005080389e002728b81c080013540c0e098b018a1007020260a5080385e080028401c13160654064c0082000a0609000584b5
  | 5, 0, 1 => 0x18081c0800284002392f0014ba10070204ea100409484195030401c1d12a818b80e04001494030a00400a062d84010135019681c0b00280c280800165406580085800a0608038ae005031581c001629541c080002940c100415084a120702044005
  | 5, 0, 2 => 0x3014100021280c286304001420081390832a44080e41c1b530838101b0528503c0831001456100400084a10008e42c1b50184010542129841c001602940c10070744ea06300381000500018200f0020040a160006540c1007020bea380805800295
  | 5, 0, 3 => 0x18401c1d13a8682000351094061007020bea4a080384469501850100025a80c28081290940601040000ea10320203668508190002c3428407216000a541c080580014a103382000665030403a00212840720e0419545c103206c58a031a1441c005
  | 5, 0, 4 => 0x8038106d0ca8406a0e0400140c1007074a8a4407188360c5018403a0021280c1c0816801406100091c00a1007020781950304802080da818200e040fd488580708800a0609004002c503040380e13a80c2808139094d81004000d6a031a038362c5
  | 5, 0, 5 => 0x3040bc0014a868200e001d140c1007000e6a100717c580a5030dc1c08002868e40e000b1420710400014a1007020267050181830010028401c08111b540003070207880602820264253785c1c080028182408000a540014048200080608038dc2c5
  | 5, 0, 6 => 0x800472003ca840f0390704d4680e000b014a030a038106d5018401c1d2a280c201c0010940c103186ceea7608190640053a83810000ca81820160d8a545c103202026a380800058425018401c081fa80c280e040f140c100719458a03080701c275
  | 5, 0, 7 => 0x31c810002128acb00e0400140c103c03836a063e8388a005030503c080da8e02e0e0400141c08001c018a7c07020000a5080e41c083da818281e000b14061007000e6a101c82036425080e4002c2128141000210654061007000f4a1007020445f5
  | 5, 0, 8 => 0x8038100029a840720e002094200e040fc32a034083810005030401c0840285c720e0400143010008e400a7f0702000195019301000212928200e1109d4000608000088100f02000685018501c082fa8b8201e0406d40c103f03800a2e08078002c5
  | 5, 0, 9 => 0x1804100b0028405e08001a140c100082c4aa03081e01c1b5018503c080da8401c080021940c100702048a063a8386400503040fc8500280c281e000b1494101100084a781c838000c5221d41c6200284010004206540c100085906a06070207e0c5
  | 5, 0, 10 => 0x30401052212a24240e04001406140082026a100085800195030401c7b16280d100e04001406100702100a032c0383a00501840021609a8400264190014200e041a432a06080043679503038100043a85020390404d40c0e001e818a03081f81c005
  | 5, 0, 11 => 0x3040020014280c1c0800235434120702000a060c040021b50305c1c0016280c020e05801472050702036a8c080382619508038101329a80c1c081281d472050700058a0e310001882503040007914aa2c200e0e80141c08000f514a101c83816005
  | 5, 0, 12 => 0x30412000162818f00e0d831406140085800a1007020003a501960380e002840f00e0002940610070011ea1047038c40050a078100005280d160e0406d406100d8b084a0345838002c50303810001ea8182e0e0406d4c20e0417c14a03070204e075
  | 5, 0, 13 => 0x80241c0016280c200e0425540c12000b084a0600858260c5220401c6234a8182810098b1420010b04c32a0307020009450d041260e002818fc0e0003140c101502c00a060c040002950304120080da80c1c22058014060e4902000a104883810005
  | 5, 0, 14 => 0x80005842052818200e040b5466120702000a0602838362c50303810131ea8401c271602940c100420c84a7608264c40051984010002ca818200e09a6140c100404c84a034b8381000507020000c29a80d2c0e04001420090702036a060902036425
  | 5, 0, 15 => 0x30401c9e162819180e4e801538100718800a03070205a0750304918010028401c640e8014200e0417d36a06080383a00501851340800280c200809909402160003032a060d8b0840c5080203642052928b00e110014201b1610832a8b07020000a5
  | 5, 1, 0 => 0x30c420010028401c082a065406a20702000a1050838002c50d0410a0035280c1c080589548810071884aa2b0803810135018401c1d002a802064000b1420900406c32a9f080381600508240002c0ca800202f0400100c100702060a0e040007a195
  | 5, 1, 1 => 0x3040021632a8ac280e040014200e040b432a10072644400501840380e0028e0200e0406d40c7d0700058a030402c00425031181c001628e0200e000b140c080990818a100404c8419501838100b13a80c200e4f0b140c100b0fc52a1000a64c4005
  | 5, 1, 2 => 0x30d0200e09a80c280e040b5488101c80084a6104000840a50803810a40529601c0016029546100718800a61080042c005308381027052800060e040b50200e0e80032a10008e532005018381000142818e40e0d8b1406180702036a030c038002c5
  | 5, 1, 3 => 0x30407e2c212840380e00065406140e02000a060800400365018d01c271628b82064041ed406140707400a1a08038007a501a2c02080028181c082413540c10070214ea1050838bc005030414c001628681c003503140c100e03882a0352838002c5
  | 5, 1, 4 => 0x1840380e20a818205142801488050718800a031a000584250c0381000052818240e041215540e0417c14a100e0384400536040101b542840720e098b140a0e0404c32a060803800a95198403c080da9b02000162a1488100703400a3308078002c5
  | 5, 1, 5 => 0x1c838002c06281820010b1ed40c104286c58a060826400295018181c081e2819580e0406d406140e03800a101c838bc005030501208002819580e000b140610042ac84a060b838103f522188004206281820014c86d40c05070c800a2e081908a005
  | 5, 1, 6 => 0x30401c0021a8cc241e0400140c103c0384aa441c8141c005030503c0812a8181c080d935402390285800a38081901000503038002c26a840221e0400141c085700032a06080041e0050304010652128e41c080d831420082f90814a030a2b410005
  | 5, 1, 7 => 0x18396008002a7c200e0406d45c100f0204ea9f08038002c5030481c080da81820010584d40c120700058a0608144364b5018c41c08002818281e0409d40c120714858a1007020c46d503040545e0028182e010b001406140482000a06082bc1c005
  | 5, 1, 8 => 0x304002b409a80c20780709d406140f0204ea1007020c45f522040120e00280d660e000b140c1000a3800a12070206400508004121600280c20af07001406100700086a2b0803810b25018503c0812a80c20b104001406104282000a4a0a03844005
  | 5, 1, 9 => 0x5b8401c08002ad8200e1100140c460082000a1433820000a5030404e2c21281802050b06d420010580032a03081e000425030401c085aa80c240e0406d40c010297800a060809458425081e1220e00280c240e000b1428010482000a101507810005
  | 5, 1, 10 => 0x1a2c1c0812aa84fe0e0400140c10041ec84a035d838100050186002080028401c4711001406140706c58a440803800ba53a8e41c08002800060105801006b90700058a104802000535030142c0014a80c28470400140c0507020caa035c038002c5
  | 5, 1, 11 => 0x30408a00212818300e1100140c100400178a5807020be0a5171f4c808002818200e1e0b1472050400084a034583810275018404e2c21280c1c08000d9406140082c00a030803810b553b04072160028190a0800031420850400032a1000ad000195
  | 5, 1, 12 => 0x803810005ea8401c084186545c120702036a06080040004501860020e002818f0002103145c120700058a0330838101b5030401c6d16280d160800109406610700058a3808038103f5030d01c003a28481c080002940c170400084a063c0141c005
  | 5, 1, 13 => 0x18d01c003a2838362c06065420090400084a1407020360a5018601c22002818ea0e000b14280e000b014a062e038002c503040f00e6028197e0e000b142039070207ea7f1c83810005030401c005f2840120e0409d420a10085800a120702000685
  | 5, 1, 14 => 0x8038101b38284002390b001406146102000a10070005870501860021600281958010400140c050406c84a0602800584250304982080028180205001e5420081390814a030718816005030401c5f16280c200e368b1470100085800a06081c410005
  | 5, 1, 15 => 0x30401c3f162868200e0031540c01040009aa063f838002c5083101c0800280c281c0f001406100717c58a8c080e41c13503078100003aad8200e0409d406103882000a030a000584b5030401c3209a818200e0030d488100718826a032c1e01c005
  | 5, 2, 0 => 0x8004721609a818200e0d9e940c18070204ea030f02000075018401c0061a81824010400141c080983032a100483810495018d01c080da8401c0836829420c70711400a060900410525081e0720e0da8418c0e0400140c10000b108a100400178195
  | 5, 2, 1 => 0x30402c0014a80c1c084e80142039070204aa0608038106550184802080028401c620da094200e0417c14a6108038362c50d1c81c080028403c080032540c100702190a10508200042501960002c21280cf80e04001488101c83826a0608038d22c5
  | 5, 2, 2 => 0x1860100021280c20010b06d488390700018a011c858000c51a038100005280c20012f00140c120082026a4a080241c005080e41c0813a960120e0400140610071a458a030c03810275031f410002128188c0800109470100400084a100702000ca5
  | 5, 2, 3 => 0x304002400028401c001614d4b0080010814a036583810005018402c0014a9901000061a14061007020caa2e32020360c50185002080da80c0c0e040b545c64000b018a06081f81c1b501850020016280c200e0432140c72000b084a100e0241c005
  | 5, 2, 4 => 0x170480208002a840a0e040014c2100702026a0330838105f5198403c0813a928200e002e940c100b04c52a9f080042c0050304002081e28401c080680140c100404c0ea030a02000295030401ccc0028401c080d94d4061031800eea3907020003d5
  | 5, 2, 5 => 0x3040002c21281820780704d40c10070219ea030803998005030042c1b06284002160d865400030a0700081000858000a5080e41013212818200e0433940c012f00018a0208038c400508004bc000ca8b8202f040014200e041a414a060700058cd5
  | 5, 2, 6 => 0x80701c620028181c080d8f540c0e000b07aa0631800ee0c5688401c08002840c6003b865434120700058a060b000520c503041a0160028402c001486540c0e0419418a1007020ca195220401c220da8501c082f829428010400014a380283810005
  | 5, 2, 7 => 0x3041200800286820390700140c08001089aa063c038000c54f8401c0812a818207e0012d40c100715058a140f02000195030481c0812a8b8ea6404001472080010818a0308004007950305c1c08002818200e22801466100f020a8a066903810005
  | 5, 2, 8 => 0x1c8141c0809a80c240e040954200e128b032a100e0e41c0050185c1c08002a7c200800109406100711400a10048381000503040100f0028182408291095540e0400014a060804c58425081e01c220028503c081100140c100084cf2a060903810275
  | 5, 2, 9 => 0x33581c0b0028180a0e000b1406d50702000a0309038102750305c1c0809a80c20900400140c180800426a2b08038101b5080384e2c0ca8ac200e000b140c106a02000a0308038a82c501850f00e0028cc201e0e8014200e6980136a06080385a2c5
  | 5, 2, 10 => 0x8038109505280c680107001406140709458a332c0781000508038107b0ca818200e07801406120400084a066b838100050800058420ca81846100080140c01001e418a06080383a1b50800400790ca81802054c80140c750085800a06008dc10005
  | 5, 2, 11 => 0xb83810000ca8181c45000315b01007000e8a18080040019501818020b0028401c45000654de100702000a060803810a45018381040002840120e0404d466100e07800a030a0384e2c50d0401c1b3528400216001c152e0e0400014a39028382c005
  | 5, 2, 12 => 0x19841c0813a80006180080100c900400018a0608039b40056c9181c0800281820010b0fd40c10009f800a100708800825031fc02160028401c082a02940c050704c58a06080701c1b501850101b21280c280016109406100707436a031a03844005
  | 5, 2, 13 => 0x30481c086028501c081382940c120702060a03080701c1b5030401c323da910200e311ed40c10041b484a14070204a0a501984100021291020620d909428090702000a030803810a450a04010130ca81820081e109420090705800a060803c2c005
  | 5, 2, 14 => 0x31c81c001628401c220036d4101b2103032a0355038105f508004720b002818200e041214002c2103032a100899010005031d410002128501000210294200e0e80014a101c838362c502838101b0ca8141c0016065406100736800a380803810005
  | 5, 2, 15 => 0x7021be0005280c8814008014201c0700014a4a08038441b50800472b40028181c08003794200800108e0a10070783a005033741c080028b82064040954064c0700058a0608020be42501840106d212818e40e0406d40cdc0700058a060802000045
  | 5, 3, 0 => 0x3040021612a81820517080140c100714858a103c0e40042550838100006281820081f90940634070204ea063f82000425030400200702a40100006065406100417c84a100085800535019c81c0016280c241c07001470100702026a035283810005
  | 5, 3, 1 => 0x3040160014a9f41c080006540c10041a484a2e08190105451c03810000628182001040b540c1000108f4a060702000e2503040021613a9301c08000294061404000d6a06080442c0050188c1c08002840720e0420d40c100082c36a031a02000425
  | 5, 3, 2 => 0x3040a263002818200f000a540c010b0007aa06460402642503038105226a98420080d909420620010904a0307020360750300820010029842000161094060e000b00ea0608214101b50304002b40da81820b1000b140c104280058a1a081e01c005
  | 5, 3, 3 => 0x1b8c1c0800281820014c84d434100099000a060b8580029501850020813a80c28670400140c100704c58a030a04410005018401069212818240e0d8b140610008584ea06082d00029502838100038280c280104095406100885800a030800532005
  | 5, 3, 4 => 0x8020004229a80c1c08001354200e0d8b014a330a078100053c0e40a0e002840720e0b04d40c05070207ea06081f80042517040c81d002818200e04391406105880058a0308214002c503040a20025a818200e418b145c053202000a06081e036425
  | 5, 3, 5 => 0x30053200062800200e06801020014c80032a030803810e4508240100074280c20510012d4200e04001cea0673038002c5019601c082fa80c240e0414941c080001c14a0308038262c51c83810130629b010005403140c1007021caa5d0803844005
  | 5, 3, 6 => 0x1ae01c08002818b4100b04d40c85000b018a06758393a00508214002c0caa7c200e0404d40ceb0900400a030305038005030481c0809a910200e1109d456140082000a0608005d40050185054080028401c0d002095d2100702000a2b080042c005
  | 5, 3, 7 => 0x181000210f540c17000b084aec08020006b503040002c5e2910202200109406b90702000a9f0803810835
  | 6, 0, 0 => 0x18501c0800109806100e0381000601841de080010980c10001e4584260304002780700180c0e4c820000c600018200e040f140c10040c8004260803932080006580003080204e425030e40a0e04001888100418800426030401cee000b180606080384e2c60800472080010980ced08038101b6
  | 6, 0, 1 => 0xb8240e04001420080b0008419603050200e040f19e21007020004e6030381000063a180606080203642600018200e041b540c8c081e01c0060824010000c939866100719010006018401c08003c1806060800058426019b0200e040018004408038c41b5030141c080b00180c107503810006
  | 6, 0, 2 => 0x38002c0606540c1004838100060d0401c08000658001407020000a503040f00e001e980c0e04001e80c6220401c62001099ea0608020004260803810007a06581cf30400018196018401c087900180c080b000840c6019601c083100180c100700058746080e41c08000b180ceb0903810006
  | 6, 0, 3 => 0x18401cad0400180c1000820364260304002001610980c10070204e0a6018401c00161d1894100702000196030401c08003d98000608038105f50000c200e041b540c100406c8477603040002c211dd8000e0406c18195032302001320018b4101c838100060d0181c080003180c1028838362c6
  | 6, 0, 4 => 0x360181c080003180c8c08020364260803810007806580c10000b08419603041f00e040018d81007020001960702000420606580c8c0800058426033bc100021031820ef04000841967b8401c083100180c1000838107b6250401c0811001800060282000425220401c993100180c102883810006
  | 6, 0, 5 => 0x30481c084e80185c0608000584260304010fb00109802390283810006019601c080b00180c1063838002c601840120e0400180c81080381000622068200e0400180c100702000fa6030401000210a580c10073e4002c603040101b2106580c0e04001e00c60304010002102980c4c0802000426
  | 6, 0, 6 => 0x3040540e000b180c100702000fd6018401c081382980c107e0200042603040020e00209894030a038100061a0401c080006585c0608038107b60305c020e0400180c1004000846860000c200e0417d40c0e043c8000c60803810f20006585c060802036426030401c08002e980c100707810276
  | 6, 0, 7 => 0x7020000c0cba18880608020364260184010002102980c5a08038101b60000c680e0400148806080005842603168200e000b185c1408190100060304010ff0010980c1015038101b6198401c080006596c0608038100060304002080580180610288381000600018200e040fd5fc1007020c4006
  | 6, 0, 8 => 0x8004120e040018061007020362c6030395a0800031806100702000ba600018200e001e96000608038100066c818fa0e040018200e5682000196018401c1e0409d80c14080041013625110200e310018880608038107b62c04010002106580c88080381000617018200e2280180c1007188362c6
  | 6, 0, 9 => 0x30401c08002358206707020000a6030401c080d93980006080042c005030401c0016139806100f0200042603408200e0400180c10008381600601ad8200e04001866030a038100060000cb00800109406062c038002c6030401c081281d80d010803810006308401cf30400180c1000ad010006
  | 6, 0, 10 => 0x83818200e0400180c1007418002c6018401c47040018006108038101b5030481c08000b180c8b08038101b6030401c0016415800100718800825030040a0e0406d80c10288382c00682018200e040018006108038002c50322c200e000b182103508381000603040a2001612d80c0102838002c6
  | 6, 0, 11 => 0x30401c0800251806100400084a866c018200e000b180c1004000850860a04002080006580c1007178002c6030141c08000a580c5107020000c603040f00800109820510702000196030401ce1000b180c1007248100061c018200e0400180c10070220c1b60305020010b00180c103c039e6006
  | 6, 0, 12 => 0x1931de0e0400180006081f81c0053b040720e0400180c97080381000603040110a0010980c9608038100067b818200e000b18b49f080381000601818300e0400180cd608020004260000c20010b0014c210070200042603041260e000b180c1007058362c60001820780706d40c100702001096
  | 6, 0, 13 => 0x304002087700196c0607020000c6000401c080014d56c100702000196031601c0800029821031c838100060001820010b04d420080010832686030401c080043180c0e0406c580c6000b8c80800031400030a0041000508038101b1606580c1007020c4136030421678070018200e04000580a6
  | 6, 0, 14 => 0x788401c081100180c0800109500c6030401c080d92d86606080781000600018201b1610940c1007000584b6030401c080043980c1004000850d603050209a04001820a1008381000603041e600161099fc0608038002c6030401c630406d9b20608038002c6030401c63000b19b00308038002c6
  | 6, 0, 15 => 0x7f00c200e000b180c1000944002c600110200e11001400060802000425030421e08001098ec0608038002c6030401c080b04d8d81004188004261c040020e040018200e0406c324e60001802160003140c10070205a076000400216000654200e000b0324e603040720e0404d8065807020000a6
  | 6, 1, 0 => 0x18501c0831001866030807810006030401cd3040018061007000584b608004720e040018000607020003d50316c200e0406d80c1007020011060316c200e000b180658070781000601bc4280e0400180c1081838002c6030401c080d9a9806100730810006030401000212098ec0608038101b6
  | 6, 1, 1 => 0x30e41c080003180c1007020367964b8401c080006580c0102990100060304010002144d80c1007000f22c6030402c001612d80c10890381000646040720e0400180c10070222200601840380e0f00180c10070206400617018fa0e0400180ca2080381000603040a208000a580c100702016256
  | 6, 1, 2 => 0x7a818200e0400180c8c0800084776018401cd30400180d1608020004260001820080990940cd62c03810006030422a0e040018061007190101b603040100b001098061007190002c6080381016000658061007000586a6030401cf3790b180c1000b1c10006030401114001098200e3202064006
  | 6, 1, 3 => 0x3041de001612d8000608038102d57883810000606580c1007460002c6030401c080d9dd80c100700058776000401c081286540c100745c1000608004720e0404d80c10070200028603060200e0406d80c8c08004004260800472080b00180c1808038002c67f0401c0800029806100702064006
  | 6, 1, 4 => 0x4010002106540ca508038002c6220182000211dd80c1408038102d600018200e0e80140c1081838bc0060a0401c081286580010070204e19503040020e000b180c0e000b0960c6000ac200e0400145c1032020002c6018501c080b0018200e000b096196030401c0016465834060800058426
  | 6, 1, 5 => 0x3601820080d90980c0e32000580c6018401d170400180c1007020441b608038c8080002985c0608038002c63601820001610988810071882c0060000c280e040954880608004004260322c20010400180c1007088002c608004720e0b00180c0e000b0d40c6018d01c08000b180c100702000296
  | 6, 1, 6 => 0x3041e400161098200e040c80019601840020e0406d8880e04188000c6170401c640406d8061000838002c60000c280e0409d4023907020000c6170401c64000b182810040008419600068200e001a9420011cbbc10006030401c08001a180c10008220c00603038c8080d83180c14080383a006
  | 6, 1, 7 => 0x3040020e098b1800030a020004250304002080b06d80610070005819622018200e000b1806060a038002c6030400216000b180d1a08038100060000c200e0e80140c34080005842601851de0e0400180c1007021fe0060304002082f0018200e3202000686082841cf30400180c0e040c8000c6
  | 6, 1, 8 => 0x3048020e0400180c1004000846b67884010620010980ced0802000426018401c081106d8062e08038002c6070202c00060658061007088002c6030401c088e001806100702000296018401c080d86588806080053200601818280e0406d80c1007000591b603040020e0013980006080701c005
  | 6, 1, 9 => 0x3040020e2f00193e8c08038100060011020620010940c1007478002c603049180e04001806107e0381000603040c608001dd8881077838c4006030401c08098a580c5a080042c006018401c08001a180c10070223a0064f840020e0400180606080204e426030401016000a58062e08038101b6
  | 6, 1, 10 => 0x80041c080d86580c0107000580c6080041c0800029820010700058196030401c080048180c1000bbc002c6030423e0e0400180c103f038002c603230200e2f00180c1007021dcf4601910200e0406d80003080701c00503040020e0b06d82039073cc1000601910200e000b180c14082b410006
  | 6, 1, 11 => 0x260401c0800065918100702036196030501c080002988806008141c0060803932083100180c310803810006460401c001606580c1007020010867783810000606580610043b80042600040720e0406d40c10070580029600040720e000b1400050702000195030041c080d8318061004000846b6
  | 6, 1, 12 => 0x30401cb00400185c100700058196030401c08850018060608038106d622160200e310018200e04088000a66c8b820640400180c0e04000520c603041a00e040018200e040005219603038101b0606580c107782000296000200042060654ec063a8381000603038002c0606580c102880058426
  | 6, 1, 13 => 0x8038105f0002980c109103810006080383c0800065806103c038100060316c20010400180cfc07020000c6030401c0800485800032603810005030381000061a1820390702000426030401c08128b18200e0400032686170181c080d83185c100702036196170181c001603185c1007020000a6
  | 6, 1, 14 => 0x30418e080010980c1208038002c6030401c9a000b1888100702036196220181c00160318200107000324e6220401c08000298061407020000a601930280e0400180c107c82000426220401c00160658200e0f0204400600128200e110015e21a0803810006032cc200e000b180c10070204e2c6
  | 6, 1, 15 => 0x3021dc00210318941007020c400603160680e000b182008770008419692018200e040018c210070202c006030401c080043580c10070203698601818200e0417d8ec2e08190100060304010001610980c1208038101b6030401c080048d80c10008200079603168200e040958880607020360c6
  | 6, 2, 0 => 0x18200105801406061a03810006032e4200e000b180c5a0802000426018401c08138b180d033f83810006030401c089300180c1000bbcbc0067881820001610980cb808038002c6018501c1e0400180c1092838100067b818200e8f00180c0e04001500c603040540800109806100099010006
  | 6, 2, 1 => 0x30400208001dd8200e0400033206030401c00161098061004000584260322c200e0409580c100702000826018401cf3000b180cbb08038100060306020010400180c10070208a00603050200e0d8b180c1004188364260304002640404d80c103100058426360401c083100180d270802000426
  | 6, 2, 2 => 0x18208504001400060800568005030401000211398ec06080042c00678818200e228018000308038362c501818b0080010980c1004000852869200c200e0400180c100702000366031e01c080003180c1000c60100060803810000386580c140800416006030481c080013580c750083810006
  | 6, 2, 3 => 0x30401c990406d80c18080041c006080041c08001c1806100743c10006030401c08004a580c1007264002c6030401c088a00185c063a838100060304206010b0018006108020004250322c200800109800030702000075030040a080010980c12073cc1000603051ac0e040018c2107783810006
  | 6, 2, 4 => 0x1704002640400180c100702036e8603230680e0400180c100417800426030401c08004ad80c100700058e86018501c080001d80c103c3bc1c00600018240e0406d406100702036426080395a08310018000609038002c595018200e0400180c0132020000c6018401c0016109806100702000826
  | 6, 2, 5 => 0x30401c080036d80c1000838103f603039e60016031888d608038100067b8182008001098200e79820000a608039e6001606580c7f008381000622018ea0e0400180c1004058364260181820010b00180c8c0803800776030141c08000b180c100b0005842603041200e0400180006081e000425
  | 6, 2, 6 => 0x401c080d8294340608038101b6030401c080014d800100706c58195000401c00160294340608038002c6030401c6205801a5a06080381000608004f0390700180c100700058f4603020002c2103180c109602000426018401c080044d806060a0041000608020002c2106585c8c0819010006
  | 6, 2, 7 => 0x303a1e080003180c1081a68100060304003180b00180c58081e01c00622018200e001dd8940608038101b67f0182008001098940608038002c66c8182008001098341007190002c60306020010b00180d2f08038100060d0401c00161a980c10044b800426000181c1b16031654030803810006
  | 6, 2, 8 => 0x33ac200e040018d80608038101b603038101b210318200e0406c8419636018200e000b180c0e000b0840c6220182001070018200e04000840a698018200e040018200e000b0841960303810000620980c1077800584260803810000ca09806100702000db60d0182085000b180c1408000584b6
  | 6, 2, 9 => 0x3b01820080010985c06080042c00622018200e110018940308038002c6019601c08000b1806103182000426030411c0e040018200e04000149b65b0401c08310018200800108324e60323020010704d80c100700058c560304002160006580c8c080042c00601868200e000b180c100719010256
  | 6, 2, 10 => 0x22018200e041a58200e0402c0019650018200e0400180644080041c006030420608001098660608038101b60a0400239040018660608038002c60304010003510980c10778388a006030401c08004c58200e04000146662500c200e0406d9fc0308020004260303810000644d80c3408038101b6
  | 6, 2, 11 => 0x2201820010704d8ec060826410006030401cad000b188806080042c0068b0401c080006580c10070200133603160200016109820900702000196000401c08098654200e0406c32e860803810000ccad8200e000b032e86030401c08001ad80c8c0803a3c006031f0200e0400180d320803810006
  | 6, 2, 12 => 0x30401c084e8018660308038002c6031c81c08000b180c12080041000603040029a04001806440803844006220401c62002099ee10073e41000646040020e00065800030702016005080041c080014d80c8c08005de006030426a0e04001806100719010276018401cf2000b180d340803810006
  | 6, 2, 13 => 0x818c10002106580c10008381025622018200e8f00180c100702001386018401c08001ad80614070201600622050200e3100180c1004000853760803810000c94d8340607000580c601840c808001098660308038101b60d0401c00160658200e5a02000196030401c08001d180610070226c006
  | 6, 2, 14 => 0x2201820017780180c100400084776030502001000b180c340702000986030401c081286580c1028838101b66c8418e0e0400180c10008381027603040ce0e0400180c18080200042603040a20e000b185c06082681000603040220e040018941007020000a60318c1000210318061007021dc006
  | 6, 2, 15 => 0x2e818200e0400180c1000838009860332c200e0400180c10008200042622068200e000b180610070200074603040002c210a585c060803810256001841c08000295380608038100060004002390b00140c108c0200042622018020e0003185c10323cc100060305020010406d888100083800196
  | 6, 3, 0 => 0x340c0a0e04001800103202000685030401c089d80180c0507190100061a0401c00160658002e08190101b503039e400160318d810070200068617018200e0409d80c14080200029608039e400160658002e08190002c5030401c081109d8ec060283810006034e8200e040018200e0400033396
  | 6, 3, 1 => 0x18401000211dd80c1007020002c60319010002103185c06080200042622018200e04095806060a038102565b018200e0406d80c100408800426198401c080002980610008381027601840ce0e0400196c0608038002c601840a20e000b18200e040003331601840220e0400180c0107020003d6
  | 6, 3, 2 => 0x303810ee00031800060900410005018400208001098200e043b800196018401c081386588806080381027601818280e0409d80c1007020013d67883810620003180c1707020002960000c680e000b14f81007020001966c81820ad040018b61004000841960304002990400180d3c0802000426
  | 6, 3, 3 => 0x304002080990980c10000b084a8601840100021065888060802000426030410a08000b1806060a0200042608285de0e040018004407188000c5080e41c080b001866100707810006018b8200e0409d80606080383a006018601c080b0018061007020442760304002f30b0018ba030803810006
  | 6, 3, 4 => 0x18200e0419540c109f83810006030401c08004a180c467783810006000401c082f82940644080381027682018200e000b180c109f038002c617018200e041518062e0802000426030400208003d180006080042c1b50184010220010980c100406c84a86170182099040018000608004bc005
  | 6, 3, 5 => 0x304054080b0018200800108ee19601818201c0700180c1028820004b651818200e0400180658071901000603042800e04001800060818c0077501bc4200e000b180c5107000580c6081441c001606585610008381000603040111e0010980c1007020262c6000182016000a5406101503810006
  | 6, 3, 6 => 0x30401d420400180c101c838101b60004072080010940c5a080381013603040720e000b180c0507020001960300410002103180c10075041000608004100021065820397783810006018401c083106d80c100702001056018401c62000b180c0800108ee0c60191020080010980c1007214002c6
  | 6, 3, 7 => 0x331c1c080003180610a0038100060305c200e0400185c06080383a00603039f208000318061007020004e60302000420606580c1007058002c608038113b0006585c06028381000600018281e0400140c5a08038108366c018200e04001918100400084196030401c001643183406080041c006
  | 6, 3, 8 => 0x30040a0e0404d80c2a07020000c6220180a0e0400180cd50803810006030040a080b00180c10153bc10006030401c622f0018060626038100060305020780700185c0604000840c603040a20e0012d8200e0400058196030401d43000b185c100400084196000b8201e0400149406080041c006
  | 6, 3, 9 => 0x18401c16000b180c10a2020004262204010002106580003081e01c0050000c281e040014b41007020001966c00c200e040018940608038440062c040720e040019e20607000580c6018401c082f0019e21007020000a6031601c08110019e21007000581960d0401c080020980006080384a2c5
  | 6, 3, 10 => 0x2500c20010700180d45080381000601960020e0400180c34080041c00601bdc200e0400180c14080384a2c60303810620d83180c0e31000580c60304820080010980610070202c1b60803810620002980006080384e2c50304002ad0400180c100706c584b6018401c08001658880604000840c6
  | 6, 3, 11 => 0x30401c640d8b180c10070228e0061701820ad0400180c100702001466030401c1b161a980c01028382c006030401c0820001806580702000196030401c081290980006080005842503258240e040018662e0819010006000182001001e5494060803810696018501c08000b180c100400084986
  | 6, 3, 12 => 0x3b018200e04001806d9080381000608004720e000b180205070200019603050200016109806100718c10006018b8b00e0400180c0102bbc1000601968280e04001894030803844006030401d4804001870100702000296019601c081100180c10070204e426030381000061398200e0f020c4006
  | 6, 3, 13 => 0x2500c200e041a5800060c0400200500018200e228014061077838002c60303811060003180c5b0702000076030401c081906d80c10070c8002c6220401c083106d80039028381000501841e6080010980003080384e2c5030400251040018881007188002c608004720e0406d80c140802036426
  | 6, 3, 14 => 0x303810160d8318881007020004e60803810160d86580c0e0b000580c608038101600029800063c038000c5080382c0016065806442c038100060000c20080d90940c0e04178000c6018401c080012d8060608038362c608038105e000658203907020002960000c200016109400060b83810005
  | 6, 3, 15 => 0x1824080010940c100400296426030401cf3043c99d803080200042603049de0e0400180676080381000607020002c06065806144583810006033ac2078070019ee0607020000c67b8401c080006580c10a503810006030401d490400180610070204e426018181c080001d800060824010005
  | 6, 4, 0 => 0x401c0813829420f304000841967f0401c080006580c1007190101366c8181c080003180c10075301000603038c608000319e2d608038100066c8401c08000658200e318200019603041de630400180c100702000c963b018200e0404d80c8c081441c00601842060e04001800100483810005
  | 6, 4, 1 => 0x30401c001602980c4c08038002c625018200e0409d96c06080041c00603230200e0d8b180cef07000580c6030401c08001dd820ef07020000a6083bc1c00160659fc100702044006030429c0e04001806100702000796000180a0e000b140cf304000840c603040020e0d8b180c1007020014d6
  | 6, 4, 2 => 0x3048b00e040018200e0451c00196030401c080d8a5800060406c840c503040020e0400180c10070005829603038100025831800100406c84195030401c080d82980006000b0840c5000401000210294200e0400096196030401c1b1606583406080200042603041de080012d80010000b084195
  | 6, 4, 3 => 0x3041f80e000b19fc030a0381000603294200e040018ec100702000196030401c080d9a1888060a040020067b910200e3100180c050702000426030401c00161a180c1032000584b625018200800109806100702000c9617018200e0d8b188806081441c00607020000c0c93980c1007020014f6
  | 6, 4, 4 => 0x2d8401c080006580d0307020000c6018401c08001dd866060803810256253b4200e0400180c1004001e04260840c1c080006580610a703810006030401c1e0406d80c0e04000d40c6030401c1e000b180c7208038002c6018401c080053580c100713c100063b0181c08000318200e69820000a6
  | 6, 4, 5 => 0x30401d51000b18001048020001955b01820010b00180c10043c800426030401c082f8018660608038102762c0401c001606580c8c0800568006018401c080d82980c1007020007a622018200e0d8b18200e320204400603042a00e040018061007000580a62500c200e0409d806100746010006
  | 6, 4, 6 => 0x80381062002098c21007020002c6018401c1e000b1800032c038002c5030401c080daa1866060802000426030401d520400180c1007020011b6030401c00162a180c10008202c00603041dc001610980c2308038100060303810003c8318940308020004260803810003c86580c340802000426
  | 6, 4, 7 => 0x3040f00e000b1806060702016006000e0200e040014ec4408038c4006018401c082f80185c060803810136030401c08a980180c10009882c0061980c200e0409d9e206080042c006030401c0809865820080010832e86019b02008001098061007078101b603040020e0420d806140719010006
  | 6, 4, 8 => 0x1980c2008001098200e8c02000196018401d52040018061000838101360303810003b8318200e04000ee196030401c081f8018200e04188011360184002080b00180c1007022a8006019601c080010980c10070203607603040f00e0406d8ec060803864006030401c001601d830100702000196
  | 6, 4, 9 => 0x30400264000b180c10070882c0060338c200e04001888060803810136030401c08793c180c10008202c13600018e40e000b140cd608038101b60000c300e0400142001070200019603358200e000b186606080381054603040fc0e0400180c1408004102560303a30080003180c100755410006
  | 6, 4, 10 => 0x3601810002103180c10008e42c00601840020e0b0018d8100400084196018401c08aa00180612070781000608038102200065828101c83810006030401c63000a58200e0f020000a603042440e000b18005807020000a5080389e080006580610070223c0060304002640406d80c102882000426
  | 6, 4, 11 => 0x18401c220b00180c1208038105260355c200e0400180c100406c5842603040020e0b04d85c0e32020000c603040c608002a18061400838100060184002ef04001866030803810546030401c080013585c10779901000603040c808000a58200e04001d04e6ab018200e040019e21a08038002c6
  | 6, 4, 12 => 0x18b8280e04001888100702044006030401d26000b180c1007020c4256018501c0811001800101c83810135001b02008002a140c0107020260c6000cc201e0400156c060802000426ac018200e040018200107020261960300410160003180614070200019619818200e0e801820010405800196
  | 6, 4, 13 => 0x22230200e3100180c100700058826460400239070018000608005320052500cb00e0400180c581a0381000600018200e000b140c100743c002c6ac818200e0400180c10074782c00603040020e1900185c103202064006019841c08000298881000838c400601818680e000b180c14080a810006
  | 6, 4, 14 => 0x182085000b1406100726810006030041c1600031806440a038100060340420080010986603080383a006080041c160006580c1000bbc2c00603042160e0400180cb908038100061716020640400180c0e04478000c6030401c1b161098200e0447800196032e0200e0400180c100702036826
  | 6, 4, 15 => 0x1bc4200800109866032c03810006030401c080026d8000607020004d52204002390700180c500803810006018401c083109d8003907020000c5030401c082f82980c4c0800410006030401c001644d8020e0400018196030401c080056980c100702000e0603005de0800031820017782000196
  | 6, 5, 0 => 0x30401c080b09d80c10008781000619a2c200e040019d803080381000600018240e0414940d1608038002c61703810000606583406081441c0060304002fc0400180610041880042600018200e098b140c8c1a038002c6030401c080586d80c10070202c25622018200e1900180c100702c002c6
  | 6, 5, 1 => 0x30401cb40406d80c100702026426030401cb4000b1abc060803810006018401c082f82980c1007574002c603168200e05801ab80608038100060323020010706d80c1048020004e6030401c080056d80c101c820004260316020010b00180c5a082d010006030401c080052d8000608144004b5
  | 6, 5, 2 => 0x30400208002a180c10318005842603230200e000a593e14080381000603008200e0400185c103202000686af818200e0400185c060807810006030401c081f8a580c0e4d020000c6030401c080e8018061007020009b60803934080006580c140903810006220381000060658340608038362c6
  | 6, 5, 3 => 0x30141c083100180006080204a4250000c240e040014200e000b03282603050206304001834060803810006000401c001606540610070202c27601840021e0400180c10070200161617048200e04001806100726410006030401c080058180c103182036426018401c08001998200e0400130196
  | 6, 5, 4 => 0x18200813909428100700058196030401c080058980610040580042603040002c2590980006008142c00501818281e0400188806080041c1b678818100021031834100719010006ae00c200e04001806100702000e8678840100021065a600608038002c6030d02051070018341007020006a6
  | 6, 5, 5 => 0x22018200e000a58200e040008419603040380e0400180c1000858002966c818200e228018340608214100060305020080012d8062e08078100060305020081290980c100083810656018401c080e80180c10008200007601850240e0400180614073cc100060a0401c080d86580c0831000840c6
  | 6, 5, 6 => 0x50018200e000b180c1004000851060316c20001610980c10070205a00603040c8080d90980c100702000c5603040c800161098ec0608038107b60000c280e0406d4061a080381000603040002c351098c21000838100060000c280e000b140c3408038362c60803810000cd69806100702000f46
  | 6, 5, 7 => 0x316c20080d90988810073ccc4006788401c62000b180ced08038002c6
  | 7, 0, 0 => 0x30401cf30400058e000305020010400180c4c083bc1c08003b645c0608038100077b9100c100702000e0003040a20e0400180c10073cdf2080038006603080381000600018200e5682000c3303050200e04001c00062c0401000213000200e0400032e86000cc0c100702000cfe01818200e04001c004a018401c080030000c340803810006
  | 7, 0, 1 => 0x7881828100702000e0317018200e04001c000003040021600280c0c1007020440070001820080010950c7622018200e04001c0606080041c08003818200e04000584273b0b80c100702000e005b018200e0400180c8c08038c8080038182103008381000700018200e0406c58c00000b820640400140c1000838c8080039d80c100083810007
  | 7, 0, 2 => 0x3c4200e0400032c4403040020e04001c0c140803810160038b80c8c080381000700018200e0405800c06460401c0800065c5c06080041c080038680c1007020002c703040020e0400032e0646040020e04001c000308038106200300c880608038100077b818200e7982000e0001bc4200e040019e20608038100089b818281007020c4007
  | 7, 0, 3 => 0x18200e3202036c060a041de0e04001c000608038c8001630000c1007000586a6000000c100400084a060840c1cf304001c0c1007191e6080038b888060803810007000182810070204ac061a0401c08000b1c000607020c4000630000610070202c006030401c087900058e00030401c001612d800f10303810000631100c8c0803810007
  | 7, 0, 4 => 0x3230200e7982000e06080041cf304001c0606080381000213818205107020002c7000181c080b00018c000803810160006580003030401c080db000000308020004250000c0c100700058c0001841de0e04001800060803810320030000003080381027500110200e0418800c03030401cf304001c0010008e41c080030000c140802000426
  | 7, 0, 5 => 0xc080010818a06080381000211ddc000608038101b0cb0000010040008419500018200e0400014c0003130200e0400180006460401c080db0000c1007000581960001918100700058c00033bc1c080003185c0608039e60800380020ef070200019603230200e0400130e0003040020e0406d80006080041c00163018200e7982000197
  | 7, 0, 6 => 0x17018200e0400084e00018401c080002980044030401c00163018200e04188002c7030401c080010832e00030401c1e0400180c8c0803810002138000c107e0381000622018200e7982000ef1030401c08000b1c0c4c0a0401c080038000c100702000686000b80c100702036c06080041c0800109c002e030401c001630000c100702000296
  | 7, 0, 7 => 0x7bbc40c100702000e4a03230200e04001c0c1408038100003b8000cd608038100061980c0c100702000e44030401c9904001c0c10070202c001638000c1007020000760001820780702000c00018401c1e040018880608038100021380000032c038100050001820087700084c4a01818200e04001c00580803810000cb000880608038101b6
  | 7, 0, 8 => 0x18200e0406c84c00030401c0016109800060803810004130000c100743c10006198b80c100702000e0608039e60800109c0000030401c1b162928880608038100077f3c40c100702000ed978818200e04001c000608020002c2130000c10073cc002c603041de0e0400058e06083bd8e0e04001c0c10073cd34080038000c100099010006
  | 7, 0, 9 => 0x3040020e0418800e00000401c080006540c10073cc1000783bc40c1000838100070001820630400084cd903041de0e04001c001a030401c001630000c10072d0100060001918100083800c060a0401c0805801c00068b0401c080030000c10070201600601bc40c100702000e06083bc1c082f001c000608038100089b018b01007020002c7
  | 7, 0, 10 => 0x3c4200e0418800c000316c200800109888f1030401c080038183010070202c0070001820640400084c060840dde0e04001c0000018501c0800281820ef07190100070001868100700058c00030401cf2000b185cf1030401c080038002810070200019601818200e0405800e06460401c0831001c004403040020e0033c40c8c0803810007
  | 7, 0, 11 => 0x18200800108eec000003810000606540006081441c001630b80c10070202c00703160200e3202000e0608038101600065de20608038111e0038191810070202c0070000c0c100400084c0000110200e3100140606083bc1c080038182001070202c007030401d180405800e00030401c087700180003030401c0813b01820011c83810007
  | 7, 0, 12 => 0x3c40c100700058c4403041de0e04001c0c14080381000163818b010008381000700018202a0702000c0608039e60831001c00060803810001630005c0608020004261701820ef0702000e00030401000210658000646040100021301820ef07020001970323020ef0702000e00030400208001098880608038101600381820017783810007
  | 7, 0, 13 => 0x1802050702000c0608038106200109c000608038100027300c0c1007078100070000c0c580702000cf1030401c0800109c5c062c0401c08003818b41408038100070000c200e0400058c00030401c083106d80c580803810000cb8000c1007188002c6001100c100400084c03030401c0800029c00062d0401c080030b80c100702064007
  | 7, 0, 14 => 0x3f80c100702000c006c818200e040018000608038c6080030b80c100702000687000181c08000b018c0008038100016065800f7030401c080030000c10070202c1b600018200e0b00058c00000182078070014000608038105e003018288b080381000703040020e0400052e0608039e6080b001c88062c0401c0800380000610803810005
  | 7, 0, 15 => 0xc200e3202000cf1030401cad04001c00060803810003cb0182810071901000700018b0100700058c000316c200e04001800060840c1c08003001fc03080381000603041de0e0400084e003b018200e04001800100702000192730000006080203642500018200e0400096c000001820001610940006083bc1c001630000c107982000426
  | 7, 1, 0 => 0x1820010405800c2e03050200e04001c0003080041c080030005c10071901000603050200e0400032e0003038c808000318002e030401c08003000d806080200042600018200e0408800c060a040020e04001c0006080041c080030000c10074601000600018200e04000eec0003060200e0400180c107783810007a3818b0100702000427
  | 7, 1, 1 => 0x1820017782000cb6030401c080b001c0c8c080396808003800064408038100060001820010705800c06080381000212a1c000608038111e0031100c1408038100070345918100702000e00018b8200e04001800030803810220031100c1007020008270001820010702026c00018401c080006580044030401c0800300006060a03810006
  | 7, 1, 2 => 0x18200e0400130c06463b4200e04001c0006090401c080030000c100726810006001100c0e0400018c00220401c080006580c1007020002c25b818200e041882c007000b80c0e0400018c00170401c08000659e2060803810160038000c0e040001819600230200e0400032c0000040720e040014000600838100006300020010702000196
  | 7, 1, 3 => 0x3050200e0400084e068b0401cf304001c0000018401c080da800000308038002c500018200e0400084c03030401c08000b1c000308039e6080030000c1408038101b60001828100700058c000304010620010980c10778381062003801e206080200042603050200e7982000e0000018200e000b140c10071901000163818200e04000586a7
  | 7, 1, 4 => 0x200e000b032a2e030401c08000b1c0c5a080041c080038000c100702000f46030401c08000b032e0003039e6080003180c8c080381000163800200e79820001960001820080b00084c06080041c08000b1c000608038100074301820ef070202c007000000c120702000a00018401c080010980c580803810620038000c100726410006
  | 7, 1, 5 => 0x30401c087900180006080381000783000d8060803810006000181c080010818c000803810002106580006083bc10002131100c1007020002c703160200e0405800e0025018200e0400180c5a460401c08003800000607020360c500000200e0406c32a00000181c00160314000008038100005280034060803810006
  | 8, 0, 0 => 0x3230200e0400180c10008381000601818200e0400180c100719010006030401c08000b18000607020000c5000401c080006540003080381000503050200e0400180006080381000503160200e0400180006080200042503041de0e0400180c10070202c006030401c08310019e2060803810006
  | 8, 0, 1 => 0xc10070200042600018200e0406d4000608038002c5030401cf30400188806080381000617018200e0400180c100702000196
  | 9, 0, 0 => 0x60803810005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7001ffff0080e10e04063060dcffff8c0ff8a7a0e78e7fc1861f1a
  | 0, 1 => 0x9cf9f23c68c7e0a58584306f07bfa58a720000073fe78e0c0a58a73c
  | 0, 2 => 0xf97f8438488720e78e7fcff8ffe00000718ff8f8c0e78e7e0f90f840
  | 0, 3 => 0xa58a003c68c0c0a58a720e78e7fce79e0e5fff58c3000ff7ffd8ff60
  | 0, 4 => 0x18618003973f201801f001861f1eff8ffe0a58a000c68c0df187181f
  | 0, 5 => 0xc68389ffffc7e01871f1f5a758c3ff8f8c0e78c7e01871803027009f
  | 0, 6 => 0xe78e0c05a758dfe78c0c0fb7f8c3fffffe0a588720fd8ff78e78e0c0
  | 0, 7 => 0x1871f1b5a75ffc06807bce78e0e018718001871f3fe780080fff1883
  | 0, 8 => 0xc68c7e0ffef8c0a588738fffa7bc1871803397381f0000718a58a738
  | 0, 9 => 0xa58e77c000a73c007073fffefffa42040c0ffffffc00000001871f3f
  | 0, 10 => 0xa58a73dfb0f8c0ff8ffff1861f00000e77c1801800defdfe3fb1f8c1
  | 0, 11 => 0x1861f3f8488738fffffe0fb7f8c2f97f85fff8fffc3973f3ff96ff5a
  | 0, 12 => 0xc68c7ff0000720e78e0e4c680080bdfbf3fa580000f90ff7ff90f864
  | 0, 13 => 0xffff8c31861f02e79e0c0fff389f39738005a700801861f18000381f
  | 0, 14 => 0x210201cfffe7fcf90e0405a758c05a758c0fb7f8c0c68c7fc187ff7f
  | 0, 15 => 0xf90f840def58c3f90d840f90ff60186071818758437b778dfe78a7bc
  | 1, 0 => 0x6f07bc000073cc6840c0397bf3f1801f180005843fd8ff60e79e0e4
  | 1, 1 => 0x210273cdee87b8000001cfd8ff7cff800800680080fffa080f90f85f
  | 1, 2 => 0xf90ff7cffeffda1861f3a0010005def0080bdebf3ae78a080c68e7fc
  | 1, 3 => 0xff800801861802a58a000fff87b8000073c8488720c6887a00270083
  | 1, 4 => 0xe78e0e4c6847c0fb7ffdb1861f3efffa7a0ff8ffc0ffe0080fff40c0
  | 1, 5 => 0xdefd8c3a10e040c680780fd8f840186181af96ff7f5a758c23970000
  | 1, 6 => 0xfff0081fff87a01861f1fc48c760fb700801801800c68c0c0bd8bf20
  | 1, 7 => 0xffff8c05a778c7000ff7c3971803f90f8655a75ffffb0f8c0fffffe3
  | 1, 8 => 0xdee0080ffef8c05a71882e10e77c5a758dfc68c7c0e78e7e01801f18
  | 1, 9 => 0x1871f1b1861f1b048073fa58a73fff81f80007073f000001f1861f1b
  | 1, 10 => 0xf90f843fd8f840fdeff7ac68e7e4a58a73ff91f841fff0083e78c7f8
  | 1, 11 => 0xa10a73c06e07bef90f845f9058400000003a58a738fffdffaffff8c3
  | 1, 12 => 0xff7efb7f8c0e79e0e4e79e0e0f90f84306f07bac20c0c07b778c7
  | 1, 13 => 0xdeedffa3973f1ffd80000ffff8dfff8fffcdc8df78f90ff7c000c760
  | 1, 14 => 0xfffbfbe0001803fff209c2112005bdebf3e5a75fdbfff1f9a42140c1
  | 1, 15 => 0xa10a01cfffffda0004041dee1f9a3970000000201cbde0000c68dfe3
  | 2, 0 => 0xfff009f84800005a740c0fff5fdbffefffeff8ffe0f90f85cfff0083
  | 2, 1 => 0xbde1f1a000785f397201c5a658c2ffebfbea58201c211e065397181a
  | 2, 2 => 0xbdeb800fdeff7edee9fba3963f1e000e065e78a7bc1a71f9b390381c
  | 2, 3 => 0xc69c7e1a58071884807181863f1f5a058c0ffefffe42000809ce9f3a
  | 2, 4 => 0xf9700005a65fdadcedf7affffffc0002005defdffb187381f000ff7c
  | 2, 5 => 0xfdeff5a3971f1afff9fbabdfa73c000bf3effffffa5a778df396381e
  | 2, 6 => 0x21000008488000c68e7e5f91f84502707bffd8ff60000ff60fffdfe3
  | 2, 7 => 0xffedffadefc7e00010001f97f840186bf3efd81f1800087200210081
  | 2, 8 => 0x186df7a0070003fd8c760bdf000042047c0bde9f3abde8720deed8c0
  | 2, 9 => 0x5a7f8e7deedfda0000025a5fa73f210271ce780798a58bf3fa58e77d
  | 2, 10 => 0xfd8ff58fffc7e0a59a73da58a7181865f5bbdebf1a5a70080c6fc7e3
  | 2, 11 => 0xfff2085fff40c15a71f9affffffe63160c5000df7affffffefff87a0
  | 2, 12 => 0xa0242102004421e0e5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1b0014fff0414f80fa087bf79ffffffe1cfe4ae08ffffffffe6ff1a
  | 0, 1 => 0x8408600d64d7e3adb55f707f05f7ac0ae0800001e3ffffe1cadbae1c
  | 0, 2 => 0xf80fa088408600fe4ffebfe4ffebfe6ff1afe4fe08ffffffff80fa08
  | 0, 3 => 0xadbafffd64d600adbae1cffffe1c01900e5fff55f7000fbebfc0fe08
  | 0, 4 => 0xfe6fe1829b29fffe4ff0afffff1efe4fe08adbae1cd64d600ffffe1c
  | 0, 5 => 0xd642c08fffd7f7fffff1e52451e3ffffe1cfffd7f7000000003f01f7
  | 0, 6 => 0xfe4fe0853f51f7fffd614fa4fbebfffffffadb8614fc2fe180000000
  | 0, 7 => 0xfe6ff1a524500007f05f700000e1ffffe1c00001e3fff0414fff0414
  | 0, 8 => 0xd64d600fe6fe18adbae1cfffae1c00001e329b281cfe6fe18ac2ae18
  | 0, 9 => 0xadbffff000aa0801b01f7fe6fffb52451e3ffffe1cfe6fe18fffffff
  | 0, 10 => 0xadbae1cfa4fa08fe4ffebfe6ff1a000fbebfe4fe08d64d7e3f80fae9
  | 0, 11 => 0xfe6fffbac2ae18ffffe1cfa4fb0af9bfa1cfffffff29b29fffe6ff1a
  | 0, 12 => 0xd64d7e300001e301900e5d640400adbae1cadb0414f80fbebf80fa08
  | 0, 13 => 0xffffe1cfe4ff0a0190004fff2c1c29b281c5240000fe6fe180002808
  | 0, 14 => 0x29b281cffffffff80fa08524500052451e3fa4fa08d64d7e3000fbeb
  | 0, 15 => 0xf80fa08d6455e3f80fa08f80fbebfe6ff1a00051e37bf79fffffae1c
  | 1, 0 => 0x7f05f700001e3d6455e329baa1cfe6ff1a00051e3fe4ff0a0190004
  | 1, 1 => 0x29b281cfe6ae1801b0014fdbfe1cfe4040007f0414fffae1cf80fa08
  | 1, 2 => 0xf80fa08fe6ff1afe6fffb0190004d640400fe6ff1afffae1cd64ffeb
  | 1, 3 => 0xfff0414fe6ff1aac0ae08fffae1c0000000d64d702d64860002401e3
  | 1, 4 => 0x1900e5d64d7e3fe6fffbfe6ff1afffae1cfe4ff0afff0414fff55f7
  | 1, 5 => 0xd64d7e3a80fa08d64d702fc0fe08fe6fe18fe6fffb52451e329b0014
  | 1, 6 => 0xfff0414fff8614fe6ff1ad40d600fa40000fe6fe18d64d7e3fe4ff0a
  | 1, 7 => 0xfe4fe0852451e3000fbeb29b0014f80fae952451e3fa4fbebfe4ffeb
  | 1, 8 => 0xfe60410ffffe1c5245102f80fbeb52451e3d64d702fe4ffebfe6fe18
  | 1, 9 => 0xfe6ff1afe6ff1a05b05f7adbae1cfe4ff0a00001e30000000fe6fffb
  | 1, 10 => 0xf80fa08fdbfe1cfe6ff1ad64d7e3adbaffff80fa08fff0414fffffff
  | 1, 11 => 0xa80aa0807f05f7f80fa08f80fa0800001e3adbae1cffffffffffffff
  | 1, 12 => 0xfbebfe6fe1801900e501900e5f80fbeb07f05f7d24d3e353d51e7
  | 1, 13 => 0xfe6fffbfffff1efdb0414ffffe1cffffe1cfc2fe18f80fbeb000d3e3
  | 1, 14 => 0xfffff1e0000000fff2c1c0190004fffff1efe6fffbfffff1e00000e1
  | 1, 15 => 0xa9baa1cfffff1e00000e1fe6ff1afff04140002808fff0414d64d7e3
  | 2, 0 => 0xfff0414840040052451e3ffffffffffffffffffffff9bfa1cfff05f7
  | 2, 1 => 0xfffff1e00079eb29b281c52451e3fffff1eadb2c1c01900e529b281c
  | 2, 2 => 0xffffe1cfffff1efe6ff1afffff1e00000e1fffff1efe6fffb29b281c
  | 2, 3 => 0xd64d7e3adbae1cac2ae18fe6ff1a52451e3fffffff5240000fe6ff1a
  | 2, 4 => 0xf9b0014fe6fffbfe6ff1afffffff0000000fe6fffb0002808000fa08
  | 2, 5 => 0xfffff1efffff1efffff1eadbae1c000fb0afffffff52479eb29b281c
  | 2, 6 => 0x29b00148408600d64d7e3f99fa0c02401e3fdbfe1c000fbebfffd7f7
  | 2, 7 => 0xfffffffd64d7e30000000f9bfa1cfe6ff1afdbfe1c000820000000e1
  | 2, 8 => 0xfe6fffb0000000fdbd614adb0414d64d7e3fffff1efffd716fe6fe18
  | 2, 9 => 0x52451e3fe6ff1a00000e1adbae1cadbae1cfffff1eadbae1cadbaefd
  | 2, 10 => 0xfdbfe1cfffd614adbae1cadbae1cfe6fffbfffff1efe60410d64d7e3
  | 2, 11 => 0xfff0414fff04f5fe6ff1afffff1e01900e5000fbebffffffffffd716
  | 2, 12 => 0x19000400000e1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 355 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 355 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 355 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 355 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 27
  | 5 => 852
  | 6 => 1837
  | 7 => 412
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfacba620f65f219ceb0478f6dfb9bcfcdd815e27d7bd9d9cd6f91061acf2946ea6386b7fa11052a6a101200695990400950cf0a180b12acf7aa037d67534694573e3342e66a7f5e63f142fc02f8de08125f67d6722018bfa213da1f71bb01a2517f4f218170d94a60d2d3e80
  | 5, 0 => 0x111a6f39108c1d8f108818211011acf50f8599960f7f71610ef43f040eecba250e1f84460e0551ba0df383d90d2fbe7b0ceeae850ced9c6a0c9f2a130c599a090c4e07950c101f070c05d88f0be6400f0bceb9630b840ba80b5fd2d20b26838b0b19c8310ab53d950a9be8cf0a79cf6809844875095717d50955c10108fe2c000889957e086a6a10084170930815f1a507ec4e2407be2e41077b5260076c829d0751cf8506e0c616068d6e0406015aa5056db0af056a0afd04f47fca0483cf63045629b9043bf72d0406074403f026fd03a67a4b02dfb73002c67101027f5b0d0201b044015dfeb7015338f000cd5e4b00a252c300949753006bdb7e00230c15
  | 5, 1 => 0x205cc11d203db2fa1fc3e31a1fa4a2421f0f14a31ec9ec811e9f79381e7d1e381e58690c1e40c8801e4052c61e29990f1dfaa2761dd649bc1dd2f9a71dc85bff1db43f671db24e6b1cfae7f01ce9147f1c45dec21c34f8511c2383c21bf0333d1bde04401bd207041b66f0871b27dec41aceab3c1a9bcb651a6023aa192a4412183664e1176c81211746c1aa1733fdf61717bb42170d94a616a4004616a21e3b159f59a6157fa1691575217d14ed273414b8752f14a9d39d149b33b61423f8f813ffe5031385ce521363c573135b71681325423d12aad35b12a07dd8127758301204503611f5035e11e1968a11ca5e8211b02bf611aeec661155832b113e319b
  | 5, 2 => 0x37a12053378f5e40375fcfb636c35c1736918863366afb7b358bc8ac3518ecbc3411610533fdc8ae33753e323209dafb319a16403196ed73310ada1430f13b0130ee1d3230ead96730c966252faaabae2f6dcaa82f349eed2ebd2a7f2eb1ac052de2902e2d75a4bc2c9529bb2c433e9f2c1cca852bfd8dba2baa315929f668c6294fba6a2919e4ce28a14e67287276982786cdf1272536e926f40bc4262760db260e119125d5d5c625c6158325a9ce35258ec59a255ff59d241e6c7623c890d3237c3b5023678f5e2366f55d23628c83231460ce230a35dc22db7bff2257c21f220d18e221ef0e9d2171801420dbe0ac20d1d70720bb71d520a88afe2060a0a0
  | 5, 3 => 0x4e3663a84e0612b14d951aea4d5bd7454d3bde4f4cce9b254c3b820e4bf5beeb4b6a4a474b5313c84b3660154aef8eb74acf225f4a6ac00a4a2b3b32491e362c490bfad2490403a048a7358747fac1a14746a0b7473b2fad471bbe8c4712da574711e7e146e1bdd146cfb623467511684666a0c4464091cf4615ecf3460723ce45debad145c75a1f4522fed04447d5ae4441741443e2c35c43c3f68e426b12b741cda71241b065994152fc1a41019acf4095bde84063a8b64054d70240549a103fe919103f99a2983ea85e433e9a6d203e646bd13e5425f93d038ea23cd6ed083a8c46853a2314f13a1a9e2c39fbea1d39fa0a9139efa99f3958bb70382135f5
  | 5, 4 => 0x5e4629645e1afec35d9b48db5d8403ad5d81d5df5d5b6b0c5d417b065d3aaf2a5d1cb9245c024f865bec8eee5ba4adc55b6be95c5b2a69375b0276b35a5e0d865a2650d059e0c40a59c7a01859b8ee8859ab840e597b3a265963f00c58877986586c2387583ee413581f779e58141f4457c9f89757395e0956abacfa566b470e564da71f5647fb2a5644c3cd563f03f5561dc42b55e25c1655b8b06e5562fcac5558c17b54ccae1c54c59107547e99d3543226eb543114d05412ad65540cb4c953f8792e53ba4363533410f15301fbf052dc85ce5291ae1d5275278052059abe51f8b5fb5192efb85160a8ed50442788503662bb503375fa4fb0b6b94e9a0501
  | 5, 5 => 0x6fe9af1e6fcf7c926fbce0ec6f987df86f6675296e586b436e33e9876e1e71b56d88485a6d78f8ae6c7f02156c696fac6c023ffb6b7d8bcc6b6954fb6b34db3c6b04521c6aeed20a6add16d46abc47e56a242e3169fdf77969e43c5769ddd22e68aa7ddd68610bc267feea3b67df5c2a6628aced65df5a28657c85f2656d1175653667d864e9138a64d1a569645d725d645d002b642cf26863fe7eae63f7ad696322eb7c62daf781626ea913625f42146219c0796200915c61e295b461c1332d618bce3761657155614e151a606dbc78605fe8ef6055936c602a60785fe8f84e5fc95f2a5f6401fa5f55d42c5f0a98bf5eff05925ee6e0545ebaef545e5accf5
  | 5, 6 => 0x830522dc82e06d8482e05fb182b4cae18285faf1825e5f1e8226dc4e8151e05b814b3bfd8121ba7380d9b7c780c5ccfc809f6cac7fb1cc1d7f2ab0047ef74ad87ebfefa87e8ae3197e6b37797df60bc17de9d7737dc23dba7d69c49d7d346cdb7c4e2a687c4c22a67c2ee12d7bd6ab2c7ba405d77b33e2577adad2657acc40407a86e36779f48ff279a55d8e797e86887968ea3179194a2f791560a0782e51cd778e6eb677691ede7755195b7754868b76dd0b7f76c0b9a37522309374b91d2274a04e9e7495793f744d9abb7434a78173dac1c573875f8a734ac65273197cd472f86fc17202c5c771142ebc70f1e38870b205b9709332d070909193708bb60f
  | 5, 7 => 0x957a4ac7956077eb954811cb9525e642951b9a0f94a17a369455c83594502dde942156d493f81db193354079931b133e92f485a89279d87b91f79a6a91989ca4915814099121319090deaf4a908072b89078a7989003ac318ff45f598fa40d598f6866798f25de7c8ee3c1b68e5851788e2a43758de1080a8d95dda08cf67fe48c10a84a8c0f24dd8b84ec7a8af223dc8ad976ef8ab8a4368a9c8e0e89f5b06c89da6ebe89ce155e89a717bd895abd55895a0ca888518c6d8820125787e1305b87c5790e87af202587a767dc86f123a385f7f1f785de074e856bde988551f3ef85083f5484f1fe17848fb5f9843ed5578399b15b8371c0f6836d0caa836c7310
  | 5, 8 => 0xae7b382eae56697bae507ae9ad7ef950ac8f620fac619327ac430b2cabd1e5f7abc8eae7ab3ecbebab244d6caa47204fa97adcf9a8b2cf31a7954fb6a75b1567a69ed01fa6762374a655fdfea61412cea53119fca50412cda4dc2004a426bcd6a4205ca2a40dbce7a4086f5da3edf0dea3d2d9bfa3944943a3111f18a2ce1bf2a281c3b0a25f9d0fa1c4871fa0f9da31a08c000aa07c99a29fb4e36c9f3af8d69e9d4b659ddcf3e09db323ae9d6c3f249bf7c15e9b5899579b57b3629b33127a9a7a08449a69739a99f097a299d162ff9923594798e111c798b4f50c98a43cec989e64e0982cc33197b4bcfe9740b87e96a6975296946ff6965c3b0a9650db46
  | 5, 9 => 0xc00d9219bfc5ac50bf3886d6bf1baabcbf19e7c2bf0432a7bebe8770be9d9d20be956698be4c7eb8bd7da14ebd002801bcf87ec7bc5ba2c6bc3bcc22bc37b9f8bc070040bbd4a3dfbb879eedbb82f89bba537b4cba1cbfb9b9b45596b9ac98abb913e99cb866a06cb863494bb8466d31b82a2ef3b81b1c77b8143826b8058e61b8049893b7e54a1ab7959d38b7820481b752fe35b72d2784b7005952b62091f0b5254638b5015d6ab4eafb1db4bc7114b40a3014b4096233b3b4bc20b37abe48b37a02aab364915bb3474fe2b32f23d4b324a4ecb31848b7b2d1273fb1a571d7b10f2980b0dfe9e2b05f40aab02a1edbafd893c6af97ab48af7648c1aecbac44
  | 5, 10 => 0xceff1f6fcea91b0fce7ae290cdcde70fcdcd228ecda82154cd8d2c0ccd5d93cfcd33025dcd120c10cd080362cd0425ddcc4884cdcbcf91a8cbb2d9f3cb780a7ccb752e7ecb21115ccaa7d98cca56f3ffca033ffcc97eff05c9772c9dc9591b6bc8c19600c8b6aa8cc87be0e5c868fa3cc861f372c857f817c8569f34c83bf8fbc82a972dc81d302dc7ca8bd5c7a9a586c78f72fac71dd22ac71d9227c7035f9bc6dfa4ffc66ee364c5fe5da1c5e2a8d9c55928c0c4cf121ec4cc0129c4c43609c4b770ebc4922113c43fedcac41548eec3b5db57c296fdaac296adbdc285cda4c26e32b6c240d00fc1f6e63bc18db7b5c189d7dac11be474c0f68211c073c887
  | 5, 11 => 0xdfb45692deaeed11ddea5fb9dd26ea63dcebfde7dcdaf410dcbb6dfddc24962ddb87d582db2768d6dab0788cdaa12bb4da7cc644da0d1e4bd9af9fa1d99f7cc1d96b4557d8f87ad3d8e97ce0d853a757d84db1dbd8027924d7fd2fdfd7c4a599d7aae009d6cd5221d69f8e9ed6137b3fd57a8ea2d5697587d51010c6d4a63937d45cd41dd458227cd4063ec3d3cdeddad320f42cd3070983d306c1a0d2e98027d2ab8b0cd2794313d277b693d2724569d251fec4d20db036d1fc1c9cd1f65518d1bf36ecd1655ca9d150cf09d0a8f159d0957545d074837bd0434fcfd02a1b8ed0213428d018aaf3cf9f56cacf67f790cf61c715cf5dc053cf514943cf37d8a5
  | 5, 12 => 0xf86d3707f86c20b4f7bc9f5cf71871dff6b9c127f68c5e80f68b8558f66f8266f6461c49f62dadc8f546ecd3f529d5cdf5140bb0f4c8da37f4bf56f8f3ba9a63f3b20ba7f38b04aef35b2ec4f2e62f90f2a7a2fbf1dbd26af1316a38f09bc323effb04adefce870cee82e9fbee7e4df7ee41159eeda5c613ec35f136ec30d88bec24d236eaf833c0eab13e68ea6c2061ea23ecceea19dcb6e985edbfe916bd8ee90cc8f6e7d781d3e7772971e6fe28b8e6a76407e69ae1dde66f6985e5068094e4accf94e429ecf8e411509ee3b80413e3b33c7fe3ae420ee335c3d3e2c64539e21a7b37e1d66c68e18063efe0fd5f72e05b70fae0346a01e02eee0fdfbd6874
  | 5, 13 => 0xfff2f26cffaba008ff99a324ff7b6ce3ff28c280ff1cbc2bff1b99f6fec4ff22fe94ff76fe007d74fcad81e3fc87876cfc7e9d9afbf533f7fb741a89fb692098fb56e53ef966a8f8f89a3adef875437a
  | 6, 0 => 0x7dc0f9b079a495a076c829d075297f40738d2fe073833cd0736c1a107349094071cff0306d31afb06a28013067e45d205e3f4b205cb228a05933f29055b65f40547f8750547ce5905304ddc052765c6050f1fe60500742904fcb53c04e103b604c36f20049cbf2104503709042cf2140411d7ce03fa344103bf261f03be6a8203b5e5e903b3271603a67a4b03880e42036e20e203261e510313570b02d4283202c6710102c0097f0289a6c4028029a902714a8b022ab9e10224a6da020cdb6a01fcf09001e9167001c6c19b018aaa5001765f100165ceae012c27c5012abd690106f93800ec6a2800b9bc95006bdb7e003f1008003c74c70015ded000006513
  | 6, 1 => 0x11f5035e1179f1fa115480a6113c103f1128777d1126828111173681111676801110c90610e8f32d10a30e93108a6321102f101e10148b420ffa7feb0fe7e4e10ef43f040ef334200eefe14a0e9fcc080e75550c0e6aa20b0e4b342b0e308dea0e2d19890dfb131f0defae890deeeb1f0decfacd0de61f830d9898af0d64d7280d2907280c5f4e270c5825150c4e07950c443b9b0c26686c0bf9cbae0b708af40b5faf070b4d55750afefb050ac66ea40a95a9480a301ddf0a05b3b109dd977109c61d13099bf9d209963d760986ee200962e8c90955c101094a8c4d09334d1e0928ea7208fadac108f8b39008f1c7a808c106de089c2b3c0871de240848bccb
  | 6, 2 => 0x1bf2c4b61bf09d851be6ac791b8c03ca1b1d00451b028c6d1af01f9f1acbddc71a849a341a81b71a1a1532651a0980821a09781319be07151944d73e1929336c1908f28618d360d118885d7b18646a99185cdf0f18472636181f1670181a09cd17b57ff61797c5f91797be3e171e416f16bc04411675c5e8166d6905164e478d162990ae15ef8e4915cfa29315c06f5715b4aa2d15abb19a15a63ccb159f59a6157b115d15538b3d14f4da8514e144fd14d4b14a14bc695b14babc1f14a62b88147ffd38147a7c801468faea145db8a3140a4a3213984eae1395f3d31395aab51356ffc01321477512c16af2128419db12355793122c2687121598db12045036
  | 6, 3 => 0x25aebe3c2594ed48256e45e7252fb56b248b1797248980022478c137246dcaf124393d13241d2fd823e1637023b7f5d72378e5042374e48f232ff0322329fa6322b46f1f228ca40f228213ca227d91a82227ee1622023a5521ed435d21eb1e1521d4889f21cbefb9217fc2c0217ad6db217958972176a977214e683c213fdd1021232dd12100ebab20c2cde220be168e2096ae6e2095d0be2021a2ef2020f11d1fefcf3b1fd668481fc942531f271df01edcdb4f1e82f8591e48fa021e38b9981df6e4fa1ddcec521dcf86501dbce6a31d6fa7dd1d65dfe01d61377d1d5857671cfd437f1cd5241e1cb848041c754f6c1c72a2611c6806ef1c4f4e3d1c17a18b
  | 6, 4 => 0x2ff04dcb2fd654342f9ed8a72f8f29322f75bc632ec86fcd2eaebc8d2eaad29f2e84b2882e6913092e43af312e36a33f2dec950d2dbbf10a2dab4eb12d96e7962d7c684c2d79a10f2d3836de2ced4b822cb60edd2ca4a2752c575e252c4504f72c3a9b8b2c31c2a22c19f4872c0724b12c00dc7b2b93e28d2b7ed27e2b538c662b3f102b2b3c77882b10927c2aefc9d02aee52652ad412d02aad0c422a948fab2a60e2bc2a5fe1a72a2e969729ddfa7a29dca44d29475fe829365b902884c4ca285d9db128598a5f2837483927f8b3f827b453502758675527546866274269482731be0126c0626926460bbe262760db261b6be32610c82a25fa6de625bbc8ca
  | 6, 5 => 0x389e255f386b7bc0386973fe3868db9b382135f537fe927237bbfe183794aa8037657a483734f8df3732628f371519cd370e908436d5353536afdfcc36aa9059364d22af36487f0136331ceb360ad41935fecc5b35b5602535ac59143599c8e635615de43558d5023550284834edaf9d34e41ba734d6177a34b9690f34b940093479c87e347764e43472c0d0345cec6434578658343d686b341b17c633f8d5a033d1ce7933ad81e7337ede0f33783d9c33720f1b3370f819332976b232ffb61d32ff3a8c327c7d04327939dc3273786b32624a78326104e631a0703c31973f4a31783403313317703096c46230939fb7307a0564305fd6543040ff02301610c6
  | 6, 6 => 0x43008fa742c236e442a162964296c29c42871327426b12b742535b0a421f0a7a41e9ac5041dd90fb41d05fc541cda71241c059c241b7c93d4185aabe417025a04149bbcb413a3cf6411a626940d302f940a3b386408ed18b408d1013401e9a304004f0533ffa4b3b3fc98de63f9d85133f40a2ee3f11fd153ee689ae3ee3e92a3e7968833e356db83e2b4c813deba0da3d759f8a3cb983e73cac98fc3c9257c93c6e55273c3acca63c20859d3c0c74083c03b1ee3b83c23e3b73c4f93a8aff513a6fbdbb3a63ed503a5fd3403a053c9839cd876839bf395939bf368339b2d992399ca66b3998a706395badf339432896390efd9139042acf38e83da238a1b82a
  | 6, 7 => 0x4a2b3b324a1c206d49ff8d3249cb2fda4988a7504954f662494511ae494068f64927a602491e362c4913ed89490403a048fcf44a48e6c22748cb8ba948c248d248b8fe4f48a8c2aa488e9346486f87694869cbeb482fe28e47dcd74c47da101447ce016f47c285f7479403184779459b473ef48646d2332346cfb623467afffc465831f2464859a3464091cf4637ada7462d8d3b462160a74615ecf345fd373045fb4db545d774fc45a9e8d84590b00f457466f9457123d1455a346d4548fc9f452036164504ddae4502f49d4501f51444985a314454c151444e756c4441741444099ede43c0c2ee43bc545e43a8922843a73b72439799af437d8b7f433f0ae2
  | 6, 8 => 0x53c352d253c3340953a37cf2539b9d7b53876e1a537ed69b531d45d152d884c65282c4d35262c91f52445d815221d82d51b16e51516c6063513da3025123367650f6580250d657bb50c60894509c6edd506b030a5049aeca503cc72d50164eb85001e8374ff1ba344fa482f14f8a1fd64f3785254f186f924f0d1d9e4f08a7674ecd458b4ecbf1d14e7808fa4e60c0d64e2ffb6d4dcda6e44dcd1b464d75d2834d74c1dd4d72898d4d3c76bf4d1714fa4d0dd1664cdf981a4c9d5bc64c06e7864bfdb4634b9eac244b7c6aea4b77d0a24b6c17214b29f2c94b16c63b4b1298c54af5bcab4af487934af2b0ec4ac2ff944a97dab44a5f8c734a5ba75d4a36ec35
  | 6, 9 => 0x5b5385f95b094c6b5ad4c1415a9dace65a663c115a0f6c0559cb6e3e59c88be059ab840e599de54c5984bead594ac708594148395926c2235903942c58f6c4d058e7cadf58b4109958add89e588a5663582cf1e15821c53f5816dec358141f445805f67257a75aee579ca9095791265b574216ff573df8515736a2a35715faca5712ef0b56e33db356b74a1256b603a056aff05556adc92456572a54564af9885641a55f563a4e3a5638d1ce56044b085603a21955c338d155bacd4555a1cd225561144c5507004654bc605454ac2f1154a84f8e5492f4d25489a33d545cd50b544d18e2543b5dac5437f5d35406f6bc54031c8153fd8fde53fa4e3353dd7219
  | 6, 10 => 0x65024caf64eb2ce464a95846648c8d73646ea942642a871863fdcfd163f8690063ee41f763ecaf4e63cdf58e6384b827635882e46352d6ca63404b2962ef375d62d6536562bc2c996278253f620abc3061ca5a3761c52f8061c1332d61a94713610858a460fee86e60c765b660909368603b52576005bb5b5fea6d275fe017f25fc1d4295f5d82335f542ded5f44e1155f0a77245ec782e95eba83c45e540abd5e4c57585e4a318a5e3f78b55e18cdcb5e1119a45df502ea5df3c0175df184675dcf7d955d9b48db5d92ee595d5391525d03e7bd5ce223ee5cb0fdbf5ca835075c9703a35c5dc26e5c4ce0575c2226565bf2bce25ba38dee5b9ff6d75b897747
  | 6, 11 => 0x6e66862c6e5044ef6e12fa816dfe68036d5e26066d537d9a6d281fbe6ccab9e86cb430156c6cc4666c6881536c6131886c3ea6896c3399cb6bfbf0636be3f0286babfa8e6b90307d6b71fc376b4a802d6b43e6cd6b2c38376b217a496b041d1e6ae7c1086ab4ca2a6aa9890a6aa8351e6aa024d86a9840066a8a39b26a8910506a0de4bf69fdb38469eca8aa691012f5690b87f868f34ca868eaae2268b2b73a68afe765688e26926888f6dc6838ba1067c3cc0d678826246754bf006711cf2a66c80b7566ad7399668a8a7b663154296621603a66167aaa65f1efe465ec1daf65acbcc665ac71406579abe6653667d865200410651a294265181343650808fe
  | 6, 12 => 0x76ade48576a3c8f5769cd1b77650c8ac762ebb3f760e9ff375f4f018759ce2ba756eef227534df8b753368ee751a868674ed443e74ae2f4074a3baee748740dc74819bb8747577fd746a5acf74506ab47445d9ac73dde66573daea54738d792573773e927332181f731e7f0473186ed672e4caff72b9042d72aac89a7298d9a3727a435b7236b8c97234b2977205363c71ec8f6771d8081171d754c07110b7c070fddbb070db53be70c6fa95709330d3706f9a9c704f6a7b704f405f7028496d70235e05701691ec70091dfc700427426fdc81c66fc13b4e6fb1d3d96f766de26f6675296f660d616ed9b56a6ed843656eba991c6e97e0cc6e8fbac76e6994e9
  | 6, 13 => 0x7e3ddbb17e3681337e1953137dffc10e7dfc07137dda25837dbfabec7db40f0d7da426277d69c49d7d5789437d524ac47d33988d7d2b4ca67d1f09167d1812c87c8fd8bb7c3128037c198fe07c07e8ec7bf065337bb7f8467babd48b7b938ce87b80e0d17b7c363a7b674cfd7b5ca93a7b5960c97b55e1427af0fa4d7adeb5127acb015e7a7f78687a46dc267a3eedff79f9cd9e79deb99079d6ee7079d44c5679cf0a1b79bff56a79b673ec79ad3780796c6bcd796b0f257952a631794bf3f378d5dad7788d0285785951447831173a782e51cd7812133777bd7dca77859ced7759ba93773754fc7728a7ed7722710d76eb4b0176ea747c76ca45c776bd8a8c
  | 6, 14 => 0x876d61f287551a4f86e5312386d81e7786ca85fc8621599685f195e1858b4d448584ee99857113ac856ec4e78542d9e385361d9c8534c6908502866184e2679084d28a838495373c848fb5f9847646b7847377638472e288845691e48379f8b2836dc3d68369de45835ab1d0834ede7a83472a548331b2ce832fa9d783053ddc82bd0fd6827b89de825c5958822ede128223b01a82114e388210ca1681d6f8c081d02d5a81bd20d9818a6f76817645f381357f0281205e3c80fede9880fce22f8083e013807ffab48031d9de802e4f707ffc4c8b7ff13e087fac54017fa9b1527f81ee867f652aa97f346c797ebebec37ebbd0217e881a727e842d1a7e7da560
  | 6, 15 => 0x922fb42391ef972891863d9b91609d8291565bbb9132a11390f3dba290e10f8090ca05ac90b5a53b9005c1388ffd16f78f20f13f8f09deba8ed77b7e8eb695988e756e3a8e58c91a8e355f3f8dfb956e8de1080a8d9e20b78d9baa588d8503ae8d84afad8d7ea37a8d7250948d6e77e78d3112d08d11e9cc8cff9f0a8cf2901b8c98febe8c62c8108c4f0d268c2cd7968ba1c52c8b84ec7a8b7f2d768b1219788afb7ec68af957958adbc1878adb12158a6e833a8a59aebe89d59b3189d3a35a898a6a5f89832918897288e388993fae887af40c886bdb908865eb9488343d62882cc980882b52e3881fa4aa8801feaa87e861bd87cc12aa879c7459876e1d31
  | 6, 16 => 0x99f2669599e60874996eb13b993843969934a1fb9925f3b698cb39c298c7ae5998a88e9c9892e2fd986693fd9854b03f983fa8e498383dbf982cb0859816f00697f6f76397ec01c997b4a2c6975ed02b97443339971b0d91971257e396d5554f96864484966e13e39653e157964fc24396369fde96035f1195c7798b95bf6520958f25a895753c5795717bae9554482e94e3b89094c9e0f594a121dd948c19af94829444946e2fe89462b80e944837449435fb98942ba66393f36aa093e32f7a93af906b93992d6393906f869365caaa935627309326396592e927fd92bc0a0792b58a0492b18d5a929b8114928d270d9286dc6f925d149e92327f399231db54
  | 6, 17 => 0xa1af63c7a19872e6a17b316da15d8a73a150b30fa1468709a145a7c5a120ff6fa10508caa0ffbe86a0c8151fa07f8743a05f5a16a02f7e999ff788ff9fb4e36c9fb019499f9677639f71b5e49f6683e59f558bab9f4d4c949f384a329f34f6dc9f2dfc389f2a71269f06a3269f0047a69ef5177b9ee3ce779ec2218f9ea902ac9e5219739e4ff2429e4941f59df92a999df368bb9df1418a9dbc80f79db77a2e9d94053f9d8f59869d7d90d19d6876ec9d6060569d39dc259d2f83179cdae0bf9cd905209cce32699ccd85269c9c6f6a9c853e399c3073a59bb8f0d29b8e83d39b4ec2e89b4ae5739ad404d69ac2e6fa9ac0860f9abed2149a6a56d39a272de5
  | 6, 18 => 0xaaace255aa70c84eaa5d4a9baa5a2e64aa54cce7a9f08a16a957650aa9550c6ba931a825a9188130a900d718a8fb4906a8f9c62da8c1066ea8361b14a7f3ad70a7eda110a7e202c5a7df694aa7a4673aa7624535a7522cdea6fb61c5a6e0c42ea6c87843a69ce073a68be839a5e25b97a5d6dad3a5b3f3fca59b19f8a59a12faa582f11ba563fcfba513bca6a50cae9ea502e1eaa4e7811da4e5e5c5a4dc2004a4d17b18a48e133ea4773defa4579abca4353d8fa4263c0ea40c3fe8a4086f5da3f934c1a3dcf672a3c0589fa3a0217fa3662063a3491945a3077270a2fd9138a25f9f20a235de8ba1fef82fa1fc0cc8a1f82d45a1c64a8aa1b751d2a1b2a572
  | 6, 19 => 0xb2d57375b2bd1e92b2b76243b2b5749db28e6158b27ac599b25e6ddab1f0f1d0b1cdb218b1c03a4ab1b4e60cb17356b6b13ce325b1334b71b132ae72b128d2adb107ec5eb0edb9d2b0de2af2b0b46aecb09ffa20b08b68f9b07bd8ffb061a673b05f40aab03733a6b0226f84b01bbbb1aff762fcaf7648c1af2a4383ae95cdc0ae87a80dae3266a7ae2a4801ae227ce1ae1720bcadf067ebadc80f66adbad0efad9e34a2ad8e852dad831fc0ad1ea66caccb4d93acc7cbc8ac778967ac58ed2bac4f3716ac401ebaac092051ac07d508abe385f9abd57362abc323b7abbd8646abaa187eab86ccdaab6d8ab3ab5134f3ab3792d9ab26e145aaf972f6aac8308d
  | 6, 20 => 0xbc56522ebc4cf660bc17a11bbc0d0cf8bbfaae96bbf3855ebbd776b0bbb9aba2bbb8f063bbb03a6fbb989a3cbb7e415fbb7e378abb1d7dc4bad770cfbacffbf9ba7679a5ba4a16d3ba44b0d3b9f3bc1db9e8af5fb9cfb58cb9bca21db97f7b00b97c19d7b94e14d2b8f8fc61b8be70f9b8b932b2b89e6100b8553a6cb80761e7b785fd33b7686052b718087ab70e598cb7005952b6c09d8cb6a8623cb67d9390b67a6c83b638308bb630f265b61bbbcbb5810d73b55cad32b550f51ab53454dab5254638b4e69fc1b4bc7021b479dde1b46d9073b447dafcb3f7a87bb3a11441b36186d4b3409a61b3375494b30bcff0b30b7e19b3059859b2f2f20fb2e88c22
  | 6, 21 => 0xc5ba9f02c5ba6774c57e2f84c56afaadc5578630c50133acc5005d91c49ae229c408d027c3f58a24c3ecaf6ec3bc6993c3baea2dc3b86d42c36b6523c2e0a862c2b1ca53c2abd449c29a51a8c2923671c27d1ff7c256c1abc247c3b8c2456a57c21f7063c216273ec1ea0bffc17980f9c1713339c1489750c13e1e8cc122ec71c1128281c0e09e35c05b1a54c059166cc0590ca7c02f58efbffce247bf6964e8bf3808afbf2c0e0fbf16ad12bf0056f5be8728dbbe44b61abe2c6137be2129a2be04800fbe0455f3bdebbb32bde20a28bdcba780bdb93cd6bd9d6c6fbd181a02bd115910bcebedfcbcd27399bcb76a01bca9122bbca26d43bc726d83bc6faeb0
  | 6, 22 => 0xce63bf5dce3c2613cddb0704cdd6e1c5cdcd228ecd9d87ffcd7bc5d5cd37041acd1a403dcd0c7999ccee59c2ccde716eccc6d1ccccbb6ac7ccad3aa6cc9e836fcc76c50bcc15e8accbfd265acbd1a68fcbb11ca7cb4d2461cae8ae21cacefda3cab9a254caa766faca9256e0ca6ff5d0ca64f439ca48181fc9f4a8ffc9cbba6ac9a57ac7c99fd69fc99089c7c97a82c9c9725678c9629271c9008e79c8d7a820c8b72ab4c8747b1ac84df7d9c83ef911c80b59c3c7ac3e4dc7a5af52c79e75a9c7902569c788d32fc781998fc77e1a9ec7678797c73fc4f1c72d62cfc6a7f0c5c69fc176c698fe36c68af06bc67e0daac66846a6c6626a9dc612bf9cc5f3bf54
  | 6, 23 => 0xd915f03ed8d4ca31d8b98fc5d877d9f3d86beb13d85ef5bed83afc8bd81e6830d7f91da1d7dfd7b4d7bed9b3d7b95473d7a88813d758cdc7d740a434d73f7ff3d6db8641d6cd5221d6b36c94d6b2d422d6671eeed644d1f9d614e71ed5a9b448d57b8762d4fec2a3d4c21be0d4ad251fd477dd1fd4360881d429d94cd4063ec3d3fbbc43d3dc7724d3d4dffdd3b21256d3798aa9d378238ed363aaddd3368dc5d3299d7ed313f41cd2d6c1bdd2bfff95d2827921d26527e7d2589f5fd210ff83d1df93b0d1856a96d17f9419d177c44fd1690a2dd1191397d0c8a784d0887d25d085de35d066651fd03ea890cf3140fdcf0e756bcf06d51ccee29adbceb7a207
  | 6, 24 => 0xe2065f60e1f5d95be1f2e32ae1f0ff94e1d8b09ee1ba5a0ae1b9a708e1a55d12e158c5d2e0ff6e22e0c9b3a4e0a604e7e0a1d7b4e0632a72e05b70fae054aec2e02f146ae0122a32e00b26bfdff51e1cdfdf9b12dfb8a0bfdfab94b3df980eb8df966d64df60bf94df56cbe4df0c8ed2def81b2cdea7f1c0de725288de41ddf0de3ed5f3ddf11008dddf9d47ddb18c49dda24d6add5389e8dd4b43acdd3073b1dcdf7a17dcda7fe5dccba810dcca5d61dcc57bf1dcc53a95dca2c892dc989fb7dc10759fdbb8d687db3f4424db3a1942db30e5c1db02d8fadafec81ddaf91602daf1a936dac86283dab89034daa42842da83fd7cda226944d9b83d9bd96b7b26
  | 6, 25 => 0xea84bc13ea6c2061ea00999be9f2de2be9ca0698e97252eae9275c22e909e6e0e8f8d4bce8f61dd8e8f2dc2de8865fd0e873e7a8e849c656e834d7a2e81cf689e8004a91e7ecc1b4e7dc6175e7ad1545e7998700e75126cae73e8080e7389a09e72b7aaae72101e6e7058c6ee6f27c41e6b9721be6a9fc4be693b8a5e68852d7e6847fb2e6804f56e65da430e650bdace60bc8bbe5f86c53e5f4be78e5e8cc5be5df359ae5dce472e5700c35e567b1e3e5362e5de513e5bfe501f3fbe4fe5b45e4f948cde4d1e034e4c76770e46fae44e45c47f4e43b5a18e3e339b9e3c1d732e3a5989ce37907e1e316be07e316675fe2c4efd0e2651018e23bf65ce2393588
  | 6, 26 => 0xf2ed90e4f2ec4f5bf2bf7865f274d3f8f256cf10f24fe464f2335bf9f22bfdbbf22a4d3bf1ff73b9f1fa7d4df1df30eff1ba1075f1a4d52cf1a0c301f18ea2a4f1602aa9f15e3fc4f1522293f1440d38f1024a4cf0bdfbf4f0bb3d21f09bc323f09884d1f07636edf0028f8fefce870cefbcbc5eef6c6766eee371d3eedaafb9eeaecd5feea7f1b1ee575e74ee4ac2c4ee394d42ee1b43fdedbeaf65edb92b30edb2c75beda65a82eda5a9d5ed50e68eed2e4cb7ed1a5339ed14e0faed04c123ecfe3b71ecf01b69ecd79f60ecb55d3aeca0c8ddec89d75dec30d88bec24d236ebfdc3feebdda1e5ebae919aeb4fb84eeb0c9446eab3c607eab08b6aeaadceb4
  | 6, 27 => 0xf9fadaa9f9fa9a8ff9ea6636f9ea6467f9e72863f9e65ef9f9deed84f9c5e7f4f9c2116af9a79597f98640f2f978394bf967373cf9625a49f93b27d5f908b37af902ff5cf8eca86df8ddaf84f8ca5d59f8b6cf1cf8a31c5ef88ea9a2f8880b87f84b64c4f84a3846f83b5188f8012603f7f92999f7f199aff7d8f2dff7bf5165f7b5cfe7f74cdf80f745db88f6f68726f6b9c127f69df8b4f68c5e80f66e977af634be31f602f2b3f5e2841bf5dc1678f5cbfda5f575a71cf55cfa0df550cacbf533e051f51912dbf5175ac9f4f9e1faf4bf56f8f4aabfaaf4780f09f43b1db1f41b4a31f3d7256bf3b9c51ff35b1467f34cb99bf34c98b7f34be566f30b6077
  | 6, 28 => 0xfffcab18fff7638aff98b2d2ff8094d4ff7faf40ff71ae16ff4c6bb8ff4a70b6ff18b6cdfedde841fe968953fe6b3c8cfe4ece6dfe4a8b5afe16bc07fe0415f2fdebdaa2fdc2bb0efda4a9dcfda15b62fd3c3506fcf9e8fdfcc1f08dfc838915fc1d206ffbf533f7fbf13dc3fbdcfa7dfba38222fb8d8194fb692098fb534a36fb439ac1fb19ee34fb0d333efb01a23ffae1a5fdfaa4ff3afa9c7873fa8241f4fa7ce15cfa6b00e3fa5ac079fa18ebdbfa0096f8
  | 7, 0 => 0x251a2e00241d2fd823b7f5d722f5885f22ec1f37226f235f21232dd12100ebab20a3a60d202c3c241f691af11eb71bda1e68f14e1e4218c01d3015511cbf76191c5d81641be1f9781ad67adb1acbddc71aaf9f311aa932a11a404ce91a0469c919876df1195f74301944d73e18d4033b1886e8891794ea17172a91d01717584a16efb456163e719b14c1a58d145db8a311e7cd94104f97020f85a7b30f58b4be0ef334200d9783eb0d269c4a0bf45c850b8b0e640afefb050a8bed6d0a2114ba0900182608f8b390081de5f405cb81d60599a84b044e6677036b99820367beeb02ee9daa0205d3ff01fcf0900182928b0165ceae0112603d00abb66f00a1405b
  | 7, 1 => 0x44460e5c43fbf3be433ec291429514f941cda71241cac51741b06599410e0e7040a3b3864090f4b540455a1f401671513f11fd153de862883dc29e753d7edb8f3d6b66b03cfa3ba43c618c953be43ee63b801f053b287f753b1a2ded3aa0a12e399b0e05390efd9138d1056b37c9d5d936487f013627e8cb3537f89934d6177a33f9da02337cde2a337a6745332976b2327c7d0432624a783226d5213139f6ef3120cccf2fa6a07b2f9ed8a72f8f29322f563d172ec86fcd2e496aee2de2902e2dc3c7bc2d3836de2ce64b1b2ce410e52c10fe662bb164252baa31592a3149d12a0c73222962e93a28384c9b27f405f927d7af5b270d52a32673c9ce25a9ce35
  | 7, 2 => 0x758981c7747577fd7276daf27192843a70580279704f405f6fbf536a6f6675296f52180c6ed843656dfe68036d7c93306cb46a0c6c7434ef6c6cc4666a1a9a796a0f53d06a00ee9669393e0e6921a5eb6888f6dc68884d4767f9105866c80b75653667d864c593d5649c40aa643375bc620f626c61ad965a60f092d460d834c35f542ded5ee01e1c5b9ff6d759e07bb958bee1c658b947c558b41099582358b8575860645732413c57020a4e569534755636ac8651b16e515105c3a050e66cfc4ed059404ecd458b4e0f42f04dff09a44d4c88cf4c65983e4b98d5004a751f1f4a19f4e54a0bfdc8499f19ae494068f64691519545f44f834508b67344b1ccd1
  | 7, 3 => 0x9e0ad3b09db09a989b320d2a9a91924998d9c96598be557697d0469897c4fcd69775679497204d55969046ad967ced4496134ad5951bcd1e94c1b63c94631e289435fb9893d0639a933610cb92bc0a07928b07269282389a91ef972891af0a4290522e0e8fea2f118e58c91a8d9537d68cff9f0a8cfd18e58c5054668afb7ec68af957958aceb9468aa3ee9d8947884587c081bc862dcc4c858bf50a856ec4e783b3fb718233f95e817645f37fc35f137fae091b7f4135bb7d69c49d7d41b43c7d0dd7437c198fe07bdf91897b13a5737aa3c0637a88149579ce14df79bff56a798c9eea794d8385788d02857839cd7a77e3282076fc678f76b2c6f1761bee36
  | 7, 4 => 0xc853c2b0c771c7d6c70fd321c6a98a84c692d749c68eba89c628a439c5f6e68fc57e2f84c50133acc44ff00ec2a4578bc1ca31ebc13e1e8cc0e48d2fc0c3c02ebe5d097bbe2129a2bda7e030bd0f3121bb5360b3bb4e45bab9bca21db99876f9b94d193eb8651bf4b79a6cebb750cc4db67a6c83b61bbbcbb60b817eb479dde1b447dafcb42d447bb3ce3ca8b3a11441b2eed09fb1793095b166c5ebae1a988caaad701caaa6de28aa5a2e64a99603b6a9550c6ba8c1066ea7f95c36a78aa80fa7305970a67660daa5b49906a3d4c07da3a04b14a3868a3da323d1d6a3098e65a0ffbe86a0c6a72a9ff788ff9fbd8aa89f9677639f6683e59ed5c8239eb03ec2
  | 7, 5 => 0xed448ad2ed1d6cf7ed04c123ecca6adeeca0c8ddec719de3ebddf4f0eb0c2bfdeaf3f0adea8783a3ea56ee67ea18036de822043fe7ad1545e72101e6e708ad03e702f0b4e6a9fc4be66f4d47e5bee527e5537acfe4d6f76ae4c76770e43fecd5e3c1d732e39d9898e23bf65ce2108f91e2065f60e1e6525fe185d94fe0f329e0e054aec2dff5a6efdea8d90cdda09adcdc431513dae86ee4da226944d8b6a7a5d857ce59d704a15ad5fe33e3d5faf238d59c4180d3b21256d2bea29ed1df93b0d177937fd1191397d089c182cf0e756bceda4d2dce30270ccd133ccacc37903acc003137cb977c60cab9a254c9dab419c9696d97c93de1eac8ec71bfc890f98e
  | 7, 6 => 0xfffcab18ff343c92fe0448a3fdf10938fb534a36fad67edcf8d43880f7aa0c1bf75822e7f74d31f7f66afed4f47ae760f467baa1f34be566f26747dff2500e80f24fe464f21735f1f204cb47f0f81934f0bb3d21f09884d1f043348fef75757fee5ebb01ee3f4a8eee343dd0ed4766b6
  | 8, 0 => 0xdda09adcd3b21256c2a4578ba323d1d68cff9f0a6921a5eb66c80b75433ec29136487f01
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x85101000000210100000061010000000002003040e20000404c9202000280e200002140e200000000e10000400c520200000c01010032406202001040220200210c02000021080200853244130200048c9202002100e20085104c93020021002200002100620000214842000032485202003408520041324853020000000004000440a2000040085200000000000100000000030000000000c904885302
  | 1 => 0x8062000000006100003140a20000340022000034406200003240220200314c0200003400a20000214c0200000000210300214c9202002440220200320022000032006200000280620000410c9200002140a200003000a2000021402200002140620000000c91028532406302002000a2000030085200000180e200003404120200244c420200240022000020085200000000e10100314c4200003100e200
  | 2 => 0x2040e20000404c420200324c820000214022029110440302000080e2029132402302000000a100003440a200001048120200200062000000806202001048520200414c8200004100a200003240e202003100220000414c92020031006200003400220200304c0202000180a202000180e2020000084100000080e20000000061030024041202000000a1030042006200000440e200000000a1010010440202
  | 3 => 0x324062000000085100000080a202000000610200400c8200001040e202002440e202003240a20000000021020000085102003200a20000320c0200001000a2020032441202001000e2020010041202001200e200003000e2000021480200000080a200000180a200002000e20000124482000032440202000280e202003100a20000340062000010406202003040a200002144820000310c020000104c9202
  | 4 => 0x85410c9302003140e200002140e20200420c5202001440a2000031402200003140620000400c9200001000220200324c020085048c9302001200220091314c430200300c920000200c9200c9214023020034049200001040e2000024406200001040620000000c81000030006200001400e2000021441202001040a202001400a200c9244023020021406202003440220200314c4202003240e2000032402200
  | 5 => 0x2440620200324c5202000004110000000c5102003444020200000c11020000081100001400e202001440220200000c01000000002100003100a20200000c110000000c4102000000a102000000e102003040a202003040e2020000040102000488120200000c410000324c420200000c9100002040e20200000c510000000c0102003040620000048852020020440202001040a200000400620200144c8200
  | 6 => 0x1000620200204412020034406202003400620200240062000031006202002040a20000304062020020406202002100a2000031402202003000a202000400e20200324c020200410c920200310022020020406200003040220200044062020004406200002400e20000000491000024440202003000620200204022020000081102003140a202003140e20200000801000000048100000004110200400c9202
  | 7 => 0x324c1202001400220200300022020031406202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1020812110a02100f0e0d0c0b020a030908070306050403020100
  | 5, 0 => 0x24012322010821201f011e1d1c1b031a19181602171603010615021401020113
  | 5, 1 => 0x34010a333218032e312c30062f2e0322032d1f061c2c052b2a29042827260125
  | 5, 2 => 0x40403c3f0601063e033d063c2f24142e01020e263b2c3a390338332e37363235
  | 5, 3 => 0x49481322023a423c1c4247141d462b452744084342093c4106010f1e011d0114
  | 5, 4 => 0x54502153520652014042510102145041424f454e0a354d1c4c00014b094a4014
  | 5, 5 => 0x301d5958570a1e0f0a0216255647272106491803030a521c1c54552c011d1c4b
  | 5, 6 => 0x6042012119192b3e011c03090a085f5e05521c011d5d5c5b0f40581d5a350a19
  | 5, 7 => 0x1680467151f3a1f040a5406215003664a0165401c64631d1c051c624b01610f
  | 5, 8 => 0x30016c143a096b271e1d18026f6e22036d080405026c1c6b6a1d084101690f08
  | 5, 9 => 0x52017730222176750374520901302c09737271080f520201700f03034119153f
  | 5, 10 => 0x1c6c3a016b220a7a5208474a0349275a790325502f14010101460378031e451d
  | 5, 11 => 0x6c2d06031c215d08616414357c08190a7b52013f5406060a0f6e673e6a5e5250
  | 5, 12 => 0x2c3f47062f273e491e800a1c7f165d5a1c7e080136081e260308627d215a660a
  | 5, 13 => 0x82814d41017a061e1d18541d4601010c19020b06010901623f1879023a036203
  | 5, 14 => 0x850619021e841d42523406026047010227490f3647472727480103241c03834f
  | 5, 15 => 0x87031f017a3e03253a58411c445a010a41101c6c861d6b26083a20211d030602
  | 5, 16 => 0x410f1c358a18890206520a3019223a0a2940143e1c4002260841040852773a88
  | 5, 17 => 0x50682426e1d3a8d06038b26081f1c0f09065d013a41018c6c1c528b146b4006
  | 5, 18 => 0x5a6b020a5d47036b770a027a901654014008260a4b3a08258f551c8e42194902
  | 5, 19 => 0x95948a0f1f1c030352014e552f3a520a03933806921f165d06267d0f40910122
  | 5, 20 => 0x1d5a996c2d1c6b2c118a0a3098976c0141786b8a02052601496b216a960a3f41
  | 5, 21 => 0x1301410a035d6106081c5408250206033a1f01226c416b14401e7d1c9b0a9a2f
  | 5, 22 => 0x11c589e1919180f3a035d6e218b9d9c021d0a06663a1941366e02301e086703
  | 5, 23 => 0x380f1c06a1141c4401a0152e2f0103406509355d9f4126033a081e1d19036446
  | 5, 24 => 0x7c0f192722012f1d141c40194b5003823f01145e060f5a0630140326035d4902
  | 5, 25 => 0x1a0606676727a419a327173503820326225d14141fa25d03180303822e030a3e
  | 5, 26 => 0x420a064a27490822291f0101094f044d7da53c0a
  | 6, 0 => 0x3ae030327a6580603ad58acab0306aa7c0603a95e03a8037c7c5801a750a63e
  | 6, 1 => 0x3031701097c3e4603ab220306b276b14427012bb009b0017c170301af472b01
  | 6, 2 => 0x1ca75403a702580345a43e41b276a7011748261e5f01b014011d7702a903032b
  | 6, 3 => 0x581f5ea71c1c06b51cb0063e3a4b7c1c0358b11d7e7c1979b40877b32b01217c
  | 6, 4 => 0x585d77581e7e0103014a49a9b722260106b0b103b0015da73eb6b55e3e177703
  | 6, 5 => 0x1d5a032b037e48ab3e41061c2ba91c7c0377b21c2b03795803068b0f013e0106
  | 6, 6 => 0x771c2b341c2b58b857770a8b0247b51727487e3e0a54b52b773e17415e017da9
  | 6, 7 => 0x58581c3e061dbbbab903061c581c1c1c01b68b8e1cab0619ad7e060306501c02
  | 6, 8 => 0x303ad79be06067c2b7603bdbc05172b063a68012206541c2b5406015d0302b5
  | 6, 9 => 0x8d77011cb31c1c0106012b02412503674841b006b12bb0bf1c77770303411703
  | 6, 10 => 0x7d1c030f73585a71b3580358c1c0013eab581d06019d1d2bb317bd06631c5822
  | 6, 11 => 0x3b61758587e3e018b3e1c03c501c4b61c1cc309727c897701ab777c035803c2
  | 6, 12 => 0x480319038bb11e042b021d586b7c587ec7b101b05dc61c5848017c031cb61c17
  | 6, 13 => 0x3e020619b03ec387ab2bc8017a3e1cbfc101224877670602ad063f0376037c77
  | 6, 14 => 0x4a0301bc019eb61e062b7e03191d182601ab76751d031c58b04876060a581d1c
  | 6, 15 => 0x3b977010103b5b001582b013e2b8b463e03b1b617b0b23a19b95801c9061c03
  | 6, 16 => 0x37e03067c031c1c1c0325031d1cc6b002b52b583eba063e172bb9b5a91f013e
  | 6, 17 => 0x303b95a0303771c21ad0303771c3e190303b2a61ec209038b821ea7261d017c
  | 6, 18 => 0xb9b5173e41543e1602170603031c014b77b1172bb0b2b503520103c11c3e7d0f
  | 6, 19 => 0xa95803021f7e408b2b0303031c0603033a580cca060b03030106b1abb5b00317
  | 6, 20 => 0x3e170358c1abad77172558021c367e061c7701cb17b601776706038b17587706
  | 6, 21 => 0x770f5a01770306bc03061c7c8b3fbd033ab11c1cb00377bcb28b801c7f1d587c
  | 6, 22 => 0x17468b015c77ba17ccab01255802037c01b503c33e2b06342b3f771cada6067d
  | 6, 23 => 0x4801ad011f76bc4f06011cbf4dc70158191e581d3a1e061dab03cd2b1d065803
  | 6, 24 => 0x3ab17ebac1b01e441c3f79ad2b363e01c677b077b61c1c061c060f7cce5a02a6
  | 6, 25 => 0x6ab02b203141c4834031c5e8b7ead772b7ccf0248a91d17017c063e58022201
  | 6, 26 => 0x77880677026c86027c171c01037e6b40d001017e17031b3ebd0103038b03a6c1
  | 6, 27 => 0x17b0013e1dabb5037701b1d23ed1a977b1b01706772b142b17c201b07e011706
  | 6, 28 => 0x27cba4a1ca7521c4948a6ab58bd1c1c0182b341541e1706771d0103011e010f
  | 6, 29 => 0x49b002c63021177e4c5817c23e01a1ad7cc103a90306b2bd0103097c277e3e7c
  | 6, 30 => 0x7c03c61c58170106031c03178240411c3fbcd4022158033e03d3a9031c4ac206
  | 6, 31 => 0x3aa601c13e41b2c60a584476175d1702ba7c03a9032b678c016c060203a7016b
  | 6, 32 => 0x144b0106b6b51c588b031d40017c0603024101b601411eb20103061f2b1d5803
  | 6, 33 => 0x31d031fb5031d583e0603775a06177e03587c777701b51c3e58012b2b03bdb6
  | 6, 34 => 0x227d0258035a03ab417ca65c010602a6010141033eb38b03061e1c413e1dc61c
  | 6, 35 => 0x4a01c62b4917bd0f0103bdb326011717038b037c7e7ec1a706c32b971c067e03
  | 6, 36 => 0x1703037703033801ad0306c1b5bc580308037c17b0ad1703013e062bb001d558
  | 6, 37 => 0xbabc7c2b031c037c48ba1c03581c03522b032682771f2b3e1c147ebad6034852
  | 6, 38 => 0xc1776c013e7825416b772b2b1c131c211e037c03062b1d3e067c7ebc5ab106b0
  | 6, 39 => 0x6b4a7c1703b94901179b9ad701a706996c2d06032b146b2c1c2b03bc147c06c3
  | 6, 40 => 0x37ea67703847c7cb10306b058032b3e77c1038b067703036ca6772b177c0603
  | 6, 41 => 0xa9494a03b02bab06498bba1c3a0203b3ab1f0366d7060136a71c140641064101
  | 6, 42 => 0xb0257c020314c24803b3c1412b3e2b03466b7ead7c7c1e091d02b358ad0306d8
  | 6, 43 => 0x1c7e17bd03017c58b31c021c0301011c1c1f1cad4b767677d90348adb1a73e03
  | 6, 44 => 0x7c035806671cb558013e58063e03067d1cc10f17655aabb94803da58b2b30303
  | 6, 45 => 0xab2b038b0306dc7c41dbc1067c7c8b03bc011f524141582b01b1b0023e177ec6
  | 6, 46 => 0x1b0a71c0601062bad0601481c017ca603060622ba03021c8248ab02b08ba9b3
  | 6, 47 => 0x317771cb508031c173e2b584058776ca6036b03a7037eb0c1bd475417270658
  | 6, 48 => 0xde021e17791d7e58771c06023edda6098348aba203a9c1227e220803ab01b31c
  | 6, 49 => 0xb05e581c01ab2b0301028b011a8b031cad4117a7a91cc10303abb103b0410303
  | 6, 50 => 0xb5415801013e49b22b76401c227cb91f7ca73e22b958171ca6772b82a52201a9
  | 6, 51 => 0x1c3e0102b0012b0a3e176706410303ad771c01b18b1c0677a73e030348b02b3e
  | 6, 52 => 0xc6063eb52b063e06a7092b7c060e0117064054df03b53e7c3e0117177e3e011c
  | 6, 53 => 0x44ad3e541c017e012bb106ad0301b0018b58480147031c03b027b90358e0b53f
  | 6, 54 => 0xe232a6b2b0483eb5a91c3e02a901222b813e7c0103038417e1038b0306b0034b
  | 6, 55 => 0xb01c03011c0a3eb117030141b0012ba703490177a87d03bd471c1c1736e33327
  | 6, 56 => 0xb12f9db03e2b011c4bb03b2bb50658771d3e587c173603bd47760364b5172767
  | 6, 57 => 0x1722034e172bc103773d081cb5
  | 7, 0 => 0x3010303b258010258b90377b53eba1c0377bd06bc48b01cc6777c1c031cc11c
  | 7, 1 => 0xbc031cb2b0c6771c3ec176ab031cb303ab03b30303011c03011c1cb301022b01
  | 7, 2 => 0xb0c6b90158012bc1b903011c031c061c03b003b27ca61c48ba1c2b03481c7c01
  | 7, 3 => 0x1c0201ab012b1cb3770301bc03b01c2bc601010303c1ba01761c06061cbc1c58
  | 7, 4 => 0x31c77011ca658bab91c7c03177703021c0348c603010301b201b1b0017cbaa9
  | 7, 5 => 0x67c013e013e011c037c011c01010101031c1c01010301011c0177ad06037c01
  | 7, 6 => 0x1c2bbda61cbcb217ad0303010206010302170103b1b00617030101a6011c1c1c
  | 7, 7 => 0x1cba48a701bc1c013e03b01cc63ead1c01c1a603018b031c017e7c01011cc103
  | 7, 8 => 0x771c0203581c1c1c1ca72b067c1c1c1c0176a9ab03171c01037e1701037c01ad
  | 7, 9 => 0x103177e0158027603017e1cb53e1cb9bd0301013e01017c778b1c1cb1b08b03
  | 7, 10 => 0x1c021c1c8b2b0101017601b1b01c17037703a70303a701011ca9012b17a9018b
  | 7, 11 => 0x1c1c03010358a61c1c7e1c5801b53eb11cb01cc6b52b3ebd1c1c01ad03bd0176
  | 7, 12 => 0x301031c581cab2badb3012ba703b202011c1c771cb003a976011c17
  | 8, 0 => 0x1c1c1c1c010101011c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 3 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 4 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z4_112 : ∀ i, 112 ≤ i → i < 114 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 114 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_880 : ∀ i, 880 ≤ i → i < 887 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 880 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 887 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split z5_336 (range_split z5_352 z5_368)) (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432))))) (range_split (range_split (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 z5_544))) (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)))) (range_split (range_split (range_split z5_672 (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768))) (range_split (range_split z5_784 (range_split z5_800 z5_816)) (range_split (range_split z5_832 z5_848) (range_split z5_864 z5_880))))))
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
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1396 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 1392 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1396 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688)))))) (range_split (range_split (range_split (range_split (range_split z6_704 z6_720) (range_split z6_736 (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split z6_832 (range_split z6_848 z6_864)))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split z6_1008 (range_split z6_1024 z6_1040))))) (range_split (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 (range_split z6_1104 z6_1120))) (range_split (range_split z6_1136 (range_split z6_1152 z6_1168)) (range_split z6_1184 (range_split z6_1200 z6_1216)))) (range_split (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 (range_split z6_1280 z6_1296))) (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split z6_1360 (range_split z6_1376 z6_1392)))))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 351 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 351 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (11718545384822276864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128611__k11_aux

theorem PEqualNP.Outside.V_meta_128611__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718545384822276864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11718545384822276864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128611__k11_aux.upper, PEqualNP.Outside.V_meta_128611__k11_aux.lower⟩
